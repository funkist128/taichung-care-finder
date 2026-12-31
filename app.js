/* =========================================================================
   臺中社區照顧關懷據點 — front-end logic (vanilla ES2020, no build step)

   Data:   fetch('data/facilities.json')  (schema documented in the repo)
   Map:    Google Maps JS API, loaded on demand via importLibrary() — nothing is
           fetched until the visitor opens the map or types in the search box.
           (Replaced Leaflet/OSM on 2026-08-12: Google's terms require Geocoding
           results to be displayed on a Google map, and the pipeline's pins now
           come from Google.)
   Search: Places Autocomplete, restricted to Taichung. Suggestions are rendered
           by us rather than by the built-in widget so they inherit this site's
           oversized, high-contrast type.
   Filter: two independent chip groups, both default OFF (= show everything).
           · 據點類型 (source_key): 社會局 關懷據點 / 衛生局 醫事C長照站.
           · 服務項目 (services): OR-combined (a facility matches if it offers
             ANY selected service). Facilities with services_known === false
             are never hidden by the service filter — they are moved to a
             bottom "服務項目待確認" section instead.
   ========================================================================= */

'use strict';

/* ----------------------------- Constants ------------------------------- */

const DATA_URL = 'data/facilities.json';
const DEFAULT_ATTRIBUTION = '地圖與地址資料 © Google';
const PAGE_SIZE = 5;              // top-N shown by default; +5 per "顯示更多"

// Taichung City, as a Places/Geocoder bounds. Matches the pipeline's bias so the
// front end and the built dataset agree on what counts as "in Taichung".
const TAICHUNG_BOUNDS = { west: 120.40, south: 23.95, east: 121.45, north: 24.45 };
const TAICHUNG_CENTRE = { lat: 24.1477, lng: 120.6736 };

// Wait this long after the last keystroke before asking Google for suggestions.
// Long enough that a slow typist isn't billed per character, short enough to
// still feel instant.
const AUTOCOMPLETE_DEBOUNCE_MS = 250;
const MIN_AUTOCOMPLETE_CHARS = 2;
const MAX_SUGGESTIONS = 5;

// Facility-type chips, keyed by the data's `source_key`. Both off = show all.
const CATEGORIES = [
  { key: 'social',    label: '社區關懷據點' },
  { key: 'medical_c', label: '醫事C長照站' },
];

// One-line explanation shown on the card, per facility type (omit = no note).
const CATEGORY_NOTES = {
  medical_c: '由診所、藥局、居家護理所等醫事機構辦理的巷弄長照站，服務內容建議先電話詢問。',
};

// Service filter chips. `match(services)` decides whether a facility offers the type.
const FILTERS = [
  { key: 'meal',   label: '共餐', match: (s) => s.includes('共餐') },
  { key: 'takeout',label: '送餐', match: (s) => s.includes('送餐') },
  { key: 'health', label: '健促', match: (s) => s.includes('健促') },
  { key: 'care',   label: '關懷訪視・電話問安',
    match: (s) => s.includes('關懷訪視') || s.includes('電話問安') },
];

/* ------------------------------- State --------------------------------- */

const state = {
  facilities: [],
  meta: null,
  districts: [],
  centroids: {},                 // district -> {lat, lng}
  refPoint: null,                // {lat, lng, label}
  selectedDistrict: '',
  activeCategories: new Set(),    // empty = all facility types
  activeFilters: new Set(),
  shownCount: PAGE_SIZE,
  rankedCache: [],               // last computed ranked list (for the map)
  map: null,
  markers: [],                   // AdvancedMarkerElement instances currently on the map
  refMarker: null,
  infoWindow: null,
  mapVisible: false,
  // Autocomplete
  suggestions: [],               // last fetched [{text, place}]
  activeSuggestion: -1,          // keyboard highlight index
  sessionToken: null,            // one per search "session", per Google's billing
  suggestTimer: null,
  suggestSeq: 0,                 // guards against out-of-order responses
};

/* --------------------------- DOM references ---------------------------- */

const $ = (id) => document.getElementById(id);
const dom = {};

/* ---------------------------- Utilities -------------------------------- */

function el(tag, props = {}, children = []) {
  const node = document.createElement(tag);
  for (const [k, v] of Object.entries(props)) {
    if (v == null) continue;
    if (k === 'class') node.className = v;
    else if (k === 'text') node.textContent = v;
    else if (k === 'html') node.innerHTML = v;
    else if (k.startsWith('on') && typeof v === 'function') {
      node.addEventListener(k.slice(2).toLowerCase(), v);
    } else if (k === 'dataset') {
      for (const [dk, dv] of Object.entries(v)) node.dataset[dk] = dv;
    } else {
      node.setAttribute(k, v);
    }
  }
  const kids = Array.isArray(children) ? children : [children];
  for (const c of kids) {
    if (c == null) continue;
    node.appendChild(typeof c === 'string' ? document.createTextNode(c) : c);
  }
  return node;
}

function clear(node) { while (node.firstChild) node.removeChild(node.firstChild); }

// Haversine distance in metres.
function haversine(lat1, lng1, lat2, lng2) {
  const R = 6371000;
  const toRad = (d) => (d * Math.PI) / 180;
  const dLat = toRad(lat2 - lat1);
  const dLng = toRad(lng2 - lng1);
  const a =
    Math.sin(dLat / 2) ** 2 +
    Math.cos(toRad(lat1)) * Math.cos(toRad(lat2)) * Math.sin(dLng / 2) ** 2;
  return 2 * R * Math.asin(Math.sqrt(a));
}

function formatDistance(metres) {
  if (metres < 1000) return `約 ${Math.round(metres)} 公尺`;
  return `約 ${(metres / 1000).toFixed(1)} 公里`;
}

function isRankable(f) {
  return (
    typeof f.lat === 'number' &&
    typeof f.lng === 'number' &&
    f.geo_confidence !== 'unresolved'
  );
}

// Google Maps URLs take "a place name, address, or comma-separated
// latitude/longitude coordinates" for both ends, so hand it **text** wherever we
// have it. Our pins are Google 門牌-level now (543 of 673 ROOFTOP), so the
// coordinate would route correctly too — but an address arrives in Maps as a
// named place, while a raw lat/lng shows up as an unnamed dropped pin the
// visitor can't sanity-check. Coordinates stay as the fallback for the few 據點
// the bureau published without an address.
// https://developers.google.com/maps/documentation/urls/get-started
function navUrl(f) {
  const dest = f.nav_address ||
    (typeof f.lat === 'number' && typeof f.lng === 'number'
      ? `${f.lat},${f.lng}`
      : f.address || f.name || '');
  let url = 'https://www.google.com/maps/dir/?api=1&destination=' +
    encodeURIComponent(dest);
  // Route from the place the visitor told us about — typing an address or picking
  // a 行政區 means "I'm asking from here", and Maps would otherwise silently use
  // the phone's own position. Pass the text they gave us, not the coordinate we
  // geocoded it to: the ladder may have stepped down to the street or the
  // district, and that approximation must not become the route's start. For a GPS
  // reference we omit origin so Maps keeps tracking the live location.
  const ref = state.refPoint;
  if (ref && ref.kind !== 'gps') {
    url += '&origin=' + encodeURIComponent(ref.query || `${ref.lat},${ref.lng}`);
  }
  return url;
}

/* ---------------------------- Data loading ----------------------------- */

async function loadData() {
  renderState('loading');
  let data;
  try {
    const res = await fetch(DATA_URL, { cache: 'no-store' });
    if (!res.ok) throw new Error(`HTTP ${res.status}`);
    data = await res.json();
  } catch (err) {
    console.error('資料載入失敗', err);
    renderState('error');
    return;
  }

  state.meta = data.meta || {};
  state.facilities = Array.isArray(data.facilities) ? data.facilities : [];

  // Normalise services to an array.
  for (const f of state.facilities) {
    if (!Array.isArray(f.services)) f.services = [];
  }

  buildDistricts();
  buildCentroids();
  populateDistrictSelect();
  updateFooter();

  // Initial state: no reference point yet — invite the user to choose.
  renderState('prompt');
}

function buildDistricts() {
  const set = new Set();
  for (const f of state.facilities) if (f.district) set.add(f.district);
  state.districts = [...set].sort((a, b) => a.localeCompare(b, 'zh-Hant'));
}

function buildCentroids() {
  const acc = {};
  for (const f of state.facilities) {
    if (!isRankable(f) || !f.district) continue;
    (acc[f.district] ||= { lat: 0, lng: 0, n: 0 });
    acc[f.district].lat += f.lat;
    acc[f.district].lng += f.lng;
    acc[f.district].n += 1;
  }
  state.centroids = {};
  for (const [d, v] of Object.entries(acc)) {
    if (v.n > 0) state.centroids[d] = { lat: v.lat / v.n, lng: v.lng / v.n };
  }
}

function populateDistrictSelect() {
  const sel = dom.districtSelect;
  for (const d of state.districts) {
    sel.appendChild(el('option', { value: d, text: d }));
  }
}

function updateFooter() {
  const attribution =
    (state.meta && state.meta.attribution) || DEFAULT_ATTRIBUTION;
  dom.footerAttribution.textContent = attribution;

  // One line per publishing bureau, then the totals line.
  clear(dom.footerSource);
  const meta = state.meta || {};
  const srcList = Array.isArray(meta.sources) && meta.sources.length
    ? meta.sources
    : (meta.source ? [{ label: meta.source }] : []);
  for (const s of srcList) {
    const count = s.count != null ? `（${s.count} 個據點）` : '';
    dom.footerSource.appendChild(
      el('span', { class: 'footer-line', text: `資料來源：${s.label}${count}` })
    );
  }
  const totals = [];
  if (meta.count != null) totals.push(`共 ${meta.count} 個據點`);
  if (meta.generated_at) totals.push(`資料更新：${meta.generated_at}`);
  if (totals.length) {
    dom.footerSource.appendChild(
      el('span', { class: 'footer-line', text: totals.join('　·　') })
    );
  }
}

/* --------------------- Location acquisition ---------------------------- */

function setStatus(msg, kind) {
  const node = dom.locStatus;
  node.textContent = msg || '';
  node.classList.remove('is-warn', 'is-error');
  if (kind === 'warn') node.classList.add('is-warn');
  if (kind === 'error') node.classList.add('is-error');
  node.classList.toggle('show', Boolean(msg));
}

// kind: 'gps' | 'address' | 'district' — navUrl() only pre-fills a route origin
// for the two the visitor stated explicitly, and prefers `query` (their own words)
// over our geocoded coordinate.
function useReference(lat, lng, label, kind, query) {
  state.refPoint = { lat, lng, label, kind, query };
  state.shownCount = PAGE_SIZE;
  renderResults();
  refreshMap();
  // Bring results into view for keyboard / screen-reader users.
  dom.results.focus({ preventScroll: true });
}

function onLocate() {
  if (!('geolocation' in navigator)) {
    setStatus('您的裝置無法自動定位，請改用下方的行政區選單。', 'warn');
    return;
  }
  setStatus('定位中，請稍候…');
  dom.btnLocate.disabled = true;
  navigator.geolocation.getCurrentPosition(
    (pos) => {
      dom.btnLocate.disabled = false;
      setStatus('已使用您目前的位置為您排序。');
      useReference(pos.coords.latitude, pos.coords.longitude, '您目前的位置', 'gps');
    },
    (err) => {
      dom.btnLocate.disabled = false;
      console.warn('geolocation error', err);
      setStatus(
        '無法取得您的位置（可能未開啟定位權限）。沒關係，請改從下方選擇「行政區」，或輸入地址搜尋。',
        'warn'
      );
    },
    { enableHighAccuracy: true, timeout: 10000, maximumAge: 60000 }
  );
}

function onDistrictChange() {
  const d = dom.districtSelect.value;
  state.selectedDistrict = d;
  if (!d) {
    // Back to "please choose"; keep any GPS/address reference as-is.
    renderResults();
    return;
  }
  const c = state.centroids[d];
  if (c) {
    setStatus(`已以「${d}」的中心位置為您排序。`);
    useReference(c.lat, c.lng, `${d}（中心位置）`, 'district', `臺中市${d}`);
  } else {
    // District has no resolved facilities to average — still show its
    // unresolved (address-only) list so nothing is lost.
    state.refPoint = null;
    setStatus(`「${d}」目前沒有可計算距離的據點，以下僅顯示地址供您參考。`, 'warn');
    renderResults();
  }
}

/* --------------------- Address search (Google Places) ------------------- */

/* Replaced a six-rung Nominatim candidate ladder on 2026-08-12. That ladder
   existed because OSM has no Taiwan 門牌 and chokes on 里: it stripped 里, then
   號, 弄, 巷, then fell back to the road, the 里, and finally the district —
   plus rewrites for 商圈 / 捷運 compounds OSM couldn't tokenise. Places
   Autocomplete resolves all of those directly, so the whole apparatus is gone.
   What replaces it is a suggestion list the visitor picks from, which is also
   the friendlier interaction: 打幾個字, 點一下, done — no exact address needed. */

// Library handles are cached as promises, so a fast typist triggers one fetch
// rather than one per keystroke.
let placesLibPromise = null;
function placesLib() {
  return (placesLibPromise ||= google.maps.importLibrary('places'));
}

let geocoderPromise = null;
function geocoderLib() {
  return (geocoderPromise ||= google.maps
    .importLibrary('geocoding')
    .then(({ Geocoder }) => new Geocoder()));
}

// Google bills autocomplete by session: every keystroke shares one token until a
// place is picked, then the next search starts a fresh one.
async function currentSessionToken() {
  const { AutocompleteSessionToken } = await placesLib();
  return (state.sessionToken ||= new AutocompleteSessionToken());
}

// A LatLng arrives either as accessor methods or as plain numbers depending on
// which library surface produced it — normalise once, here.
function latLngOf(loc) {
  if (!loc) return null;
  const lat = typeof loc.lat === 'function' ? loc.lat() : loc.lat;
  const lng = typeof loc.lng === 'function' ? loc.lng() : loc.lng;
  return Number.isFinite(lat) && Number.isFinite(lng) ? { lat, lng } : null;
}

/* ---- suggestion list ---- */

function hideSuggestions() {
  state.suggestions = [];
  state.activeSuggestion = -1;
  clear(dom.suggestions);
  dom.suggestions.hidden = true;
  dom.combo.setAttribute('aria-expanded', 'false');
  dom.addressInput.removeAttribute('aria-activedescendant');
}

function renderSuggestions(predictions) {
  state.suggestions = predictions;
  state.activeSuggestion = -1;
  clear(dom.suggestions);

  if (!predictions.length) {
    dom.suggestions.hidden = true;
    dom.combo.setAttribute('aria-expanded', 'false');
    return;
  }

  predictions.forEach((p, i) => {
    // structuredFormat splits "雷中街" from "臺中市北屯區" so the place name can
    // lead at full size and the district sit under it — easier to scan than one
    // long line for the audience this site is for.
    const main = (p.structuredFormat && p.structuredFormat.mainText &&
                  p.structuredFormat.mainText.text) || p.text.text || '';
    const secondary = (p.structuredFormat && p.structuredFormat.secondaryText &&
                       p.structuredFormat.secondaryText.text) || '';
    dom.suggestions.appendChild(
      el('li', {
        class: 'suggestion',
        id: `suggestion-${i}`,
        role: 'option',
        'aria-selected': 'false',
        dataset: { index: String(i) },
        onclick: () => chooseSuggestion(i),
      }, [
        el('span', { class: 'suggestion-main', text: main }),
        secondary ? el('span', { class: 'suggestion-sub', text: secondary }) : null,
      ])
    );
  });

  dom.suggestions.hidden = false;
  dom.combo.setAttribute('aria-expanded', 'true');
}

function highlightSuggestion(next) {
  const items = dom.suggestions.children;
  if (!items.length) return;
  const n = items.length;
  const idx = ((next % n) + n) % n;
  items.forEach((node, i) => {
    node.classList.toggle('is-active', i === idx);
    node.setAttribute('aria-selected', i === idx ? 'true' : 'false');
  });
  state.activeSuggestion = idx;
  dom.addressInput.setAttribute('aria-activedescendant', `suggestion-${idx}`);
}

async function requestSuggestions(input) {
  const seq = ++state.suggestSeq;
  let predictions = [];
  try {
    const { AutocompleteSuggestion } = await placesLib();
    const { suggestions } = await AutocompleteSuggestion.fetchAutocompleteSuggestions({
      input,
      // Hard restriction, not a bias: this site only serves Taichung, and a
      // same-named road in another county would be a wrong answer, not a
      // second-best one.
      locationRestriction: TAICHUNG_BOUNDS,
      origin: state.refPoint
        ? { lat: state.refPoint.lat, lng: state.refPoint.lng }
        : TAICHUNG_CENTRE,
      language: 'zh-TW',
      region: 'tw',
      sessionToken: await currentSessionToken(),
    });
    predictions = (suggestions || [])
      .map((s) => s.placePrediction)
      .filter(Boolean)
      .slice(0, MAX_SUGGESTIONS);
  } catch (err) {
    console.warn('地址建議取得失敗', err);
    return;   // stay silent: the 搜尋 button still works
  }
  if (seq !== state.suggestSeq) return;   // a newer keystroke already won
  renderSuggestions(predictions);
}

function onAddressInput() {
  const q = dom.addressInput.value.trim();
  clearTimeout(state.suggestTimer);
  if (q.length < MIN_AUTOCOMPLETE_CHARS) {
    hideSuggestions();
    return;
  }
  state.suggestTimer = setTimeout(() => requestSuggestions(q), AUTOCOMPLETE_DEBOUNCE_MS);
}

function onAddressKeydown(e) {
  const open = !dom.suggestions.hidden && state.suggestions.length > 0;
  if (e.key === 'ArrowDown' && open) {
    e.preventDefault();
    highlightSuggestion(state.activeSuggestion + 1);
  } else if (e.key === 'ArrowUp' && open) {
    e.preventDefault();
    highlightSuggestion(state.activeSuggestion - 1);
  } else if (e.key === 'Escape' && open) {
    e.preventDefault();
    hideSuggestions();
  } else if (e.key === 'Enter') {
    e.preventDefault();
    if (open && state.activeSuggestion >= 0) chooseSuggestion(state.activeSuggestion);
    else onSearch();
  }
}

/* ---- turning a choice into a reference point ---- */

async function chooseSuggestion(index) {
  const prediction = state.suggestions[index];
  if (!prediction) return;
  const label = prediction.text.text || dom.addressInput.value.trim();

  dom.addressInput.value = label;
  hideSuggestions();
  setStatus('取得位置中，請稍候…');

  try {
    const place = prediction.toPlace();
    await place.fetchFields({ fields: ['location', 'formattedAddress'] });
    const point = latLngOf(place.location);
    // Picking a place closes the billing session; the next search opens a new one.
    state.sessionToken = null;
    if (point) {
      setStatus(`已依「${label}」的位置為您排序。`);
      useReference(point.lat, point.lng, label, 'address', place.formattedAddress || label);
      return;
    }
  } catch (err) {
    console.warn('地點詳細資料取得失敗', err);
  }
  // Fall back to geocoding the text we have rather than dead-ending.
  await searchByText(label);
}

// Free-text search: what happens when someone types a full address and presses
// 搜尋 without touching the suggestion list. Tries the geocoder first (best at
// full 門牌), then falls back to the top autocomplete prediction, so the box
// still works if the browser key lacks Geocoding API among its API restrictions
// — that misconfiguration returns REQUEST_DENIED and would otherwise dead-end
// every typed address.
async function searchByText(q) {
  let point = null;
  let approx = false;
  try {
    const g = await geocoderLib();
    const { results } = await g.geocode({
      address: q,
      componentRestrictions: { country: 'TW' },
      bounds: TAICHUNG_BOUNDS,
      language: 'zh-TW',
      region: 'tw',
    });
    const hit = results && results[0];
    if (hit) {
      point = latLngOf(hit.geometry && hit.geometry.location);
      // Same precision vocabulary the pipeline uses (see qa.LOCATION_TYPE_CONF):
      // anything coarser than a 門牌 gets an honest "附近" in the status line.
      const type = hit.geometry && hit.geometry.location_type;
      approx = type !== 'ROOFTOP' && type !== 'RANGE_INTERPOLATED';
    }
  } catch (err) {
    // ZERO_RESULTS rejects the promise — that is a normal "not found", not a bug.
    if (!String(err).includes('ZERO_RESULTS')) console.warn('地址搜尋失敗', err);
  }

  // Places fallback — same corpus the suggestion list draws on.
  if (!point) {
    try {
      const { AutocompleteSuggestion } = await placesLib();
      const { suggestions } = await AutocompleteSuggestion.fetchAutocompleteSuggestions({
        input: q,
        locationRestriction: TAICHUNG_BOUNDS,
        origin: TAICHUNG_CENTRE,
        language: 'zh-TW',
        region: 'tw',
        sessionToken: await currentSessionToken(),
      });
      const top = (suggestions || []).map((s) => s.placePrediction).filter(Boolean)[0];
      if (top) {
        const place = top.toPlace();
        await place.fetchFields({ fields: ['location'] });
        state.sessionToken = null;
        point = latLngOf(place.location);
        approx = true;   // a prediction is "the place we think you meant"
      }
    } catch (err) {
      console.warn('地點搜尋失敗', err);
    }
  }

  if (point) {
    setStatus(
      approx
        ? `已找到「${q}」附近（概略位置）並為您由近到遠排序。`
        : `已依「${q}」的位置為您排序。`
    );
    useReference(point.lat, point.lng, q, 'address', q);
    return;
  }

  // Fallback: use the selected district's centroid if available.
  const d = state.selectedDistrict;
  const c = d && state.centroids[d];
  if (c) {
    setStatus(`找不到「${q}」的位置，改以「${d}」的中心位置為您排序。`, 'warn');
    useReference(c.lat, c.lng, `${d}（中心位置）`, 'district', `臺中市${d}`);
  } else {
    setStatus('找不到這個地址，請確認拼字，或改從上方選擇「行政區」。', 'warn');
  }
}

async function onSearch() {
  const q = dom.addressInput.value.trim();
  if (!q) {
    setStatus('請先輸入地址或地標，再按搜尋。', 'warn');
    dom.addressInput.focus();
    return;
  }
  // A visible suggestion is almost always what they meant — take it over
  // re-geocoding the partial text they stopped typing.
  if (!dom.suggestions.hidden && state.suggestions.length > 0) {
    await chooseSuggestion(Math.max(state.activeSuggestion, 0));
    return;
  }

  setStatus('搜尋地址中，請稍候…');
  dom.btnSearch.disabled = true;
  hideSuggestions();
  try {
    await searchByText(q);
  } finally {
    dom.btnSearch.disabled = false;
  }
}

/* ------------------------------ Filtering ------------------------------ */

function facilityMatchesCategory(f) {
  if (state.activeCategories.size === 0) return true;
  return state.activeCategories.has(f.source_key);
}

function facilityMatchesFilter(f) {
  // OR across active chips. Only meaningful for services_known facilities.
  if (state.activeFilters.size === 0) return true;
  for (const key of state.activeFilters) {
    const chip = FILTERS.find((c) => c.key === key);
    if (chip && chip.match(f.services)) return true;
  }
  return false;
}

function buildCategoryChips() {
  const row = dom.categoryChips;
  clear(row);
  for (const cat of CATEGORIES) {
    const btn = el('button', {
      type: 'button',
      class: 'chip',
      'aria-pressed': 'false',
      'data-key': cat.key,
      text: cat.label,
      onClick: () => toggleCategory(cat.key, btn),
    });
    row.appendChild(btn);
  }
}

function toggleCategory(key, btn) {
  if (state.activeCategories.has(key)) {
    state.activeCategories.delete(key);
    btn.setAttribute('aria-pressed', 'false');
  } else {
    state.activeCategories.add(key);
    btn.setAttribute('aria-pressed', 'true');
  }
  state.shownCount = PAGE_SIZE;
  renderResults();
  refreshMap();
}

function buildFilterChips() {
  const row = dom.filterChips;
  clear(row);
  for (const chip of FILTERS) {
    const btn = el('button', {
      type: 'button',
      class: 'chip',
      'aria-pressed': 'false',
      'data-key': chip.key,
      text: chip.label,
      onClick: () => toggleFilter(chip.key, btn),
    });
    row.appendChild(btn);
  }
}

function toggleFilter(key, btn) {
  if (state.activeFilters.has(key)) {
    state.activeFilters.delete(key);
    btn.setAttribute('aria-pressed', 'false');
  } else {
    state.activeFilters.add(key);
    btn.setAttribute('aria-pressed', 'true');
  }
  state.shownCount = PAGE_SIZE;
  renderResults();
  refreshMap();
}

/* ------------------------------ Rendering ------------------------------ */

function renderState(kind) {
  const list = dom.resultsList;
  clear(list);
  dom.showMoreRow.hidden = true;
  dom.servicesUnknownSection.hidden = true;
  dom.unresolvedSection.hidden = true;

  const blocks = {
    loading: { emoji: '⏳', text: '載入中…', cls: '' },
    error: {
      emoji: '⚠️',
      text: '資料載入失敗，請稍後再試。',
      cls: 'is-error',
    },
    prompt: {
      emoji: '👋',
      text: '請先用上方任一種方式告訴我們您的位置：按「使用我的位置」、選擇「行政區」，或輸入地址搜尋，我們就會列出離您最近的據點。',
      cls: '',
    },
    empty: { emoji: '🔍', text: '找不到符合條件的據點，請試著減少篩選條件，或換一個位置。', cls: '' },
  };
  const b = blocks[kind];
  if (!b) return;
  dom.resultsSummary.textContent = kind === 'loading' ? '載入中…' : '';
  list.appendChild(
    el('div', { class: `state-block ${b.cls}` }, [
      el('span', { class: 'state-emoji', 'aria-hidden': 'true', text: b.emoji }),
      el('span', { text: b.text }),
    ])
  );
}

function renderResults() {
  if (!state.facilities.length) return;

  const list = dom.resultsList;
  clear(list);

  const hasFilter = state.activeFilters.size > 0;

  // Partition rankable facilities relative to the reference point.
  let ranked = [];
  const unknownServices = [];   // rankable but services_known === false (only when filtering)

  if (state.refPoint) {
    const ref = state.refPoint;
    for (const f of state.facilities) {
      if (!isRankable(f) || !facilityMatchesCategory(f)) continue;
      const dist = haversine(ref.lat, ref.lng, f.lat, f.lng);
      const item = { f, dist };
      if (hasFilter && f.services_known === false) {
        unknownServices.push(item);          // never hidden by the filter
      } else if (facilityMatchesFilter(f)) {
        ranked.push(item);
      }
      // else: known services that don't match the filter -> excluded
    }
    ranked.sort((a, b) => a.dist - b.dist);
    unknownServices.sort((a, b) => a.dist - b.dist);
  }

  state.rankedCache = ranked;

  // --- Main ranked list ---
  if (!state.refPoint) {
    // No reference yet. If a district is chosen we still want to show its
    // unresolved list below; otherwise prompt.
    if (!state.selectedDistrict) {
      renderState('prompt');
      return;
    }
  } else if (ranked.length === 0 && unknownServices.length === 0) {
    renderState('empty');
    // still fall through to show district's unresolved list below
    renderUnresolved();
    return;
  } else {
    const visible = ranked.slice(0, state.shownCount);
    for (const { f, dist } of visible) list.appendChild(renderCard(f, dist));
  }

  // Summary line.
  updateSummary(ranked.length);

  // --- Services-unknown section (only when filtering) ---
  // Paged with the same counter as the main list: nothing is filtered away, but
  // an elder must not be handed 100+ cards at once (all 醫事C rows land here).
  if (hasFilter && unknownServices.length > 0) {
    const uList = dom.servicesUnknownList;
    clear(uList);
    for (const { f, dist } of unknownServices.slice(0, state.shownCount)) {
      uList.appendChild(renderCard(f, dist));
    }
    dom.servicesUnknownCount.textContent =
      unknownServices.length > state.shownCount
        ? `共 ${unknownServices.length} 個，先顯示最近的 ${state.shownCount} 個。`
        : '';
    dom.servicesUnknownSection.hidden = false;
  } else {
    dom.servicesUnknownSection.hidden = true;
  }

  // "顯示更多" reveals more of either paged list.
  dom.showMoreRow.hidden = !state.refPoint ||
    (ranked.length <= state.shownCount &&
     (!hasFilter || unknownServices.length <= state.shownCount));

  // --- Unresolved (address-only) section ---
  renderUnresolved();
}

function updateSummary(count) {
  const where = state.refPoint ? state.refPoint.label : '';
  if (count > 0) {
    dom.resultsSummary.textContent = where
      ? `以「${where}」為中心，找到 ${count} 個據點，由近到遠排序。`
      : `找到 ${count} 個據點。`;
  } else {
    dom.resultsSummary.textContent = '';
  }
}

function renderUnresolved() {
  const section = dom.unresolvedSection;
  const listNode = dom.unresolvedList;
  clear(listNode);

  // Only when a district is selected: show that district's unresolved points.
  const d = state.selectedDistrict;
  if (!d) { section.hidden = true; return; }

  const items = state.facilities.filter(
    (f) => f.district === d && f.geo_confidence === 'unresolved' &&
           facilityMatchesCategory(f)
  );
  if (items.length === 0) { section.hidden = true; return; }

  for (const f of items) listNode.appendChild(renderCard(f, null, { compact: true }));
  section.hidden = false;
}

function renderCard(f, dist, opts = {}) {
  const compact = Boolean(opts.compact);
  const children = [];

  // 1. Name
  children.push(el('h3', { class: 'card-name', text: f.name || '（未命名據點）' }));

  // 2. Meta line: facility type + district + village + distance badge
  const metaKids = [];
  if (f.category) {
    metaKids.push(el('span', {
      class: `cat-pill cat-${f.source_key || 'other'}`,
      text: f.category,
    }));
  }
  const place = [f.district, f.village].filter(Boolean).join('・');
  if (place) metaKids.push(el('span', { class: 'meta-place', text: place }));
  if (typeof dist === 'number') {
    metaKids.push(
      el('span', { class: 'distance-badge' }, [
        el('span', { class: 'dist-label', 'aria-hidden': 'true', text: '距離' }),
        document.createTextNode(formatDistance(dist)),
      ])
    );
  }
  if (metaKids.length) children.push(el('div', { class: 'card-meta' }, metaKids));

  // 3. Address
  if (f.address) children.push(el('p', { class: 'card-address', text: f.address }));

  // What this kind of facility is, for types the public may not recognise.
  const catNote = !compact && CATEGORY_NOTES[f.source_key];
  if (catNote) children.push(el('p', { class: 'card-cat-note', text: catNote }));

  // Caution for approximate locations (medium / low).
  if (!compact && (f.geo_confidence === 'medium' || f.geo_confidence === 'low')) {
    children.push(
      el('p', { class: 'caution-line' }, [
        el('span', { 'aria-hidden': 'true', text: '⚠️' }),
        el('span', { text: '此為概略位置，建議先電話確認。' }),
      ])
    );
  }

  // Phone text (always shown if present).
  if (f.phone) {
    children.push(el('p', { class: 'card-phone-text', text: `電話：${f.phone}` }));
  }

  // 4. Call button (only if phone_tel present).
  const actions = [];
  if (f.phone_tel) {
    actions.push(
      el('a', {
        class: 'btn btn-call',
        href: `tel:${f.phone_tel}`,
        'aria-label': `撥打電話給 ${f.name || '此據點'}`,
      }, [
        el('span', { class: 'btn-emoji', 'aria-hidden': 'true', text: '📞' }),
        document.createTextNode('撥打電話'),
      ])
    );
  }

  // Navigate button (skip for compact/unresolved only if no destination at all).
  const canNavigate = (typeof f.lat === 'number' && typeof f.lng === 'number') || f.address;
  if (canNavigate) {
    actions.push(
      el('a', {
        class: 'btn btn-nav',
        href: navUrl(f),
        target: '_blank',
        rel: 'noopener',
        'aria-label': `在 Google 地圖開啟前往 ${f.name || '此據點'} 的導航`,
      }, [
        el('span', { class: 'btn-emoji', 'aria-hidden': 'true', text: '🧭' }),
        document.createTextNode('導航'),
      ])
    );
  }

  // 5/7. Hours then chips per spec order; place hours before chips.
  if (!compact && f.hours) {
    children.push(
      el('p', { class: 'card-hours' }, [
        el('span', { 'aria-hidden': 'true', text: '🕘 ' }),
        document.createTextNode(f.hours),
      ])
    );
  }

  if (!compact && Array.isArray(f.services) && f.services.length > 0) {
    children.push(
      el('div', { class: 'card-chips', 'aria-label': '服務項目' },
        f.services.map((s) => el('span', { class: 'tag', text: s })))
    );
  }

  if (actions.length) children.push(el('div', { class: 'card-actions' }, actions));

  return el('div', { class: `card${compact ? ' card-compact' : ''}` }, children);
}

/* -------------------------------- Map ---------------------------------- */

/* Google Maps rather than Leaflet since 2026-08-12: Google's terms require
   Geocoding results to be shown on a Google map, and every pin here now comes
   from their geocoder. The library is imported on first open, so a visitor who
   never taps 顯示地圖 costs nothing — Dynamic Maps is billed per map load, not
   per page view.

   Markers use google.maps.Marker rather than AdvancedMarkerElement: advanced
   markers require a Map ID provisioned in the Cloud console, and all this map
   does is drop pins with an info window. Revisit if custom HTML pins are ever
   wanted. */

async function toggleMap() {
  state.mapVisible = !state.mapVisible;
  dom.map.hidden = !state.mapVisible;
  dom.btnMapToggle.setAttribute('aria-expanded', String(state.mapVisible));
  dom.mapToggleLabel.textContent = state.mapVisible ? '隱藏地圖' : '顯示地圖';
  if (!state.mapVisible) return;

  if (!state.map) {
    try {
      await initMap();
    } catch (err) {
      console.error('地圖載入失敗', err);
      setStatus('地圖暫時無法顯示，下方清單仍可正常使用。', 'warn');
      return;
    }
  }
  refreshMap();
}

async function initMap() {
  const { Map, InfoWindow } = await google.maps.importLibrary('maps');
  const centre = state.refPoint
    ? { lat: state.refPoint.lat, lng: state.refPoint.lng }
    : TAICHUNG_CENTRE;

  state.map = new Map(dom.map, {
    center: centre,
    zoom: 13,
    // Scroll-wheel zoom off so the page doesn't trap a scrolling finger; the
    // +/- control stays for deliberate zooming.
    gestureHandling: 'cooperative',
    streetViewControl: false,
    mapTypeControl: false,
    fullscreenControl: false,
    zoomControl: true,
    clickableIcons: false,
  });
  state.infoWindow = new InfoWindow();
}

function clearMarkers() {
  for (const m of state.markers) m.setMap(null);
  state.markers = [];
  if (state.refMarker) {
    state.refMarker.setMap(null);
    state.refMarker = null;
  }
  if (state.infoWindow) state.infoWindow.close();
}

function refreshMap() {
  if (!state.mapVisible || !state.map) return;
  clearMarkers();

  const bounds = new google.maps.LatLngBounds();
  let count = 0;

  // Reference point — a blue dot, visually distinct from the facility pins.
  if (state.refPoint) {
    const pos = { lat: state.refPoint.lat, lng: state.refPoint.lng };
    state.refMarker = new google.maps.Marker({
      position: pos,
      map: state.map,
      title: state.refPoint.label || '您的位置',
      zIndex: 999,
      icon: {
        path: google.maps.SymbolPath.CIRCLE,
        scale: 9,
        fillColor: '#1268b3',
        fillOpacity: 1,
        strokeColor: '#ffffff',
        strokeWeight: 3,
      },
    });
    bounds.extend(pos);
    count += 1;
  }

  // Currently-shown ranked results.
  const visible = state.rankedCache.slice(0, state.shownCount);
  for (const { f } of visible) {
    const pos = { lat: f.lat, lng: f.lng };
    const marker = new google.maps.Marker({
      position: pos,
      map: state.map,
      title: f.name,
    });
    marker.addListener('click', () => {
      state.infoWindow.setContent(
        `<div class="gm-popup"><b>${escapeHtml(f.name || '')}</b><br>` +
        (f.category ? `${escapeHtml(f.category)}<br>` : '') +
        `${escapeHtml(f.address || '')}<br>` +
        `<a class="popup-nav" href="${navUrl(f)}" target="_blank" rel="noopener">🧭 導航</a></div>`
      );
      state.infoWindow.open({ map: state.map, anchor: marker });
    });
    state.markers.push(marker);
    bounds.extend(pos);
    count += 1;
  }

  if (count > 1) {
    state.map.fitBounds(bounds, 40);
    // fitBounds on a tight cluster can zoom in absurdly far; cap it once the
    // camera settles.
    google.maps.event.addListenerOnce(state.map, 'idle', () => {
      if (state.map.getZoom() > 16) state.map.setZoom(16);
    });
  } else if (count === 1) {
    state.map.setCenter(bounds.getCenter());
    state.map.setZoom(15);
  }
}

function escapeHtml(s) {
  return String(s)
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/"/g, '&quot;');
}

/* --------------------------- Show more --------------------------------- */

function onShowMore() {
  state.shownCount += PAGE_SIZE;
  renderResults();
  refreshMap();
}

/* ------------------------------- Init ---------------------------------- */

function cacheDom() {
  dom.btnLocate = $('btn-locate');
  dom.districtSelect = $('district-select');
  dom.addressInput = $('address-input');
  dom.suggestions = $('address-suggestions');
  dom.combo = $('address-combo');            // the role="combobox" wrapper
  dom.btnSearch = $('btn-search');
  dom.locStatus = $('loc-status');
  dom.categoryChips = $('category-chips');
  dom.filterChips = $('filter-chips');
  dom.btnMapToggle = $('btn-map-toggle');
  dom.mapToggleLabel = $('map-toggle-label');
  dom.map = $('map');
  dom.results = $('results');
  dom.resultsSummary = $('results-summary');
  dom.resultsList = $('results-list');
  dom.showMoreRow = $('show-more-row');
  dom.btnShowMore = $('btn-show-more');
  dom.servicesUnknownSection = $('services-unknown-section');
  dom.servicesUnknownCount = $('services-unknown-count');
  dom.servicesUnknownList = $('services-unknown-list');
  dom.unresolvedSection = $('unresolved-section');
  dom.unresolvedList = $('unresolved-list');
  dom.footerSource = $('footer-source');
  dom.footerAttribution = $('footer-attribution');
}

function wireEvents() {
  dom.btnLocate.addEventListener('click', onLocate);
  dom.districtSelect.addEventListener('change', onDistrictChange);
  dom.btnSearch.addEventListener('click', onSearch);
  dom.addressInput.addEventListener('input', onAddressInput);
  dom.addressInput.addEventListener('keydown', onAddressKeydown);
  // Tapping anywhere else dismisses the suggestion list. Guarded so a tap on a
  // suggestion itself isn't swallowed before its click handler runs.
  if (document.addEventListener) {
    document.addEventListener('click', (e) => {
      const t = e && e.target;
      if (t && dom.combo.contains && (dom.combo.contains(t) || dom.suggestions.contains(t))) return;
      hideSuggestions();
    });
  }
  dom.btnMapToggle.addEventListener('click', toggleMap);
  dom.btnShowMore.addEventListener('click', onShowMore);
}

function main() {
  cacheDom();
  buildCategoryChips();
  buildFilterChips();
  wireEvents();
  loadData();
}

document.addEventListener('DOMContentLoaded', main);
