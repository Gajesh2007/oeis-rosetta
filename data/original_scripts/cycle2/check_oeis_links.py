#!/usr/bin/env python3
"""
Politely query the live OEIS JSON API (https://oeis.org/search?q=id:Axxxxxx&fmt=json)
with time.sleep(0.45) for 12 top cross-field verified pairs (24 individual lookups max)
to check whether they already cross-reference each other directly or share common
intermediate OEIS sequences.
"""

import json
import os
import re
import time
import requests

DATA_DIR = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "cycle2"))
CACHE_PATH = os.path.join(DATA_DIR, "oeis_api_cache.json")

PAIRS = [
    ("primary", "A233389", "A372310", "1", "0", "2"),
    ("primary", "A151366", "A217216", "1", "2", "-1"),
    ("primary", "A151363", "A281784", "1", "2", "0"),
    ("primary", "A151347", "A307786", "1", "1", "0"),
    ("primary", "A039919", "A280891", "1", "-1", "0"),
    ("primary", "A059710", "A108307", "1", "1", "0"),
    ("primary", "A073157", "A258973", "1", "1", "0"),
    ("primary", "A045743", "A236339", "1", "0", "-1"),
    ("primary", "A187848", "A233824", "1", "-1", "0"),
    ("primary", "A059712", "A369432", "1", "-1", "0"),
    ("scale",   "A022558", "A194729", "-4", "32", "-27"),
    ("scale",   "A130783", "A292029", "2", "0", "0"),
]


def fetch_oeis_entry(aid, session):
    url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
    resp = session.get(url, timeout=20)
    resp.raise_for_status()
    data = resp.json()
    # OEIS JSON API returns either a list of dicts (modern) or {"results": [...]}
    if isinstance(data, list):
        results = data
    elif isinstance(data, dict):
        results = data.get("results") or []
    else:
        results = []
    # Find exact match for aid
    num = int(aid[1:])
    for r in results:
        if r.get("number") == num:
            return r, url
    return (results[0] if results else None), url


def extract_all_text_and_refs(entry):
    if not entry:
        return "", set(), {}
    fields = ["name", "comment", "formula", "xref", "link", "reference", "maple", "mathematica", "program"]
    per_field = {}
    all_chunks = []
    for k in fields:
        v = entry.get(k, "")
        if isinstance(v, list):
            txt = "\n".join(str(x) for x in v)
        else:
            txt = str(v)
        per_field[k] = txt
        all_chunks.append(txt)
    full_text = "\n".join(all_chunks)
    refs = set(re.findall(r"A\d{6}", full_text))
    return full_text, refs, per_field


def main():
    cache = {}
    if os.path.exists(CACHE_PATH):
        with open(CACHE_PATH) as f:
            cache = json.load(f)

    unique_ids = []
    for _, a1, a2, *_ in PAIRS:
        if a1 not in unique_ids:
            unique_ids.append(a1)
        if a2 not in unique_ids:
            unique_ids.append(a2)

    print(f"Checking {len(PAIRS)} pairs ({len(unique_ids)} unique OEIS entries)...")
    session = requests.Session()
    session.headers.update({"User-Agent": "OEIS-Jacobi-Discovery-Research/1.0 (polite-rate-limited)"})

    queried_urls = []
    api_calls = 0
    for aid in unique_ids:
        if aid in cache and cache[aid] is not None:
            continue
        url = f"https://oeis.org/search?q=id:{aid}&fmt=json"
        try:
            entry, actual_url = fetch_oeis_entry(aid, session)
            cache[aid] = entry
            queried_urls.append(actual_url)
            api_calls += 1
            status = "OK" if entry else "EMPTY"
            print(f"  [{api_calls:2d}/{len(unique_ids)}] Queried {actual_url} -> {status}")
        except Exception as e:
            print(f"  [ERR] {url}: {e}")
            cache[aid] = None
        time.sleep(0.45)

    with open(CACHE_PATH, "w") as f:
        json.dump(cache, f, indent=2)
    print(f"Completed {api_calls} live API calls. Cached to {CACHE_PATH}.\n")

    # Analyze every pair
    summary = []
    for kind, a1, a2, s_val, c_val, lam_val in PAIRS:
        e1 = cache.get(a1)
        e2 = cache.get(a2)
        if not e1 or not e2:
            print(f"MISSING DATA for {a1} vs {a2}")
            continue

        txt1, refs1, pf1 = extract_all_text_and_refs(e1)
        txt2, refs2, pf2 = extract_all_text_and_refs(e2)
        refs1.discard(a1)
        refs2.discard(a2)

        a1_mentions_a2 = [k for k, v in pf1.items() if a2 in v]
        a2_mentions_a1 = [k for k, v in pf2.items() if a1 in v]
        direct_linked = bool(a1_mentions_a2 or a2_mentions_a1)
        shared_refs = sorted(refs1 & refs2)

        status_label = "LINKED" if direct_linked else ("SHARED_REFS_ONLY" if shared_refs else "COMPLETELY_UNLINKED")

        print("=" * 90)
        print(f"[{kind.upper()}] {a1} <-> {a2} | transform (s={s_val}, c={c_val}, lam={lam_val}) | STATUS: {status_label}")
        print(f"  {a1} ({e1.get('author','?')} | created={e1.get('created','?')[:10]}): {e1.get('name','')}")
        print(f"  {a2} ({e2.get('author','?')} | created={e2.get('created','?')[:10]}): {e2.get('name','')}")
        print(f"  Direct refs: {a1}->({a1_mentions_a2}), {a2}->({a2_mentions_a1})")
        print(f"  Shared intermediate A-numbers ({len(shared_refs)}): {shared_refs[:12]}")
        # Print formulas / comments snippet for mathematical inspection
        for tag, ent in [(a1, e1), (a2, e2)]:
            fms = ent.get("formula", [])
            cms = ent.get("comment", [])
            xrs = ent.get("xref", [])
            print(f"  --- {tag} details (offset={ent.get('offset')}) ---")
            for line in cms[:4]:
                print(f"    C: {line[:140]}")
            for line in fms[:4]:
                print(f"    F: {line[:140]}")
            for line in xrs[:3]:
                print(f"    X: {line[:140]}")

        summary.append({
            "kind": kind, "a1": a1, "a2": a2,
            "s": s_val, "c": c_val, "lam": lam_val,
            "status": status_label,
            "direct_linked": direct_linked,
            "a1_mentions_a2": a1_mentions_a2,
            "a2_mentions_a1": a2_mentions_a1,
            "shared_refs": shared_refs,
            "name1": e1.get("name", ""),
            "name2": e2.get("name", ""),
            "author1": e1.get("author", ""),
            "author2": e2.get("author", ""),
            "created1": e1.get("created", ""),
            "created2": e2.get("created", ""),
        })

    print("\n" + "=" * 90)
    print("SUMMARY COUNTS:")
    from collections import Counter
    cnt = Counter(x["status"] for x in summary)
    for k, v in cnt.items():
        print(f"  {k:22s}: {v}")

    out_summary = os.path.join(DATA_DIR, "oeis_link_check_summary.json")
    with open(out_summary, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"Saved summary to {out_summary}")


if __name__ == "__main__":
    main()
