"""Hermetic exact replay for Draft 4 of the gcd-Omega nested-colourings manuscript.

Every computed quantity printed in the manuscript is derived here from first
principles and from the SHA-256-pinned Lean receipt, sanity, and certificate
files inside `lean-inputs/`. This script reads no manuscript files and makes no
network calls.
"""

from __future__ import annotations

import functools
import hashlib
import json
import math
from pathlib import Path
import re

from ouropen_emit import Emitter

HERE = Path(__file__).resolve().parent
IN_DIR = HERE / 'lean-inputs'

STANDARD_AXIOMS = frozenset({'propext', 'Quot.sound', 'Classical.choice'})

PINNED_SHA256 = {
    'lean-receipt.json':
        '5f4d708a66dea652ec87b3b98c4bfce6285e9b58a956c57b5c68910e2aa51ab0',
    'lean-axioms.txt':
        '9dc4a06cc7e4a38ad0fb4f719d021d83a69506b5c0a79d508856f5cdd0c6128d',
    'Verify.lean.txt':
        '29e8cf63e12f747fa922ccf404da71ba0af106d8f8ef0288fa84d7221326ca6a',
    'Sanity.lean.txt':
        'df9a517d12f20d157a617805789716ef38e58def1bf793ea6b0c1956acd1d316',
    'CertData.lean.txt':
        '1c6a44050698d654126c552872418196094b46305f2d7d3e461d39e706ecc096',
    'Challenge.lean.txt':
        'cfddf75efd248900e806cc54f6360e41421c24107334003fd16c4560cb54cf6b',
    'lean-toolchain.txt':
        'ca5f1f601d34c49079e38d7e7041eb0f2a9c227fbc1df0f404820069a052330c',
    'nested-k8-n8959.json':
        '892ef8469332b61d9ec0f19b50fa62002a729234292522c3c3798f6dac0829ac',
    'proper12-k8-n8960.json':
        '4bad8b092c14b7046f1b0185f326ba2c92b6efc44b9fe6d4f26b66b0d671db2e',
}

# lean-fidelity.json reaches readers as a reader copy with prose notes and
# reviewer metadata removed, so its raw bytes are not pinned. Every field that
# carries a fidelity verdict is pinned instead: FIDELITY_CORE_SHA256 is the
# SHA-256 of the canonical JSON of fidelity_core(), identical for the full
# file and for its reader copy.
FIDELITY_FILE = 'lean-fidelity.json'
FIDELITY_CORE_SHA256 = '4f6ad2c6677510715b632b6d3ed3a1d3226cd2908de7c1ffd413950f160504da'
CLAIM_CORE_KEYS = (
    'claim_id', 'is_main', 'lean_theorem', 'informal_statement', 'fidelity',
    'counts_as_lean', 'lean_statement_sha256', 'nonvacuous_witness',
)
FOOTGUN_CORE_KEYS = ('kind', 'declaration', 'justification')
TRUSTED_DEF_CORE_KEYS = ('declaration', 'status')


@functools.lru_cache(maxsize=None)
def omega(n: int) -> int:
    c = 0
    for d in range(2, math.isqrt(n) + 1):
        for _ in range(n.bit_length()):
            if n % d:
                break
            c += 1
            n //= d
    if n > 1:
        c += 1
    return c


@functools.lru_cache(maxsize=None)
def is_prime(n: int) -> bool:
    return n >= 2 and all(n % d for d in range(2, math.isqrt(n) + 1))


@functools.lru_cache(maxsize=None)
def pi_fn(n: int) -> int:
    return sum(1 for x in range(2, n + 1) if is_prime(x))


def lim_k(k: int, x: int) -> int:
    return pi_fn(x // (2 ** k))


def is_list_colourable(verts: list[int], adj: dict[int, set[int]], dl: dict[int, int]) -> bool:
    order = sorted(verts, key=lambda v: (dl[v], -len(adj[v])))
    col: dict[int, int] = {}

    def bt(idx: int) -> bool:
        if idx == len(order):
            return True
        v = order[idx]
        used = {col[u] for u in adj[v] if u in col}
        for c in range(dl[v] + 1):
            if c not in used:
                col[v] = c
                if bt(idx + 1):
                    return True
                del col[v]
        return False

    return bt(0)


def parse_lean_cert_list(src: str, def_name: str) -> dict[int, int]:
    pat = re.compile(
        r'def\s+' + re.escape(def_name) + r'\s*:\s*List\s*\([^)]+\)\s*:=\s*\[(.*?)\]',
        re.S,
    )
    m = pat.search(src)
    if not m:
        raise ValueError(f'Missing Lean cert list {def_name}')
    pairs = re.findall(r'\(\s*(\d+)\s*,\s*(\d+)\s*\)', m.group(1))
    return {int(k): int(v) for k, v in pairs}


def parse_axioms_out(text: str) -> dict[str, set[str]]:
    out: dict[str, set[str]] = {}
    pat = re.compile(
        r"'([A-Za-z0-9_.]+)'\s+depends on axioms:\s*\[([^\]]*)\]",
        re.S,
    )
    for m in pat.finditer(text):
        name = m.group(1)
        axs = {a.strip() for a in m.group(2).split(',') if a.strip()}
        out[name] = axs
    return out


def verify_pinned_inputs(e: Emitter) -> dict[str, str]:
    texts: dict[str, str] = {}
    for fname, expected_sha in sorted(PINNED_SHA256.items()):
        p = IN_DIR / fname
        raw = p.read_bytes()
        got = hashlib.sha256(raw).hexdigest()
        e.check(
            f'sha256_{fname}',
            got == expected_sha,
            '' if got == expected_sha else f'{fname}: {got} != {expected_sha}',
        )
        texts[fname] = raw.decode('utf-8')
    texts[FIDELITY_FILE] = (IN_DIR / FIDELITY_FILE).read_text(encoding='utf-8')
    return texts


def fidelity_core(fid: dict) -> dict:
    """The verdict-bearing fields of lean-fidelity.json, in file order."""

    def pick(rows, keys):
        return [{k: r.get(k) for k in keys} for r in rows or []]

    return {
        'schema_version': fid.get('schema_version'),
        'target': fid.get('target'),
        'sources_sha256': fid.get('sources_sha256'),
        'claims': pick(fid.get('claims'), CLAIM_CORE_KEYS),
        'footgun_signoffs': pick(fid.get('footgun_signoffs'), FOOTGUN_CORE_KEYS),
        'trusted_definitions_reviewed': pick(
            fid.get('trusted_definitions_reviewed'), TRUSTED_DEF_CORE_KEYS),
    }


def fidelity_core_sha256(fid: dict) -> str:
    canon = json.dumps(fidelity_core(fid), sort_keys=True, ensure_ascii=False,
                       separators=(',', ':'))
    return hashlib.sha256(canon.encode('utf-8')).hexdigest()


def check_fidelity(
    e: Emitter, fid: dict, receipt: dict, challenge_decls: list[str], challenge_src: str,
) -> int:
    """Structural and semantic checks on lean-fidelity.json; returns the
    number of signed-off division/truncating-subtraction footguns."""
    got = fidelity_core_sha256(fid)
    e.check(
        'fidelity_core_sha256',
        got == FIDELITY_CORE_SHA256,
        '' if got == FIDELITY_CORE_SHA256 else f'{FIDELITY_FILE} core: {got} != {FIDELITY_CORE_SHA256}',
    )
    target = receipt.get('target')
    claims = fid.get('claims') or []
    e.check('fidelity_target_match', fid.get('target') == target)
    e.check(
        'fidelity_claims_cover_challenge',
        len(claims) == len(challenge_decls)
        and sorted(c.get('lean_theorem') for c in claims)
        == sorted(f'{target}.{d}' for d in challenge_decls),
    )
    e.check('fidelity_all_counts_as_lean', all(c.get('counts_as_lean') is True for c in claims))
    summary = receipt.get('fidelity') or {}
    n_exact = sum(1 for c in claims if c.get('fidelity') == 'exact')
    e.check(
        'fidelity_counts_match_receipt',
        summary.get('ok') is True
        and summary.get('schema_version') == fid.get('schema_version')
        and summary.get('total_claims') == len(claims)
        and summary.get('exact_lean_claims') == n_exact == len(claims)
        and summary.get('counts_by_fidelity') == {
            'exact': n_exact, 'weaker': 0, 'different': 0, 'unformalized': 0},
    )
    tdefs = fid.get('trusted_definitions_reviewed')
    if tdefs is not None:
        e.check('fidelity_trusted_defs_exact', bool(tdefs) and all(d.get('status') == 'exact' for d in tdefs))
    else:
        e.check('fidelity_sources_sha_present', bool(fid.get('sources_sha256')) and bool(claims))

    signoffs = fid.get('footgun_signoffs') or []
    e.check(
        'footgun_signoffs_justified',
        all(str(s.get('justification') or '').strip() for s in signoffs),
    )
    e.check(
        'footgun_signoffs_in_challenge',
        all(
            str(s.get('declaration') or '').startswith(f'{target}.')
            and re.search(
                r'(?m)^(?:noncomputable\s+)?(?:def|abbrev|theorem|lemma)\s+'
                + re.escape(str(s.get('declaration')).split('.')[-1]) + r'\b',
                challenge_src,
            )
            for s in signoffs
        ),
    )
    # The full receipt lists the kernel-flagged footguns and they must match
    # the signoffs one for one; the reader copy of the receipt omits that
    # list, and there the pinned signoffs above stand alone.
    flagged = receipt.get('spec_footguns')
    e.check(
        'footgun_signoffs_match_receipt',
        flagged is None
        or sorted((s.get('kind'), s.get('declaration')) for s in signoffs)
        == sorted((f.get('kind'), f.get('declaration')) for f in flagged),
        'receipt spec_footguns differ from fidelity footgun_signoffs',
    )
    return len(signoffs)


def main() -> None:
    e = Emitter()
    texts = verify_pinned_inputs(e)

    receipt = json.loads(texts['lean-receipt.json'])
    fidelity = json.loads(texts['lean-fidelity.json'])

    # 1. Lean receipt, comparator, axioms, sanity, and fidelity cross-checks
    e.check('lean_receipt_pass', receipt.get('status') == 'PASS' and receipt.get('kernel_bound') is True)
    e.check('lean_fidelity_pass', fidelity.get('schema_version') == 2 and all(c.get('verdict') == 'exact' or c.get('fidelity') == 'exact' for c in fidelity.get('claims', [])))
    e.check(
        'lean_sources_sha_match',
        receipt.get('sources_sha256') == fidelity.get('sources_sha256'),
        'sources_sha256 mismatch between receipt and fidelity',
    )

    per_file = receipt.get('per_file_sha256') or {}
    e.check(
        'certdata_sha_in_receipt',
        per_file.get('GcdOmegaGraphNestedColouringsThreshold/CertData.lean') == PINNED_SHA256['CertData.lean.txt'],
    )
    e.check(
        'verify_sha_in_receipt',
        per_file.get('GcdOmegaGraphNestedColouringsThreshold/Verify.lean') == PINNED_SHA256['Verify.lean.txt'],
    )
    e.check(
        'sanity_sha_in_receipt',
        per_file.get('GcdOmegaGraphNestedColouringsThreshold/Sanity.lean') == PINNED_SHA256['Sanity.lean.txt'],
    )
    e.check(
        'axioms_sha_in_receipt',
        receipt.get('axioms_stdout_sha256') == PINNED_SHA256['lean-axioms.txt'],
    )

    verify_decls = re.findall(r'(?m)^#print\s+axioms\s+([A-Za-z0-9_.]+)', texts['Verify.lean.txt'])
    challenge_decls = re.findall(r'(?m)^theorem\s+([A-Za-z0-9_]+)', texts['Challenge.lean.txt'])
    axioms_map = parse_axioms_out(texts['lean-axioms.txt'])
    target = receipt.get('target')
    challenge_full = {f'{target}.{d}' for d in challenge_decls}
    e.check(
        'verify_matches_challenge',
        len(challenge_decls) == 21
        and len(verify_decls) == 32
        and challenge_full <= set(verify_decls),
    )
    e.check(
        'axioms_all_standard',
        set(axioms_map.keys()) == set(verify_decls)
        and all(axs <= STANDARD_AXIOMS for axs in axioms_map.values()),
    )

    fid_claims = fidelity.get('claims') or []
    n_decls = len(challenge_decls)
    n_main = sum(1 for c in fid_claims if c.get('is_main'))
    n_support = n_decls - n_main
    n_footguns = check_fidelity(e, fidelity, receipt, challenge_decls, texts['Challenge.lean.txt'])
    sanity_thms = re.findall(r'(?m)^theorem\s+([A-Za-z0-9_]+)', texts['Sanity.lean.txt'])
    sanity_blk = receipt.get('sanity') or {}
    e.check('sanity_count_match', len(sanity_thms) == len(sanity_blk.get('theorems') or []))

    n_nonvac = int(sanity_blk['nonvacuous_witnesses'])
    n_pos = int(sanity_blk['positive_tests'])
    n_neg = int(sanity_blk['negative_tests'])
    # The receipt's three counts are the kernel gate's credits, not a
    # partition of Sanity.lean: a witness for a theorem whose hypothesis
    # coverage is 'inapplicable' (or which has no binders) is credited to no
    # count. Recount all three from the receipt's kernel_fidelity lists, the
    # way the gate does, so the summary fields cannot drift from them.
    kf = receipt.get('kernel_fidelity') or {}
    kernel_names = {
        r['name'] for r in kf.get('sanity_theorems') or ()
        if isinstance(r, dict) and r.get('name') and not r.get('bad_axioms')
    }
    prefix = f"{receipt.get('target')}.Sanity."
    e.check(
        'sanity_names_match',
        kernel_names == {prefix + t for t in sanity_thms}
        and set(sanity_blk.get('theorems') or ()) == kernel_names,
    )
    binders = kf.get('binders') or {}
    coverage = kf.get('witness_coverage') or {}
    credited = set()
    for thm, wl in (kf.get('witnesses') or {}).items():
        if binders.get(thm) == 0 or coverage.get(thm) == 'inapplicable':
            continue
        credited |= set(wl) & kernel_names
    tests = kf.get('definition_tests') or {}
    e.check(
        'sanity_counts_recomputed',
        len(credited) == n_nonvac
        and len(set(tests.get('affirmative') or ()) & kernel_names) == n_pos
        and len(set(tests.get('negative') or ()) & kernel_names) == n_neg,
    )
    e.check('sanity_credits_within_total',
            n_nonvac + n_pos + n_neg <= len(sanity_thms))

    # 8 module files under GcdOmegaGraphNestedColouringsThreshold/ (from per_file_sha256 excluding root)
    n_pkg_modules = sum(1 for k in per_file if '/' in k)
    # 8 submodules + root module + Challenge.lean + Solution.lean = 11 total Lean source files
    n_lean_total = n_pkg_modules + 3

    e.emit_ratio('main_lean', n_main, n_main, sep=' of ', note='Headline theorems exact in pure-kernel Lean 4')
    e.emit_ratio('all_lean', n_decls, n_decls, sep=' of ', note='All Challenge.lean declarations exact in pure-kernel Lean 4')
    e.emit('lean_main', n_main, note='Headline theorems formalized in pure-kernel Lean 4')
    e.emit('lean_support', n_support, note='Supporting lemmas and certificate theorems in Challenge.lean')
    e.emit('lean_decls', n_decls, note='Total compared Challenge.lean theorems')
    e.emit('lean_modules', n_pkg_modules, note='Lean module files inside GcdOmegaGraphNestedColouringsThreshold/')
    e.emit('lean_total_files', n_lean_total, note='Total Lean source files (8 submodules + root + Challenge + Solution)')
    e.emit('lean_footguns', n_footguns, note='Division/truncating-subtraction footguns signed off')
    e.emit('sanity_total', len(sanity_thms), note='Theorems in Sanity.lean')
    e.emit('sanity_nonvac', n_nonvac, note='Hypothesis-satisfiability witnesses the package receipt credits')
    e.emit('sanity_pos', n_pos, note='Affirmative definition tests the package receipt credits')
    e.emit('sanity_neg', n_neg, note='Negative definition tests the package receipt credits')
    e.emit('sanity_def_tests', n_pos + n_neg, note='Combined affirmative and negative definition tests')

    # 2. Construct and verify the minimal obstruction S in G_N^(1) from first principles
    # Check Q62 -> odd_chain -> N_obs using dl_S, adj_S, e in compute.py
    primes_31 = [p for p in range(2, 32) if is_prime(p)]
    a_list = [1] + primes_31
    Q62 = [2 * a for a in a_list]
    odd_chain = [3 * m for m in range(1, 8, 2)]
    base_16 = sorted(Q62 + odd_chain)
    N_obs = next(
        n
        for n in range(max(Q62) + 1, 2 * max(Q62))
        if not is_list_colourable(
            sorted(base_16 + [n]),
            {
                x: {y for y in (base_16 + [n]) if y != x and is_prime(math.gcd(x, y))}
                for x in (base_16 + [n])
            },
            {x: lim_k(1, x) for x in (base_16 + [n])},
        )
    )
    S = sorted(base_16 + [N_obs])

    adj_S = {
        x: {y for y in S if not (y == x) and is_prime(math.gcd(x, y))}
        for x in S
    }
    dl_S = {x: lim_k(1, x) for x in S}
    e.check('obs_Q62_clique', all(y in adj_S[x] for i, x in enumerate(Q62) for y in Q62[i + 1:]))
    e.check('obs_Q62_deadlines', [dl_S[x] for x in Q62] == list(range(len(Q62))))
    e.check('obs_S_uncolourable', not is_list_colourable(S, adj_S, dl_S))
    del_ok = sum(1 for v in S if is_list_colourable([x for x in S if not (x == v)], adj_S, dl_S))
    e.check('obs_S_inclusion_minimal', del_ok == len(S))

    forced_c = {v: i for i, v in enumerate(Q62)}
    for v_step in odd_chain:
        avail = [
            c for c in range(dl_S[v_step] + 1)
            if not any(
                forced_c[u] == c
                for u in forced_c if u in adj_S[v_step]
            )
        ]
        e.check(f'obs_force_{v_step}', len(avail) == 1)
        forced_c[v_step] = avail[0]
    avail_70 = [
        c for c in range(dl_S[N_obs] + 1)
        if not any(
            forced_c[u] == c
            for u in forced_c if u in adj_S[N_obs]
        )
    ]
    e.check('obs_70_blocked', avail_70 == [])

    q70_adj = [v for v in Q62 if v in adj_S[N_obs]]
    q70_non = [v for v in Q62 if v not in adj_S[N_obs]]
    e.check('obs_70_non_edges', q70_non == [10, 14])
    e.check('obs_70_adj_count', len(q70_adj) == 10)

    coeff_35 = N_obs // 2
    pi_35 = pi_fn(coeff_35)
    chi_35 = pi_35 + 1
    e.emit('thresh_coeff', coeff_35, note='Sharp threshold coefficient 35 = 70 / 2')
    e.emit('obs_n', N_obs, note='Obstruction bound N = 70 at k = 1')
    e.emit('obs_size', len(S), note='Vertices in minimal obstruction S')
    e.emit('obs_forced_count', len(S) - 1, note='Vertices of S \\ {70} forced before 70 fails')
    e.emit('obs_clique_size', len(Q62), note='Size of forced prime clique Q_62^(1)')
    e.emit('obs_primes_31_count', len(primes_31), note='Primes <= 31 in Q_62^(1)')
    e.emit('obs_max_prime_31', max(primes_31), note='Largest prime factor in Q_62^(1)')
    e.emit('obs_clique_max', max(Q62), note='Largest vertex in Q_62^(1)')
    e.emit('obs_q70_adj', len(q70_adj), note='Clique neighbours of 70 with gcd = 2')
    e.emit('obs_pi35', pi_35, note='pi(35) = lim_1(70)')
    e.emit('chi_thresh', chi_35, note='Exact chromatic number pi(35) + 1 = 12 at N = 35 * 2^k')
    e.emit('obs_c15', forced_c[15], note='Forced colour c(15) = 4')
    e.emit('obs_c21', forced_c[21], note='Forced colour c(21) = 3')
    e.emit('obs_del_size', len(S) - 1, note='Deleted-vertex subgraph size 16')

    # 3. Crossover k_cross = 9 and k_cert = 8
    k_cross = min(k for k in range(1, 30) if coeff_35 * (2 ** k) < 3 ** k)
    k_cert = k_cross - 1
    e.emit('k_cross', k_cross, note='First k where 35 * 2^k < 3^k')
    e.emit('k_cert', k_cert, note='Crossover base level k = 8 for Lean certificates')
    e.emit('k_down_max', k_cert - 1, note='Largest downward-transfer parameter k_cert - 1 = 7')
    e.emit('thresh_k8_m1', coeff_35 * (2 ** k_cert) - 1, note='35 * 2^8 - 1 = 8959')
    e.emit('thresh_k8', coeff_35 * (2 ** k_cert), note='35 * 2^8 = 8960')
    e.emit('p3_k8', 3 ** k_cert, note='3^8 = 6561')
    e.emit('twice_p3_k8', 2 * (3 ** k_cert), note='2 * 3^8 = 13122 > 8960')
    e.emit('p2_k8', 2 ** k_cert, note='2^8 = 256')
    e.emit('p3_p2_ub', math.ceil((3 ** k_cert) / (2 ** k_cert)), note='Integer ceiling 26 > (3/2)^8 = 6561/256')
    e.emit('thresh_k9_m1', coeff_35 * (2 ** k_cross) - 1, note='35 * 2^9 - 1 = 17919')
    e.emit('thresh_k9', coeff_35 * (2 ** k_cross), note='35 * 2^9 = 17920')
    e.emit('p3_k9', 3 ** k_cross, note='3^9 = 19683')

    # 4. Verify k = 8 JSON certificates, match CertData.lean, and check restrictions k=1..7 + lift k=9
    c8 = {int(k): int(v) for k, v in json.loads(texts['nested-k8-n8959.json']).items()}
    p8 = {int(k): int(v) for k, v in json.loads(texts['proper12-k8-n8960.json']).items()}
    c8_lean = parse_lean_cert_list(texts['CertData.lean.txt'], 'nestedCert8959')
    p8_lean = parse_lean_cert_list(texts['CertData.lean.txt'], 'proper12Cert8960')
    e.check('cert_nested_matches_lean', c8 == c8_lean)
    e.check('cert_proper_matches_lean', p8 == p8_lean)

    n_8959 = coeff_35 * (2 ** k_cert) - 1
    n_8960 = coeff_35 * (2 ** k_cert)
    act_8959 = [x for x in range(1, n_8959 + 1) if omega(x) >= k_cert]
    act_8960 = [x for x in range(1, n_8960 + 1) if omega(x) >= k_cert]
    e.check('cert8_nested_keys', sorted(c8.keys()) == act_8959)
    e.check('cert8_proper_keys', sorted(p8.keys()) == act_8960)
    e.check('cert8_nested_deadlines', all(0 <= c8[x] <= lim_k(k_cert, x) for x in act_8959))
    e.check('cert8_proper_bounds', all(0 <= p8[x] < chi_35 for x in act_8960))
    e_8959 = [(x, y) for i, x in enumerate(act_8959) for y in act_8959[i + 1:] if omega(math.gcd(x, y)) == k_cert]
    e_8960 = [(x, y) for i, x in enumerate(act_8960) for y in act_8960[i + 1:] if omega(math.gcd(x, y)) == k_cert]
    e.check('cert8_nested_proper', all(c8[x] != c8[y] for x, y in e_8959))
    e.check('cert8_proper_proper', all(p8[x] != p8[y] for x, y in e_8960))

    # Downward restriction check k = 1..7
    for k in range(1, k_cert):
        j = k_cert - k
        nk1 = coeff_35 * (2 ** k) - 1
        act_k1 = [x for x in range(1, nk1 + 1) if omega(x) >= k]
        c_k = {x: c8.get((2 ** j) * x, 0) for x in act_k1}
        e.check(f'restrict_nested_dl_k{k}', all(0 <= c_k[x] <= lim_k(k, x) for x in act_k1))
        e.check(
            f'restrict_nested_edge_k{k}',
            all(c_k[x] != c_k[y] for i, x in enumerate(act_k1) for y in act_k1[i + 1:] if omega(math.gcd(x, y)) == k),
        )
        nk2 = coeff_35 * (2 ** k)
        act_k2 = [x for x in range(1, nk2 + 1) if omega(x) >= k]
        p_k = {x: p8.get((2 ** j) * x, 0) for x in act_k2}
        e.check(f'restrict_proper_bnd_k{k}', all(0 <= p_k[x] < chi_35 for x in act_k2))
        e.check(
            f'restrict_proper_edge_k{k}',
            all(p_k[x] != p_k[y] for i, x in enumerate(act_k2) for y in act_k2[i + 1:] if omega(math.gcd(x, y)) == k),
        )

    # Upward halving lift check at k = 9
    n9_1 = coeff_35 * (2 ** k_cross) - 1
    n9_2 = coeff_35 * (2 ** k_cross)
    act9_1 = [x for x in range(1, n9_1 + 1) if omega(x) >= k_cross]
    act9_2 = [x for x in range(1, n9_2 + 1) if omega(x) >= k_cross]
    c9 = {x: (c8.get(x // 2, 0) if x % 2 == 0 else 0) for x in act9_1}
    p9 = {x: (p8.get(x // 2, 0) if x % 2 == 0 else 0) for x in act9_2}
    e.check('lift9_nested_dl', all(0 <= c9[x] <= lim_k(k_cross, x) for x in act9_1))
    e.check(
        'lift9_nested_edge',
        all(c9[x] != c9[y] for i, x in enumerate(act9_1) for y in act9_1[i + 1:] if omega(math.gcd(x, y)) == k_cross),
    )
    e.check('lift9_proper_bnd', all(0 <= p9[x] < chi_35 for x in act9_2))
    e.check(
        'lift9_proper_edge',
        all(p9[x] != p9[y] for i, x in enumerate(act9_2) for y in act9_2[i + 1:] if omega(math.gcd(x, y)) == k_cross),
    )

    e.emit('cert8_active_8959', len(act_8959), note='Active vertices in G_8959^(8)')
    e.emit('cert8_edges_8959', len(e_8959), note='Edges in G_8959^(8)')
    e.emit('cert8_active_8960', len(act_8960), note='Active vertices in G_8960^(8)')
    e.emit('cert8_edges_8960', len(e_8960), note='Edges in G_8960^(8)')

    # 5. Stabilization table k = 1..9
    tex_rows: list[str] = []
    for k in range(1, k_cross + 1):
        n1 = coeff_35 * (2 ** k) - 1
        n2 = coeff_35 * (2 ** k)
        p3 = 3 ** k
        act1 = [x for x in range(1, n1 + 1) if omega(x) >= k]
        odd1 = [x for x in act1 if x % 2 == 1]
        e1 = sum(1 for i, x in enumerate(act1) for y in act1[i + 1:] if omega(math.gcd(x, y)) == k)
        act2 = [x for x in range(1, n2 + 1) if omega(x) >= k]
        e2 = sum(1 for i, x in enumerate(act2) for y in act2[i + 1:] if omega(math.gcd(x, y)) == k)
        if k == 1:
            mech = f'Restrict $k={k_cert}$; ${len(S)}$-v $S$ blocks ${n2}$'
        elif k < k_cert:
            scale = 2 ** (k - 1)
            mech = f'Restrict $k={k_cert}$; ${scale}S$ blocks ${n2}$'
        elif k == k_cert:
            mech = 'Pure-kernel certs (\\texttt{decide +kernel})'
        else:
            mech = f'Halving lift $x \\mapsto x/2$ (${coeff_35}\\cdot 2^k < 3^k$)'
        tex_rows.append(
            f'    ${k}$ & ${n1}$ & ${n2}$ & ${p3}$ & ${len(act1)}$ & ${len(odd1)}$ & ${e1}$ & ${len(act2)}$ & ${e2}$ & {mech} \\\\'
        )
    e.emit_table('tab_stabilization', '\n'.join(tex_rows))

    # 6. P4 non-cograph witness {4, 6, 9, 12} in G_12^(1) and C4 non-chordal witness {6, 14, 15, 35} in G_35^(1)
    p4_verts = [4, 6, 9, 12]
    p4_edges = [(x, y) for i, x in enumerate(p4_verts) for y in p4_verts[i + 1:] if is_prime(math.gcd(x, y))]
    e.check('non_cograph_p4', p4_edges == [(4, 6), (6, 9), (9, 12)])
    c4_verts = [6, 14, 15, coeff_35]
    c4_edges = [(x, y) for i, x in enumerate(c4_verts) for y in c4_verts[i + 1:] if is_prime(math.gcd(x, y))]
    e.check('non_chordal_c4', c4_edges == [(6, 14), (6, 15), (14, 35), (15, 35)])
    e.emit('p4_n', max(p4_verts), note='Order N = 12 of P_4 non-cograph witness {4, 6, 9, 12}')

    # 7. Check that n = 69 (the threshold - 1 at k = 1) has a nested colouring and n = 70 does not
    # (Already verified by restrict_nested_dl_k1 / restrict_nested_edge_k1 and obs_S_uncolourable)
    e.save()


if __name__ == '__main__':
    main()
