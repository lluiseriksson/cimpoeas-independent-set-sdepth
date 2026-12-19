# Refuting Cimpoeas's Conjecture on the Stanley Depth of the Monomial Ideal of Independent Sets of a Graph

Author: **Lluis Eriksson**

Complete unconditional disproof, exact edgeless classification, and linear-gap asymptotics for Conjecture 2.7 of Mircea Cimpoeas, *On the quasi-depth of squarefree monomial ideals and the sdepth of the monomial ideal of independent sets of a graph* (An. Stiint. Univ. Al. I. Cuza Iasi Mat. (N.S.) 62, no. 2, vol. 3 (2016), 863-870; `arXiv:1511.06974v2`).

## Main Results

Let `G = ([n], E)` be a finite simple graph, `I(G) = (prod_{i in S} s_i prod_{i notin S} t_i : S in Ind(G))` its monomial ideal of independent sets in `T = K[s_1,...,s_n,t_1,...,t_n]` over an arbitrary field `K`, `g = |Ind(G)|`, and `gamma(G) = max{d : C(3n - d - 1, n) >= g}`. Conjecture 2.7 asserted `sdepth(T/I(G)) = gamma(G)`.

1. **Independence-Polynomial Hilbert Series:** `H_{T/I(G)}(t) = (1 - t^n I(G; 1 - t)) / (1 - t)^{2n}`, yielding exact closed-form quasi-depth / Hilbert-depth coefficients `beta_{n+k}^{2n-q}(T/I(G)) = C(n+q+k-1, q-1) - sum_{j=0}^n C(q-j+k-1, k)_gen i_j(G)` (using the generalized binomial coefficient in the upper argument).
2. **Explicit Counterexamples (Characteristic-Free):**
   - Single-edge graph `K_2 + E_{15}` (`n = 17`, `1` edge, `34` variables): `g = 98,304`, `gamma = 27`, `beta_{19}^{27} = -27,700 < 0`, so `sdepth(T/I) <= hdepth(T/I) = 26 < 27 = gamma`.
   - Edgeless graph `E_{19}` (`n = 19`, `0` edges, `38` variables): `g = 524,288`, `gamma = 30`, `beta_{21}^{30} = -257,752 < 0`, so `sdepth(T/I) <= hdepth(T/I) = 29 < 30 = gamma`.
3. **Chu-Vandermonde Decomposition & Universal Odd-`k` Nonnegativity:** For every `E_n` (`n >= 1`), `q >= 1`, `k >= 0`, `R_k(n,q) <= B_k(n,q)` (with equality if and only if `q <= 2`), and for odd `k >= 1`, `beta_{n+k}^{2n-q}(T/I(E_n)) >= 0`.
4. **Complete Classification of `E_n` for All `n >= 1`:** `hdepth(T/I(E_n)) < gamma(E_n)` if and only if `n = 19`, `n = 22`, or `n >= 25` (with `beta_{n+2}^{gamma(E_n)} < 0` witnessing every failing `n`).
5. **Linear-Gap Asymptotics:** `gamma(E_n) / n -> 2 - c_gam = 1.7061846266...`, `hdepth(T/I(E_n)) / n -> 2 - c_hd = 1.6279788540...` (truncated to 10 decimal places), so `gamma(E_n) - sdepth(T/I(E_n)) >= gamma(E_n) - hdepth(T/I(E_n)) = (0.0782057725... + o(1)) n`.

## Verification Layers

- **Layer 1 (Analytical Proofs + Explicit Finite Checks):** Analytical proofs in `paper/main.tex` (Hilbert series identity, Chu-Vandermonde decomposition, closed form of `S_2`, elementary induction for `n >= 56`, rigorous upper and lower bounds for `2 - c_hd`), paired with explicitly separated finite integer/Lean checks (the 22 small non-failing cases, `25 <= n <= 55`, and the `n <= 5` linear relaxation).
- **Layer 2 (Exact Zero-Float Python):** `scripts/verify_zero_float.py` (AST-checked `(0, 0, 0)` float literals/calls/imports) checks direct squarefree poset counts, `K_2 + E_{15}`, `E_{19}`, `E_n` up to `n = 2000`, `7,770` Chu-Vandermonde instances (including the `q <= 2` equality criterion), `1,885` closed-form `S_2` instances, the `n <= 5` nonnegative linear relaxation bound (`C(n+q-2, q-2) < 2^n`, covering `(n,q,k) = (5,4,1)`), all `65,532` threshold graph polynomials (`3 <= n <= 16`), and all `911` disjoint clique unions (`3 <= n <= 16`).
- **Layer 3 (High-Precision Numerics):** `scripts/hp_check.py` (60-digit `mpmath`) verifies `c_gam`, `c_hd`, `kappa*`, `r*`, `sigma_*^2`, the exact identity `F(-r*)/F(r*) = 1/(r*(2-r)) > 1`, the analytic upper bound `M(2/5) < -(1/5) log(7^7/(3^5 5^5)) < 0`, and saddle-point convergence at `n = 100, 200, 400, 800, 1600`.
- **Layer 4 (Pure-`Init` Lean 4.36.0):** `lean/CimpoeasIndepSdepth.lean` and `lean/AuditAxioms.lean` (`autoImplicit = false`, `warningAsError = true`, zero Mathlib, zero `sorry`, zero `native_decide`) certify 33 declarations including `odd_k_nonneg`, `S2_closed_form`, `checkStep7_28_to_177`, `checkStep7Range_sound`, `En_fails_all_ge_25`, `single_edge_n17_*`, `edgeless_n19_*`, and `En_complete_classification`.
- **Layer 5 (Tests, Parity, PDF, Integrity):** `pytest -W error tests/test_all.py`, `scripts/check_tex_parity.py`, clean `pdflatex` compilation, and LF-normalized `SHA256SUMS`.

## Reproduction

```bash
python3 scripts/verify_zero_float.py
python3 scripts/hp_check.py
pytest -W error tests/test_all.py
python3 scripts/check_tex_parity.py
cd lean && lake build && lake env lean AuditAxioms.lean && lake env leanchecker --fresh CimpoeasIndepSdepth
cd ../paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex
sha256sum -c SHA256SUMS
```

## License

MIT License. See `LICENSE`.
