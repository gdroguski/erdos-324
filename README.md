# Degree-Nine Polynomial Sidon Sets, Diagonal Rational Pair Injections, and Higher-Order Sum Uniqueness

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25206447.svg)](https://doi.org/10.5281/zenodo.25206447) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Palomar Registry](https://data.palomar-registry.org/badges/PALOMAR-2026-12-18-000134.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134&version=1)

**Author:** Grzegorz Roguski ([ORCID `0009-0005-8544-3373`](https://orcid.org/0009-0005-8544-3373) · `g.d.roguski@gmail.com`)  
**Paper:** [`paper/erdos_324_and_rational_injections.pdf`](paper/erdos_324_and_rational_injections.pdf) ([LaTeX source](paper/erdos_324_and_rational_injections.tex)) · [Zenodo (`10.5281/zenodo.25206448`)](https://doi.org/10.5281/zenodo.25206448)  
**Lean 4 Formalizations:** [`lean-standalone/`](lean-standalone/) (self-contained `Mathlib` `v4.35.0` package · [Palomar Registry `PALOMAR-2026-12-18-000134`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134&version=1) · [dual-kernel + `Comparator` run](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49502979543) · [repo CI run](https://github.com/gdroguski/erdos-324/actions/runs/49499625945)) · [`lean-openai/`](lean-openai/) (`openai/math` bridge)

---

## Overview

In 1980, Erdős and Graham posed the open problem ([Erdős Problem #324](https://www.erdosproblems.com/324)) of whether there exists a polynomial $f(X) \in \mathbb{Z}[X]$ whose pairwise sums $f(a) + f(b)$ ($0 \le a \lt b$) are all distinct (a polynomial Sidon set). Closely related in arithmetic geometry is the problem of Friedman, Zagier, and Poonen (2010): does there exist a polynomial map $\mathbb{Q} \times \mathbb{Q} \to \mathbb{Q}$ injective on **all ordered pairs of rational numbers**, and can such an injection be given by a simple diagonal form $X^n + tY^n$?

This repository contains the manuscript and Lean 4 formal verification establishing:

1. **A conditional degree-nine solution of Erdős Problem #324:** assuming the sharp higher $abc$ inequality ($\mathsf{SHABC}$), for every $n \ge 9$ and every integer $M \ge M_0(n)$, $f_M(X) = (1 + MX)^n \in \mathbb{Z}[X]$ has distinct pairwise sums on $\mathbb{Z}_{\ge 0}$ ($0 \le a \le b$).
2. **Density-one homogeneous degree-nine rational pair injections:** $J_t(X, Y) = X^9 + tY^9$ defines an injection $\mathbb{Q}^2 \hookrightarrow \mathbb{Q}$ for all but $O_\eta(B^{3/5+\eta})$ positive integers $1 \le t \le B$ (in particular, for a density-one set of primes $p$), and for all but $O_\eta(B^{6/5+\eta})$ reduced positive rationals $t = p/q$ with $\max(p, q) \le B$.
3. **Unconditional sharp bounds on generalized power Diophantine tuples** ($B_6 \implies |S| \le 3$), **higher-order $B_h$ polynomial constructions** at degree $(2h-1)^2$, and an **unconditional Galois–Néron–Severi obstruction** to $\mathbb{Q}$-defined nonplanar elliptic quartics on the Fermat octic surface $S_8$.

Because the December 2026 arithmetic height theorems in [`openai/math`](https://github.com/openai/math) carry distinct complexity and external-audit profiles, **every theorem in both the paper and the Lean code keeps its exact external dependencies completely explicit**.

---

## Summary of Main Results

Let $\mathsf{SHABC}$ denote the sharp higher $abc$ theorem off a single homogeneous hypersurface (`OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc` at `openai/math` commit `0a7d702ba75d`; at that exact commit, `SharpHigherABC` passed [Drew Sutherland's MIT independent verification suite](https://math.mit.edu/~drew/abc/) across all `1,189` modules — sandboxed `lake build`, Lean kernel replay, `lean4lean`, `con-leche`, `con-ron --compare`, `nanoda`, `Comparator v4.34.0`, and `#print axioms` restricted to `[propext, Classical.choice, Quot.sound]`). Our first two theorems use $\mathsf{SHABC}$ **only at $n \in \lbrace 2, 3 \rbrace$** ($3$-term and $4$-term sums).

| Reference | Result | External Input | Lean 4 Status |
| :--- | :--- | :--- | :--- |
| **Theorem 1.1** (§2) | **Erdős Problem #324 at degree $9$:** For all $n \ge 9$ and $M \ge M_0(n)$, $f_M(X) = (1 + MX)^n$ is a $B_2$ polynomial on $\mathbb{Z}_{\ge 0}$. Each proper homogeneous locus on $S_n : X_1^n + X_2^n = X_3^n + X_4^n$ contains only finitely many primitive strict positive collisions without Faltings' theorem via rational Belyi folding to $n = 2$ ($P = 1$) of $\mathsf{SHABC}$. | $\mathsf{SHABC}$ ($n \in \lbrace 2, 3 \rbrace$ in paper; `SharpHigherAbcProp` in Lean) | **Full end-to-end proof** of strict-pair polynomial Sidon existence (`Erdos324.erdos_324` & degree-$9$ progression $(1+MX)^9$ for $M \gt B_{\mathrm{all}}$; `0` `sorry`, `0` extra geometric axioms) |
| **Theorem 1.2** (§3) | **Homogeneous rational pair injections:** $J_t(X,Y) = X^9 + tY^9 : \mathbb{Q}^2 \hookrightarrow \mathbb{Q}$ is injective outside $O_\eta(B^{3/5+\eta})$ integers $1 \le t \le B$ and $O_\eta(B^{6/5+\eta})$ reduced rationals $\max(p,q) \le B$; for odd $N \ge 11$, the integer exceptional count is $O_{N,\eta}(B^{2/(N-6)+\eta})$. | $\mathsf{SHABC}$ ($n \in \lbrace 2, 3 \rbrace$) | **Core algebraic & Wronskian reductions verified** (`0` `sorry`: twist-free `SharpHigherAbcProp` off-locus bound, equal-order Wronskian loss $\le 2$, $\chi \ge 10/3$ in $g=0$ and $\chi \gt 0$ in $g=1$) |
| **Theorem 1.3** (§5) | **Generalized power Diophantine tuples:** At exponents where positive $k$-th powers form a $B_6$ sequence, for every $n \in \mathbb{Z} \setminus \lbrace 0 \rbrace$, any $S \subset \mathbb{Z}_ {\gt 0}$ with $ab + n \in \lbrace m^k : m \ge 0 \rbrace$ satisfies $\lvert S\rvert \le 3$; under positive $B_3$ and $n \ne 0$, no $K_ {2,3}$ configuration exists (sharpness for $n \gt 0$ constructed in Theorem 1.3(b)). | **None (Unconditional)** | **Full unconditional proof** of both Theorem 1.3(a) upper bounds (`0` `sorry`; Theorem 1.3(b) attainability constructions in §5) |
| **Theorem 1.4** (§4) | **Higher-order $B_h$ polynomials & pure powers:** One step $M \ge M_0(h)$ makes $(1+MX)^N$ a $B_h$ sequence simultaneously for all $N \ge (2h-1)^2$; pure $N$-th powers are $B_h$ for $N \ge N_0(h)$; and $\sum_{j=0}^{r-1} 3^j X_j^N : \mathbb{Q}^r \hookrightarrow \mathbb{Q}$ injects for all large odd $N$. | Empty-boundary bounded-degree Vojta ($\mathsf{Vojta}_{\mathrm{bd}}$) + Campana–Păun | Manuscript (§4) |
| **Theorem 1.5** (§6) | **Fermat octic surface $S_8$:** Although $S_8 : X_0^8 + X_3^8 = X_1^8 + X_2^8$ carries smooth genus $1$ space quartics over $\mathbb{Q}(2^{1/4})$, every $\mathbb{Q}$-defined divisor class lies in the rank $128$ span of the $192$ lines, obstructing any $\mathbb{Q}$-defined nonplanar elliptic quartic. | **None (Unconditional)** | Manuscript (§6.1) |

### Why Theorem 1.2 Requires New Geometry Beyond Applying $\mathsf{SHABC}$ Fiberwise

In Erdős #324, the Fermat surface $S_9$ is fixed, summands are symmetric (since $f(a)+f(b) = f(b)+f(a)\,$), and inputs are nonnegative integers. For $J_t(X,Y) = X^9 + tY^9 : \mathbb{Q}^2 \hookrightarrow \mathbb{Q}$, ordered rational collisions $x^9 - u^9 = t_0(z^9 - y^9)$ clear denominators to primitive pairs $(A, B'), (C, D) \in \mathbb{Z}^2$ with reduced ratio
$$\frac{A^9 - B'^9}{C^9 - D^9} = t_0\left(\frac{\lambda_2}{\lambda_1}\right)^9 = \frac{a}{b}, \qquad \gcd(|a|, b) = 1.$$
Passing to the twist-free primitive tuple $(bA^9, -bB'^9, -aC^9, aD^9)$ eliminates $t_0$ from the linear relation so that the exceptional form $P \in \mathbb{Q}[T_0, T_1, T_2]$ of $\mathsf{SHABC}$ is fixed **before** $t_0$ varies, yielding the uniform off-locus bound $\max(|A|,|B'|)\max(|C|,|D|) \ll t_0^{5/18}$.

On the surviving $\mathbb{Q}$-irreducible curves $C \subset \mathbb{P}^1 \times \mathbb{P}^1$ inside $P(f_2 A^9, -f_2 B'^9, -f_1 C^9) = 0$, a genus $0$ curve parametrized over $\mathbb{Q}$ produces $\asymp B^{2/\chi}$ parameters $t_0 \le B$ via $t_0$-orbifold points of Euler characteristic $\chi = 2g - 2 + \ell - \frac{1}{9}\sum (9 - g_Q)$. A naive $3 \times 3$ Wronskian estimate loses $3$ derivatives at every marked fiber, which falls short of the density-one threshold $\chi \gt 2$. Subtracting a scalar multiple of an equal-order vanishing column before differentiating raises the local valuation by $1$ and cuts the differentiation loss from $3$ to $2$, forcing $\chi \ge 10/3$ on every surviving genus $0$ component and yielding the $O_\eta(B^{3/5+\eta})$ exceptional bound.

---

## Repository Layout

```text
erdos-324/
├── paper/
│   ├── erdos_324_and_rational_injections.pdf   # Typeset manuscript (17 pages)
│   └── erdos_324_and_rational_injections.tex   # Self-contained AMS-LaTeX source
├── lean-standalone/                            # Self-contained Lean 4.35.0 + pure Mathlib package (Palomar-ready)
│   ├── lean-toolchain                          # leanprover/lean4:v4.35.0
│   ├── lakefile.toml                           # Lake configuration (Mathlib v4.35.0 only)
│   ├── lake-manifest.json                      # Pinned canonical Mathlib revision
│   ├── Challenge.lean                          # Compact human-auditable theorem statements (Mathlib only)
│   ├── Solution.lean                           # Comparator-matched proof assembly (0 sorry)
│   ├── comparator.json                         # Comparator configuration
│   ├── formalization.yaml                      # Formalization metadata (v0.4)
│   ├── Erdos324FromSharpHigherAbc.lean         # 8,392 lines: SharpHigherAbcProp → Erdős #324 at degree 9 (0 sorry)
│   └── RationalInjectionsAndTuples.lean        # 2,520 lines: X^9 + tY^9 core & unconditional B_6 tuples (0 sorry)
├── lean-openai/                                # Direct Lean 4.34.1 bridge against openai/math
│   ├── lean-toolchain                          # leanprover/lean4:v4.34.1
│   ├── lakefile.lean                           # Requires openai/math @ 0a7d702ba75db81ba09de7600adeefcd637588c1
│   └── Erdos324Unconditional.lean              # 8,098 lines: instantiates sharp_higher_abc → Erdos324.erdos_324
└── LICENSE                                     # Apache License 2.0
```

### Why Two Lean Directories?

* **[`lean-standalone/`](lean-standalone/) (Recommended for inspection, fast verification, and Palomar):** Compiles directly on canonical `Mathlib` (`v4.35.0`) in ~2 minutes with zero external research repository dependencies. [`Challenge.lean`](lean-standalone/Challenge.lean) states the four main formal theorems directly in standard `Mathlib` vocabulary (without auxiliary definitions), and [`Solution.lean`](lean-standalone/Solution.lean) discharges them via [`Erdos324FromSharpHigherAbc.lean`](lean-standalone/Erdos324FromSharpHigherAbc.lean) and [`RationalInjectionsAndTuples.lean`](lean-standalone/RationalInjectionsAndTuples.lean) with zero unproved geometric, Belyi, or Faltings hypotheses.
* **[`lean-openai/`](lean-openai/) (Unconditional end-to-end wrapper):** Imports `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` directly from `openai/math` (`lean4:v4.34.1`, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`) and applies `sharp_higher_abc` to discharge `SharpHigherAbcProp` with zero hypotheses.

---

## Key Lean Declarations

### 1. [`lean-standalone/Erdos324FromSharpHigherAbc.lean`](lean-standalone/Erdos324FromSharpHigherAbc.lean)
* `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp` — Token-for-token formal statement of $\mathsf{SHABC}$ (`normalizedLogDiscriminant`, `cost`, `charge`, `tupleHeight`, `radical`, `ratioField`).
* `Erdos324Reduction.irreducible_affineFermat9` — Double-Eisenstein proof that $T_0^9 + T_1^9 - T_2^9 - 1$ is irreducible over $\overline{\mathbb{Q}}$, ensuring $F_9 \nmid P(X_0^9, X_1^9, -X_2^9)$.
* `Erdos324Reduction.ultraproduct_curveField_of_unbounded_collisions` — Ultraproduct construction extracting a 1D function field $F/\overline{\mathbb{Q}}$ of transcendence degree $1$ from any unbounded sequence of primitive collisions on $V_+(Q) \cap S_9$.
* `kPlace_of_valuationSubring` & `s9_curve_tropical_certificate` — Algebraic construction of discrete curve places, $S_9$ Wronskian and pencil ramification bounds, rational Belyi folding ($\deg \psi \ge 3$), and Weak Riemann–Roch single-pole detectors.
* `homogeneousProperFiniteness9_of_sharpHigherAbc_only` — Tropical height/radical transfer from $F/\overline{\mathbb{Q}}$ to a finitely generated `NumberField` $E_0/\mathbb{Q}$, contradicting the $n = 2$ ($P = 1$) case of `SharpHigherAbcProp`.
* `all_large_deg9_powerPoly_of_sharpHigherAbc` — Proves that for all $M \gt B_{\mathrm{all}}$, $f(X) = (1 + MX)^9$ has degree $9$ and injective pairwise sums on $\lbrace (a, b) \in \mathbb{N}^2 \mid a \lt b \rbrace$.
* `erdos_324_of_sharpHigherAbc` — Top-level theorem proving Erdős Problem #324 (`∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn ...`) from `SharpHigherAbcProp` alone (`#print axioms`: `[propext, Classical.choice, Quot.sound]`).

### 2. [`lean-standalone/RationalInjectionsAndTuples.lean`](lean-standalone/RationalInjectionsAndTuples.lean)
* `RationalInjectionsAndTuples.diagPoly9_injective_iff_of_pow9_mul` — Ninth-power twist invariance $J_{t_0 v^9}(x,y) = J_{t_0}(x, vy)$.
* `RationalInjectionsAndTuples.sharpHigherAbc_twistFree_offLocus_bound` — Twist-uniform $\mathsf{SHABC}$ ($n = 2, 3$) bound $(\max(|A|,|B'|)\max(|C|,|D|))^{9/4} \le C_0 t_0^{5/8}$ off a single $t_0$-independent homogeneous polynomial $P$.
* `RationalInjectionsAndTuples.polyWronskian3_equal_order_cancellation_field` — Equal-order $3 \times 3$ Wronskian column cancellation ($X^{2m-2} \mid W(X^m u_1, X^m u_2, f_3)$, local loss $\le 2$).
* `RationalInjectionsAndTuples.curveChi_ge_ten_thirds_of_genus_zero` & `curveChi_pos_of_genus_one` — Orbifold Euler characteristic bounds $\chi \ge 10/3$ ($g = 0$) and $\chi \ge 3/4 > 0$ ($g = 1$).
* `RationalInjectionsAndTuples.four_vertex_second_moment_vandermonde` & `diophantine_tuple_card_le_three_of_posB6` — Unconditional four-vertex Vandermonde proof that positive $B_6$ implies $\lvert S\rvert \le 3$ for generalized $k$-th power Diophantine tuples, plus `no_two_against_three_of_posB3`.

---

## Reproducing the Verification

### Standalone Lean 4.35.0 Package (`lean-standalone/`)
Requires [`elan`](https://github.com/leanprover/elan):
```bash
cd lean-standalone
lake exe cache get
lake build
```
Every file ends with `#print axioms` checks confirming zero `sorry`, zero `native_decide`, and only `[propext, Classical.choice, Quot.sound]`. Public sandboxed verification logs checking [`Challenge.lean`](lean-standalone/Challenge.lean) against [`Solution.lean`](lean-standalone/Solution.lean) with `Comparator` and the independent Lean kernels `con-ron` and `nanoda` (at commit `3ad8ae3`) are available at:
* **Official Palomar Registry record:** [`PALOMAR-2026-12-18-000134`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134&version=1) ([canonical JSON](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000134-v1.json) · [`PalomarSubmission` verification run `#49502979543`](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49502979543))
* **Repository preflight workflow run:** [`gdroguski/erdos-324` run `#49499625945`](https://github.com/gdroguski/erdos-324/actions/runs/49499625945)

### `openai/math` Unconditional Wrapper (`lean-openai/`)
> **Note:** Building `lean-openai/` fetches and compiles the upstream `openai/math` repository (~200k lines of Lean `4.34.1`), which requires significant RAM and build time unless paired with a prebuilt `.olean` cache for commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.
```bash
cd lean-openai
lake update
lake exe cache get
lake build
```

### Compiling the Paper (`paper/`)
With [`tectonic`](https://tectonic-typesetting.github.io/) or standard TeX Live (`pdflatex`):
```bash
tectonic -X compile paper/erdos_324_and_rational_injections.tex
```

---

## Citation

```bibtex
@misc{roguski2026erdos324,
  author       = {Roguski, Grzegorz},
  title        = {Degree-Nine Polynomial {S}idon Sets, Diagonal Rational Pair Injections, and Higher-Order Sum Uniqueness},
  year         = {2026},
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25206448},
  url          = {https://doi.org/10.5281/zenodo.25206448}
}
```

---

## License & Attribution

Licensed under the [Apache License 2.0](LICENSE). Portions of the 1D function-field divisor/Weak Riemann–Roch API, rational Belyi folding, and derivation lifting in `Erdos324FromSharpHigherAbc.lean` are adapted to Lean `4.35.0` from [`openai/math`](https://github.com/openai/math) (Apache-2.0) and [`mathlib4`](https://github.com/leanprover-community/mathlib4) (Apache-2.0). We gratefully acknowledge OpenAI's December 2026 release (`SharpHigherABC` and `Vojta`) and Andrew Sutherland's independent verification reports.
