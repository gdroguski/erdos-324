# Degree-Nine Polynomial Sidon Sets, Diagonal Rational Pair Injections, and Higher-Order Sum Uniqueness

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25206447-007ec6)](https://doi.org/10.5281/zenodo.25206447) [![ORCID](https://img.shields.io/badge/ORCID-0009--0005--8544--3373-A6CE39?logo=orcid&logoColor=white)](https://orcid.org/0009-0005-8544-3373) [![Palomar Registry](https://data.palomar-registry.org/badges/PALOMAR-2026-12-18-000134.svg)](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134)

**Author:** Grzegorz Roguski ([ORCID `0009-0005-8544-3373`](https://orcid.org/0009-0005-8544-3373) · `g.d.roguski@gmail.com`)\
**Paper:** [`paper/erdos_324_and_rational_injections.pdf`](paper/erdos_324_and_rational_injections.pdf) ([LaTeX source](paper/erdos_324_and_rational_injections.tex)) · [Release v1.0.1](https://github.com/gdroguski/erdos-324/releases/tag/v1.0.1) · [Zenodo PDF edition](https://doi.org/10.5281/zenodo.25484507)\
**Lean 4 Formalizations:** [`lean-standalone/`](lean-standalone/) (Mathlib v4.35.0) · [`lean-openai/`](lean-openai/) (Lean v4.34.1) · [Palomar Registry](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134) · [Verification scope](#what-lean-checks)

---

## Overview

The paper gives a degree-nine solution to [Erdős Problem #324](https://www.erdosproblems.com/324) using sharp higher $abc$. The same arithmetic input, combined with a Wronskian estimate, gives a family of polynomials $X^9 + tY^9$ that distinguish **ordered** pairs of rational numbers for a density-one set of positive integers $t$.

The paper also studies higher-order sum uniqueness, bounds on power Diophantine tuples and an obstruction to elliptic quartics defined over $\mathbb{Q}$ on the Fermat octic. Section 7 explains which statements are formalized in Lean and which are proved in the manuscript.

### Erdős Problem #324

Can an integer polynomial have all its pair sums distinct? Here each pair consists of two different nonnegative integers. The order is fixed by taking $a \lt b$.

For every sufficiently large integer $M$, take

$$f_M(X)=(1+MX)^9.$$

Knowing $f_M(a)+f_M(b)$ determines the pair. The argument uses sharp higher $abc$ to bound collisions away from an exceptional locus. A proper homogeneous locus on the Fermat nonic can contain curves. The proof shows that it contains only finitely many primitive strict positive collisions. Rational Belyi folding supplies this finiteness without a separate Faltings hypothesis.

---

## What Lean checks

The [four statements](lean-standalone/Challenge.lean) and [their proofs](lean-standalone/Solution.lean) use Lean and Mathlib 4.35.0. The references below follow the PDF, where Definition 1.1 introduces sharp higher $abc$.

| Manuscript | Formal statement | Hypotheses |
| --- | --- | --- |
| Theorem 1.2, existence | Some $f \in \mathbb{Z}[X]$ has distinct sums for $0 \le a \lt b$. | Sharp higher $abc$ for all $n \ge 2$ |
| Theorem 1.2, degree nine | For all sufficiently large $M$, $(1+MX)^9$ has degree nine and distinct sums for $0 \le a \lt b$. | Sharp higher $abc$ for all $n \ge 2$ |
| Theorem 1.4(a), ordinary tuples | A finite set $S$ of positive integers whose shifted products of distinct elements are nonnegative $k$-th powers has $\lvert S\rvert \le 3$. | Nonzero integer shift and positive $B_6$ |
| Theorem 1.4(a), bipartite tuples | If two finite sets of positive integers each have size at least two and every shifted cross-product is a nonnegative $k$-th power, then both have size two. | Nonzero integer shift and positive $B_3$ |

**Scope of the Erdős proof.** The paper uses only $n=2$ and $n=3$ of sharp higher $abc$ and treats every degree $d \ge 9$, including pairs with $a=b$. The two Lean statements assume the inequality for every $n \ge 2$ and concern strict pairs. The separate [Lean 4.34.1 bridge](lean-openai/Erdos324Unconditional.lean) supplies the premise from [the pinned upstream theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Vojta/Unbounded/SharpHigherAbc.lean) for the **strict-pair existence theorem** `Erdos324.erdos_324`. [Andrew Sutherland’s verification](https://math.mit.edu/~drew/abc/) concerns the upstream input.

**Scope of the tuple results.** Positive $B_h$ means that the sum of $h$ positive $k$-th powers determines the multiset of bases. Both bounds are implications at exponents satisfying the indicated premise. For example, $1^2+8^2=4^2+7^2$ can be padded with ones to disprove both premises at $k=2$. The positive-shift constructions attaining the bounds are in Theorem 1.4(b) of the paper. They are outside the four formal statements.

[Tsang and Yip, Theorem 2.2](https://arxiv.org/abs/2607.01165) obtain a bound of five under Lander–Parkin–Selfridge (LPS) for $k \ge 7$ and nonzero shift. [Yachi’s determinant argument](https://github.com/yachi/lean-playground/blob/main/LeanPlayground/DiophantineTuples/IntegerFive.lean) gives four under those assumptions. Cancelling common bases in two unequal six-term multisets leaves at most twelve terms, whereas LPS requires at least $k$. Thus LPS implies positive $B_6$ for $k \ge 13$, giving three in that range. For $7 \le k \le 12$ our argument still requires positive $B_6$.

## Other results in the paper

| Reference | Result and inputs | Formal coverage |
| --- | --- | --- |
| Theorem 1.3, §3 | Under the same two cases of sharp higher $abc$, $X^9+tY^9$ is injective on $\mathbb{Q}^2$ with at most $O_\eta(B^{3/5+\eta})$ exceptional positive integers $t \le B$ and $O_\eta(B^{6/5+\eta})$ exceptional positive rationals of height at most $B$. | [Rescaling, off-locus bounds and Wronskian estimates](lean-standalone/RationalInjectionsAndTuples.lean). The full density estimate is a written proof. |
| Theorem 1.5, §4 | Under bounded-degree Vojta and Campana–Păun positivity, one progression works simultaneously for $N \ge (2h-1)^2$. The paper also treats pure powers and higher-dimensional rational injections. | Written proof |
| Theorem 1.6, §6 | A Galois obstruction excludes nonplanar geometrically integral quartics of geometric genus one defined over $\mathbb Q$ on the Fermat octic. | Written proof |

### Why the rational injection problem needs a separate argument

In Erdős #324, the Fermat surface $S_9$ is fixed, summands are symmetric, and inputs are nonnegative integers. For $J_t(X,Y) = X^9 + tY^9 : \mathbb{Q}^2 \hookrightarrow \mathbb{Q}$, ordered rational collisions $x^9 - u^9 = t_0(z^9 - y^9)$ clear denominators to primitive pairs $(A, B'), (C, D) \in \mathbb{Z}^2$ with reduced ratio

$$\frac{A^9 - B'^9}{C^9 - D^9} = t_0\left(\frac{\lambda_2}{\lambda_1}\right)^9 = \frac{a}{b}, \qquad \gcd(|a|, b) = 1.$$

Passing to the twist-free primitive tuple $(bA^9, -bB'^9, -aC^9, aD^9)$ eliminates $t_0$ from the linear relation so that the exceptional form $P \in \mathbb{Q}[T_0, T_1, T_2]$ of sharp higher $abc$ is fixed **before** $t_0$ varies, yielding the uniform off-locus bound $\max(|A|,|B'|)\max(|C|,|D|) \ll t_0^{5/18}$.

On the surviving $\mathbb{Q}$-irreducible curves $C \subset \mathbb{P}^1 \times \mathbb{P}^1$ inside $P(f_2 A^9, -f_2 B'^9, -f_1 C^9) = 0$, a genus $0$ curve parametrized over $\mathbb{Q}$ contributes at most $O_\eta(B^{2/\chi+\eta})$ parameters $t_0 \le B$ via $t_0$-orbifold points of Euler characteristic $\chi = 2g - 2 + \ell - \frac{1}{9}\sum (9 - g_Q)$. A naive $3 \times 3$ Wronskian estimate loses $3$ derivatives at every marked fiber, which falls short of the density-one threshold $\chi \gt 2$. Subtracting a scalar multiple of an equal-order vanishing column before differentiating raises the local valuation by $1$ and cuts the differentiation loss from $3$ to $2$, forcing $\chi \ge 10/3$ on every surviving genus $0$ component and yielding the $O_\eta(B^{3/5+\eta})$ exceptional bound.

---

## Lean projects

* [Standalone](lean-standalone/) uses canonical Mathlib and includes all four statements, proofs, the [comparison configuration](lean-standalone/comparator.json) and [source alignment](lean-standalone/formalization.yaml).
* [OpenAI bridge](lean-openai/) uses the upstream toolchain, Lean 4.34.1, and `openai/math` at `0a7d702ba75db81ba09de7600adeefcd637588c1`. This is a separate build.

## Key Lean Declarations

### 1. [`lean-standalone/Erdos324FromSharpHigherAbc.lean`](lean-standalone/Erdos324FromSharpHigherAbc.lean)
* `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp` — Formal statement of $\mathsf{SHABC}$ (`normalizedLogDiscriminant`, `cost`, `charge`, `tupleHeight`, `radical`, `ratioField`).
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
* `RationalInjectionsAndTuples.four_vertex_second_moment_vandermonde` & `diophantine_tuple_card_le_three_of_posB6` — For a nonzero shift, the four-vertex Vandermonde proof that positive $B_6$ implies $\lvert S\rvert \le 3$ for generalized $k$-th power Diophantine tuples, plus `no_two_against_three_of_posB3`.

---

## Reproducing the Verification

### Standalone Lean 4.35.0 Package (`lean-standalone/`)
Requires [`elan`](https://github.com/leanprover/elan):
```bash
cd lean-standalone
lake exe cache get
lake build Challenge Solution
lake build
```
`Challenge.lean` has four intentional `sorry` placeholders that state the comparison targets. `Solution.lean` imports only the proof modules. All four solution declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Run `lake env lean CheckAxioms.lean` to print the four reports.

[Palomar version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-18-000134&version=1) records commit [`3ad8ae3`](https://github.com/gdroguski/erdos-324/tree/3ad8ae3edb525fbc724b957f4c702ce18ec48feb) and its [Comparator, con-ron and nanoda checks](https://github.com/PalomarRegistry/PalomarSubmission/actions/runs/49502979543). The [registry record](https://data.palomar-registry.org/entries/PALOMAR-2026-12-18-000134-v1.json) retains the original editorial warnings. Release v1.0.1 corrects the scope descriptions and references, keeping the four statement types and proofs unchanged. The [v1.0.1 preflight](https://github.com/gdroguski/erdos-324/actions/runs/50776370014) and the separate [upstream bridge build](https://github.com/gdroguski/erdos-324/actions/runs/50776367064) both passed on [the release commit](https://github.com/gdroguski/erdos-324/commit/d9acd903ee60ecd624b0498a1d0225c4c45a3b31).

### Strict-pair existence using `openai/math` (`lean-openai/`)
The [manual GitHub workflow](.github/workflows/lean-openai.yml) performs this larger build on a clean runner. The [build script](lean-openai/verify.sh) runs Lake in the pinned upstream checkout so its dependency patches resolve correctly. The first run downloads the upstream project and its dependencies. Start in the repository root.

```bash
cd lean-openai
lake build
```

### Compiling the Paper (`paper/`)
With [`tectonic`](https://tectonic-typesetting.github.io/) or standard TeX Live (`pdflatex`):
```bash
tectonic -X compile paper/erdos_324_and_rational_injections.tex
```

---

## Citation

The DOI below resolves to the latest version. Include the release tag or exact commit when citing a specific proof.

```bibtex
@misc{roguski2026erdos324,
  author       = {Roguski, Grzegorz},
  title        = {Degree-Nine Polynomial {S}idon Sets, Diagonal Rational Pair Injections, and Higher-Order Sum Uniqueness},
  year         = {2026},
  publisher    = {Zenodo},
  version      = {1.0.1},
  doi          = {10.5281/zenodo.25206447},
  url          = {https://doi.org/10.5281/zenodo.25206447}
}
```

---

## License & Attribution

Grzegorz Roguski directed the research. Google Gemini and OpenAI Codex provided substantial assistance with mathematical exploration, writing, formalization and verification.

Licensed under the [Apache License 2.0](LICENSE). Portions of the 1D function-field divisor/Weak Riemann–Roch API, rational Belyi folding, and derivation lifting in `Erdos324FromSharpHigherAbc.lean` are adapted to Lean `4.35.0` from [`openai/math`](https://github.com/openai/math) (Apache-2.0) and [`mathlib4`](https://github.com/leanprover-community/mathlib4) (Apache-2.0). We gratefully acknowledge OpenAI's December 2026 release (`SharpHigherABC` and `Vojta`) and Andrew Sutherland's independent verification reports.
