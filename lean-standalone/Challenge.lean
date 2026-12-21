module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Degree-Nine Polynomial Sidon Sets and Generalized Power Diophantine Tuples

This file specifies the four statements checked against `Solution.lean`.
References are to *Degree-Nine Polynomial Sidon Sets, Diagonal Rational Pair Injections,
and Higher-Order Sum Uniqueness*, v1.0.1 (Zenodo concept DOI `10.5281/zenodo.25206447`).

1. **`Sidon324.erdos_324_of_sharpHigherAbc` (Theorem 1.2, existence consequence).**
   From sharp higher `abc`, obtain a polynomial in `ℤ[X]` with distinct pair sums on
   `0 ≤ a < b`. This is the strict-pair statement of Erdős Problem #324.
2. **`Sidon324.degree_nine_of_sharpHigherAbc` (Theorem 1.2, degree nine).**
   For every sufficiently large natural `M`, the polynomial `(1 + M X)^9` has degree
   nine and has the strict-pair property. The paper also treats higher degrees and
   diagonal pairs. Both Lean declarations assume the inequality for every `n ≥ 2`.
   The paper assumes only `n = 2` (with `P = 1`) and `n = 3`, the two cases used.
   On the Fermat nonic each proper homogeneous locus contains only finitely many
   primitive strict positive collisions. Curve components can still exist.
3. **`Sidon324.diophantine_tuple_card_le_three_of_posB6` (Theorem 1.4(a)).**
   If sums of six positive `k`-th powers determine the multiset of bases, a set
   of positive integers whose distinct pair products plus a fixed nonzero integer
   shift are nonnegative `k`-th powers has at most three elements.
4. **`Sidon324.bipartite_diophantine_card_eq_two_of_posB3` (Theorem 1.4(a)).**
   Assume the corresponding uniqueness for three positive powers. For a nonzero
   integer shift and two sets of at least two positive integers each, if every
   shifted cross-product is a nonnegative `k`-th power, both sets have size two.

The two bounds are implications at exponents satisfying the indicated premise.
A false premise makes the implication vacuous, as at `k = 2` where
`1² + 8² = 4² + 7²` and both sides can be padded with ones.
The positive-shift constructions attaining the bounds are in Theorem 1.4(b)
of the manuscript and lie outside these four statements.
-/

public section

open NumberField IsDedekindDomain
open scoped Classical Polynomial

/-- **Erdős Problem #324 from Sharp Higher `abc` (Theorem 1.2, existence consequence):**
Assuming sharp higher `abc` for all `n ≥ 2` over number fields off a proper homogeneous hypersurface
(`P = 1` when `n = 2`), there exists `f ∈ ℤ[X]` whose pairwise sums `f(a) + f(b)` are injective on
`{(a, b) ∈ ℕ × ℕ | a < b}`. -/
theorem Sidon324.erdos_324_of_sharpHigherAbc :
    (∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
      ∃ P : MvPolynomial (Fin n) ℚ,
        P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
            (a : Fin (n + 1) → E),
            ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
              Height.logHeight a / Module.finrank ℚ E ≤
                (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                    if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                    else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                    Module.finrank ℚ E) +
                C * ((Module.finrank ℚ F : ℝ) ^ u *
                  (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))) →
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  sorry

/-- **Explicit Degree-Nine Polynomial Sidon Family from Sharp Higher `abc` (Theorem 1.2):**
Under sharp higher `abc` for every `n ≥ 2`, there exists `B : ℕ` such that for every integer step
`M > B`, the polynomial `f_M(X) = (1 + M X)^9 ∈ ℤ[X]` has `natDegree = 9` and distinct pairwise
sums on `{(a, b) ∈ ℕ × ℕ | a < b}`. -/
theorem Sidon324.degree_nine_of_sharpHigherAbc :
    (∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
      ∃ P : MvPolynomial (Fin n) ℚ,
        P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (n = 2 → P = 1) ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
            (a : Fin (n + 1) → E),
            ∑ i, a i = 0 → (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
            Module.finrank F (IntermediateField.adjoin F {x : E | ∃ i j, a i / a j = x}) ≤ b →
              Height.logHeight a / Module.finrank ℚ E ≤
                (1 + ε) * ((∑ᶠ v : HeightOneSpectrum (𝓞 E),
                    if ∀ i j, v.valuation E (a i) = v.valuation E (a j) then (0 : ℝ)
                    else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E) +
                  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
                    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm) /
                    Module.finrank ℚ E) +
                C * ((Module.finrank ℚ F : ℝ) ^ u *
                  (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))) →
    ∃ B : ℕ, ∀ M : ℕ, B < M →
      let f : ℤ[X] := (1 + Polynomial.C (M : ℤ) * Polynomial.X) ^ 9
      f.natDegree = 9 ∧
        {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) := by
  sorry

/-- **Generalized Power Diophantine Tuple Bound under Positive `B_6` (Theorem 1.4(a)):**
If `6`-element multisets of strictly positive integers are uniquely determined by
the sum of their `k`-th powers, then for every nonzero shift `n ∈ ℤ`, any finite set `S` of
positive integers whose distinct pairwise products shifted by `n` are nonnegative `k`-th powers has
cardinality `|S| ≤ 3`. -/
theorem Sidon324.diophantine_tuple_card_le_three_of_posB6
    {k : ℕ}
    (hB6 : ∀ x y : Multiset ℕ, x.card = 6 → y.card = 6 →
      (∀ v ∈ x, 0 < v) → (∀ v ∈ y, 0 < v) →
      (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y)
    {n : ℤ} (hn : n ≠ 0)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ r : ℕ, (r : ℤ) ^ k = (x : ℤ) * (y : ℤ) + n) :
    S.card ≤ 3 := by
  sorry

/-- **Bipartite Generalized Power Diophantine Tuple Bound under Positive `B_3` (Theorem 1.4(a)):**
If `3`-element multisets of strictly positive integers are uniquely determined by
the sum of their `k`-th powers, then for every nonzero shift `n ∈ ℤ` and finite sets `A, B` of
positive integers with `|A| ≥ 2` and `|B| ≥ 2` whose cross-products shifted by `n` are nonnegative
`k`-th powers, one has `|A| = 2 ∧ |B| = 2`. -/
theorem Sidon324.bipartite_diophantine_card_eq_two_of_posB3
    {k : ℕ}
    (hB3 : ∀ x y : Multiset ℕ, x.card = 3 → y.card = 3 →
      (∀ v ∈ x, 0 < v) → (∀ v ∈ y, 0 < v) →
      (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y)
    {n : ℤ} (hn : n ≠ 0)
    (A B : Finset ℕ) (hA_pos : ∀ x ∈ A, 0 < x) (hB_pos : ∀ y ∈ B, 0 < y)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ∃ r : ℕ, (r : ℤ) ^ k = (a : ℤ) * (b : ℤ) + n) :
    A.card = 2 ∧ B.card = 2 := by
  sorry

end
