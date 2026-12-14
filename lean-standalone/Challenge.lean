module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RamificationInertia.Basic

/-!
# Degree-Nine Polynomial Sidon Sets, Wronskian Cancellation, and Generalized Power Diophantine Tuples

This Challenge module states five machine-checked results from the companion manuscript
*Degree-Nine Polynomial Sidon Sets, Diagonal Rational Pair Injections, and Higher-Order Sum
Uniqueness* (`10.5281/zenodo.25206448`), expressed directly in `Mathlib` without auxiliary
definitions:

1. **`Sidon324.erdos_324_of_sharpHigherAbc` (Theorem 1.1, existence consequence):**
   Assuming the sharp higher `abc` inequality over number fields off a single homogeneous
   hypersurface (`OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc`, applied only at `n = 2` with
   `P = 1` and `n = 3`), Erdős Problem #324 holds: there exists `f ∈ ℤ[X]` whose pairwise sums
   `f(a) + f(b)` on `0 ≤ a < b` are all distinct.
2. **`Sidon324.degree_nine_of_sharpHigherAbc` (Theorem 1.1, explicit degree-nine family):**
   Under the same sharp higher `abc` premise, there exists `B : ℕ` such that for every integer step
   `M > B`, the degree-nine polynomial `f_M(X) = (1 + M X)^9 ∈ ℤ[X]` has degree `9` and distinct
   pairwise sums `f_M(a) + f_M(b)` for `0 ≤ a < b`. One-dimensional exceptional components on the
   Fermat nonic surface `S_9 : X_0^9 + X_1^9 = X_2^9 + X_3^9` are ruled out inside `Mathlib`
   without assuming Faltings' theorem, via double-Eisenstein irreducibility, ultraproduct function
   fields, Wronskian and pencil ramification bounds, rational Belyi folding to `n = 2` (`P = 1`),
   and Weak Riemann–Roch single-pole detectors.
3. **`Sidon324.diophantine_tuple_card_le_three_of_posB6` (Theorem 1.3(a), unconditional):**
   Unconditionally, if positive `k`-th powers form a `B_6` sequence (`6`-fold sums of positive
   `k`-th powers determine the multiset of bases), then for every nonzero shift `n ∈ ℤ` and every
   finite set `S ⊂ ℤ_{>0}` whose distinct elements satisfy `x y + n = r^k` (`r ≥ 0`), one has the
   sharp upper bound `|S| ≤ 3`.
4. **`Sidon324.bipartite_diophantine_card_eq_two_of_posB3` (Theorem 1.3(b), unconditional):**
   Unconditionally, if positive `k`-th powers form a `B_3` sequence, then for every nonzero shift
   `n ∈ ℤ` and finite sets `A, B ⊂ ℤ_{>0}` with `|A| ≥ 2` and `|B| ≥ 2` such that `a b + n` is a
   nonnegative `k`-th power for all `a ∈ A, b ∈ B`, one has `|A| = 2` and `|B| = 2`.
5. **`Sidon324.wronskian3_equal_order_cancellation` (Lemma 3.4, unconditional):**
   Unconditionally over `ℚ[X]`, if two entries `X^m u_1, X^m u_2` share a root at `X = 0` of
   multiplicity `m ≥ 1` with `u_1(0) ≠ 0`, then `X^(2m - 2)` divides the `3 × 3` polynomial
   Wronskian of `(X^m u_1, X^m u_2, f_3)`, cutting local differentiation loss from `3` to `2` in
   the `J_t(X, Y) = X^9 + t Y^9 : ℚ² ↪ ℚ` rational pair injection theorem (Theorem 1.2).
-/

public section

open NumberField IsDedekindDomain
open scoped Classical Polynomial

/-- **Erdős Problem #324 from Sharp Higher `abc` (Theorem 1.1, existence consequence):**
Assuming the sharp higher `abc` inequality over number fields off a proper homogeneous hypersurface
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

/-- **Explicit Degree-Nine Polynomial Sidon Family from Sharp Higher `abc` (Theorem 1.1):**
Under the same sharp higher `abc` inequality, there exists `B : ℕ` such that for every integer step
`M > B`, the polynomial `f_M(X) = (1 + M X)^9 ∈ ℤ[X]` has degree `9` and distinct pairwise sums on
`{(a, b) ∈ ℕ × ℕ | a < b}`. -/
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

/-- **Sharp Generalized Power Diophantine Tuple Bound under Positive `B_6` (Theorem 1.3(a)):**
Unconditionally, if `6`-element multisets of positive integers are uniquely determined by the sum
of their `k`-th powers, then for every nonzero shift `n ∈ ℤ`, any finite set `S` of positive
integers whose distinct pairwise products shifted by `n` are nonnegative `k`-th powers has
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

/-- **Bipartite Generalized Power Diophantine Tuple Bound under Positive `B_3` (Theorem 1.3(b)):**
Unconditionally, if `3`-element multisets of positive integers are uniquely determined by the sum
of their `k`-th powers, then for every nonzero shift `n ∈ ℤ` and finite sets `A, B` of positive
integers with `|A| ≥ 2` and `|B| ≥ 2` whose cross-products shifted by `n` are nonnegative `k`-th
powers, one has `|A| = 2 ∧ |B| = 2`. -/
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

/-- **Equal-Order `3 × 3` Polynomial Wronskian Cancellation (Lemma 3.4):**
Unconditionally over `ℚ[X]`, if `1 ≤ m` and `u₁(0) ≠ 0`, then `X^(2m - 2)` divides the `3 × 3`
Wronskian determinant of `(X^m u₁, X^m u₂, f₃)`. -/
theorem Sidon324.wronskian3_equal_order_cancellation
    {m : ℕ} (hm : 1 ≤ m) (u₁ u₂ f₃ : ℚ[X]) (hu₁ : u₁.eval 0 ≠ 0) :
    let f₁ : ℚ[X] := Polynomial.X ^ m * u₁
    let f₂ : ℚ[X] := Polynomial.X ^ m * u₂
    (Polynomial.X : ℚ[X]) ^ (2 * m - 2) ∣
      (f₁ * (Polynomial.derivative f₂ * Polynomial.derivative (Polynomial.derivative f₃) -
          Polynomial.derivative f₃ * Polynomial.derivative (Polynomial.derivative f₂)) -
        f₂ * (Polynomial.derivative f₁ * Polynomial.derivative (Polynomial.derivative f₃) -
          Polynomial.derivative f₃ * Polynomial.derivative (Polynomial.derivative f₁)) +
        f₃ * (Polynomial.derivative f₁ * Polynomial.derivative (Polynomial.derivative f₂) -
          Polynomial.derivative f₂ * Polynomial.derivative (Polynomial.derivative f₁))) := by
  sorry

end
