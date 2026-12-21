module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Homogeneous Degree-Nine Rational Pair Injections & Generalized Power Diophantine Tuples

This self-contained Lean `4.35.0` module formalizes three algebraic and Diophantine pillars
accompanying *Degree-Nine Polynomial Sidon Sets, Diagonal Rational Pair Injections, and
Higher-Order Sum Uniqueness*, with zero `sorry`, zero custom `axiom`, and `#print axioms`
verification across every public declaration:

1. **Part 1 — Twist-Uniform `SharpHigherAbcProp` Reduction for `J_t(X, Y) = X^9 + t Y^9` (Paper §3.1):**
   - Defines `diagPoly9 t x y := x ^ 9 + t * y ^ 9`, proves ninth-power rescaling invariance
     `t = t₀ * v ^ 9` (`v ≠ 0`), clears denominators of nontrivial rational collisions to primitive
     integer pairs `(A, B')`, `(C, D)` and reduced twist ratio `a / b = (A^9 - B'^9) / (C^9 - D^9)`,
     proves collective primitivity of `(b * A^9, -b * B'^9, -a * C^9, a * D^9)`, establishes the
     ninth-power-free radical bound `rad(|a * b|) ^ 9 ≤ t₀ ^ 8 * (|a| * b)` and
     `rad(|a * b|)^(1 + ε) * |a * b|^(-1/2) ≤ t₀^(1/2 + ε)` (`0 ≤ ε ≤ 7/2`), and applies
     `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp` at `n = 3` (`A * B' * C * D ≠ 0`) and
     `n = 2, P = 1` (`A * B' * C * D = 0`) over `F = E = ℚ` (`ε = 1/8`) to obtain the uniform
     off-locus height bound `(max |A| |B'| * max |C| |D|)^(9/4) ≤ C₀ * t₀^(5/8)` off a single
     homogeneous polynomial `P : MvPolynomial (Fin 3) ℚ` independent of `t₀`.

2. **Part 2 — Equal-Order Wronskian Column Cancellation & Orbifold Characteristic Bounds (Paper §3.2):**
   - Formalizes `3 × 3` polynomial Wronskian column subtraction raising equal-order columns
     `f₁ = X^m u₁, f₂ = X^m u₂` (`u₁(0), u₂(0) ≠ 0`, `m ≥ 1`) to valuation `≥ m + 1` after constant
     column elimination, proving `X ^ (2 * m - 2) ∣ polyWronskian3 f₁ f₂ f₃` (local loss `≤ 2`,
     together with sharpness), the marked local-loss bound `δ_Q ≤ 2 + (2/9)(m₁ + m₂ - 2 g_Q)`,
     global Wronskian loss summation, and the orbifold Euler characteristic bounds `χ ≥ 10/3`
     (`g = 0`) and `χ > 0` (`g = 1`).

3. **Part 3 — Generalized Power Diophantine Tuples via the Four-Vertex Vandermonde Identity (Paper §5):**
   - Formalizes the four-vertex first- and second-moment identities (`∑ P_i S_{i+1} = ∑ P_i S_{i-1}`
     and Vandermonde discrepancy `2 * a * b * c * d * (P₂ - P₁) * (P₃ - P₁) * (P₃ - P₂) ≠ 0`),
     proving both upper bounds in Theorem 1.4(a) for nonzero integer shifts. Positive `B_6`
     excludes generalized quadruples (`|S| ≤ 3`), and positive `B_3` excludes `(2, 3)` bipartite
     tuples. The examples attaining the bounds in Theorem 1.4(b) are in the paper.
-/

@[expose] public section

set_option Elab.async false

noncomputable section

-- ============================================================================
-- Main Formalization Namespace
-- ============================================================================

namespace RationalInjectionsAndTuples

-- ============================================================================
-- Exact OpenAI / Sutherland Specification (`OAI.NumberTheory.Vojta.Unbounded`)
-- ============================================================================

namespace OAI.NumberTheory.Vojta

/-- Normalized logarithmic discriminant `log |discr F| / [F : ℚ]`, matching
`Sutherland_SharpHigherABC_Spec.lean` lines 9–10 token-for-token. -/
def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

namespace Unbounded

open NumberField IsDedekindDomain

/-- Base-field cost `Bᵤ(F)`, matching `Sutherland_SharpHigherABC_Spec.lean` lines 17–18. -/
def cost (u : ℝ) (F : Type) [Field F] [NumberField F] : ℝ :=
  (Module.finrank ℚ F : ℝ) ^ u * (1 + normalizedLogDiscriminant F)

/-- Relative ramification `T(E/F)`, matching `Sutherland_SharpHigherABC_Spec.lean` lines 21–25. -/
def charge (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] : ℝ :=
  (∑ᶠ w : HeightOneSpectrum (𝓞 E),
    ((w.asIdeal.ramificationIdx (𝓞 F) : ℝ) - 1) * Real.log w.asIdeal.absNorm)
    / Module.finrank ℚ E

/-- Absolute logarithmic projective height of a tuple, matching lines 33–34. -/
def tupleHeight {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  Height.logHeight a / Module.finrank ℚ E

open Classical in
/-- Logarithmic radical counting each prime with unequal coordinate orders once,
matching `Sutherland_SharpHigherABC_Spec.lean` lines 39–42. -/
def radical {ι E : Type} [Field E] [NumberField E] (a : ι → E) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 E),
    if ∀ i j, v.valuation E (a i) = v.valuation E (a j)
    then 0 else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ E

/-- Field generated over `F` by the ratios of coordinates, matching lines 45–47. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher `abc` (`Theorem B`), matching `Sutherland_SharpHigherABC_Spec.lean` lines 50–63
and `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc` token-for-token. -/
def SharpHigherAbcProp : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end Unbounded
end OAI.NumberTheory.Vojta

open NumberField IsDedekindDomain MvPolynomial
open OAI.NumberTheory.Vojta OAI.NumberTheory.Vojta.Unbounded
open scoped Polynomial

-- ============================================================================
-- PART 1: Twist-Free `SharpHigherAbcProp` Reduction & Off-Locus Bound for
-- `J_t(X, Y) = X^9 + t * Y^9` (Paper §3)
-- ============================================================================

/-! ### Section 1A: Diagonal Ninth-Degree Form & Ninth-Power Rescaling Invariance -/

/-- Diagonal homogeneous ninth-degree rational form `J_t(x, y) = x^9 + t * y^9`. -/
def diagPoly9 (t : ℚ) (x y : ℚ) : ℚ :=
  x ^ 9 + t * y ^ 9

/-- Exact ninth-power rescaling identity `J_{t₀ v^9}(x, y) = J_{t₀}(x, v y)`. -/
theorem diagPoly9_rescale_eq (t₀ v x y : ℚ) :
    diagPoly9 (t₀ * v ^ 9) x y = diagPoly9 t₀ x (v * y) := by
  unfold diagPoly9
  ring

/-- **Ninth-Power Rescaling Invariance (Paper §3):**
If `t = t₀ * v ^ 9` with `v ≠ 0`, `J_t : ℚ × ℚ → ℚ` is injective if and only if
`J_{t₀} : ℚ × ℚ → ℚ` is injective. -/
theorem diagPoly9_injective_iff_of_pow9_mul {t t₀ v : ℚ} (ht : t = t₀ * v ^ 9) (hv : v ≠ 0) :
    Function.Injective (fun p : ℚ × ℚ => diagPoly9 t p.1 p.2) ↔
      Function.Injective (fun p : ℚ × ℚ => diagPoly9 t₀ p.1 p.2) := by
  subst ht
  constructor
  · intro hinj p q hpq
    dsimp at hpq
    have h1 : diagPoly9 (t₀ * v ^ 9) p.1 (v⁻¹ * p.2) = diagPoly9 t₀ p.1 p.2 := by
      rw [diagPoly9_rescale_eq, mul_inv_cancel_left₀ hv]
    have h2 : diagPoly9 (t₀ * v ^ 9) q.1 (v⁻¹ * q.2) = diagPoly9 t₀ q.1 q.2 := by
      rw [diagPoly9_rescale_eq, mul_inv_cancel_left₀ hv]
    have heq : (p.1, v⁻¹ * p.2) = (q.1, v⁻¹ * q.2) :=
      @hinj (p.1, v⁻¹ * p.2) (q.1, v⁻¹ * q.2) (by dsimp; rw [h1, h2, hpq])
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
    exact Prod.ext hfst (mul_left_cancel₀ (inv_ne_zero hv) hsnd)
  · intro hinj₀ p q hpq
    dsimp at hpq
    rw [diagPoly9_rescale_eq, diagPoly9_rescale_eq] at hpq
    have heq : (p.1, v * p.2) = (q.1, v * q.2) :=
      @hinj₀ (p.1, v * p.2) (q.1, v * q.2) hpq
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj heq
    exact Prod.ext hfst (mul_left_cancel₀ hv hsnd)

/-- Injectivity of `x ↦ x^9` on `ℚ` (`Odd 9`). -/
theorem rat_pow9_injective : Function.Injective (fun x : ℚ => x ^ 9) := by
  have hodd : Odd 9 := ⟨4, by ring⟩
  exact hodd.strictMono_pow.injective

/-- **Nontrivial Collision Difference Lemma (Paper §3)):**
Any distinct colliding pair `(x, y) ≠ (u, z)` for `diagPoly9 t₀` (`t₀ ≠ 0`) satisfies
`x^9 - u^9 = t₀ * (z^9 - y^9)` with **both** `x^9 - u^9 ≠ 0` and `z^9 - y^9 ≠ 0`. -/
theorem diagPoly9_collision_diffs_ne_zero {t₀ x y u z : ℚ} (ht₀ : t₀ ≠ 0)
    (hne : (x, y) ≠ (u, z)) (hcoll : diagPoly9 t₀ x y = diagPoly9 t₀ u z) :
    x ^ 9 - u ^ 9 = t₀ * (z ^ 9 - y ^ 9) ∧ x ^ 9 - u ^ 9 ≠ 0 ∧ z ^ 9 - y ^ 9 ≠ 0 := by
  have hrel : x ^ 9 - u ^ 9 = t₀ * (z ^ 9 - y ^ 9) := by
    unfold diagPoly9 at hcoll
    linear_combination hcoll
  have hzy_ne : z ^ 9 - y ^ 9 ≠ 0 := by
    intro hzy0
    have hxu0 : x ^ 9 - u ^ 9 = 0 := by rw [hrel, hzy0, mul_zero]
    have hxu : x = u := rat_pow9_injective (sub_eq_zero.mp hxu0)
    have hyz : y = z := rat_pow9_injective (sub_eq_zero.mp hzy0).symm
    exact hne (Prod.ext hxu hyz)
  have hxu_ne : x ^ 9 - u ^ 9 ≠ 0 := by
    rw [hrel]
    exact mul_ne_zero ht₀ hzy_ne
  exact ⟨hrel, hxu_ne, hzy_ne⟩

/-! ### Section 1B: Clearing Denominators, Primitive Twist-Free Tuple, & Collective Primitivity -/

/-- Clears denominators of any nonzero rational pair `(x, u) ≠ (0, 0)` into a coprime integer
pair `(A, B')` (`Nat.gcd A.natAbs B'.natAbs = 1`) with `x = lam * A`, `u = lam * B'`, `lam ≠ 0`. -/
theorem clear_denominators_rat_pair {x u : ℚ} (hxu : x ≠ 0 ∨ u ≠ 0) :
    ∃ (A B' : ℤ) (lam : ℚ),
      lam ≠ 0 ∧
      Nat.gcd A.natAbs B'.natAbs = 1 ∧
      x = lam * (A : ℚ) ∧
      u = lam * (B' : ℚ) := by
  let X₀ : ℤ := x.num * (u.den : ℤ)
  let U₀ : ℤ := u.num * (x.den : ℤ)
  let L : ℕ := x.den * u.den
  have hxden : 0 < x.den := x.pos
  have huden : 0 < u.den := u.pos
  have hL_pos : 0 < L := Nat.mul_pos hxden huden
  have hL_ne : (L : ℚ) ≠ 0 := by exact_mod_cast hL_pos.ne'
  have hx_eq : x = (X₀ : ℚ) / (L : ℚ) := by
    dsimp [X₀, L]
    push_cast
    rw [mul_div_mul_right (x.num : ℚ) (x.den : ℚ) (by exact_mod_cast huden.ne'), Rat.num_div_den]
  have hu_eq : u = (U₀ : ℚ) / (L : ℚ) := by
    dsimp [U₀, L]
    push_cast
    rw [mul_comm (x.den : ℚ) (u.den : ℚ),
      mul_div_mul_right (u.num : ℚ) (u.den : ℚ) (by exact_mod_cast hxden.ne'), Rat.num_div_den]
  have hXU_ne : X₀ ≠ 0 ∨ U₀ ≠ 0 := by
    rcases hxu with hx0 | hu0
    · left; intro h0; apply hx0; rw [hx_eq, h0]; simp
    · right; intro h0; apply hu0; rw [hu_eq, h0]; simp
  let g : ℕ := Nat.gcd X₀.natAbs U₀.natAbs
  have hg_pos : 0 < g := by
    rcases hXU_ne with h0 | h0
    · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h0)
    · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h0)
  have hgX : (g : ℤ) ∣ X₀ :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans Int.natAbs_dvd_self
  have hgU : (g : ℤ) ∣ U₀ :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)).trans Int.natAbs_dvd_self
  obtain ⟨A, hA⟩ := hgX
  obtain ⟨B', hB'⟩ := hgU
  have hgcd_AB : Nat.gcd A.natAbs B'.natAbs = 1 := by
    have hXabs : X₀.natAbs = g * A.natAbs := by
      rw [hA, Int.natAbs_mul, Int.natAbs_natCast]
    have hUabs : U₀.natAbs = g * B'.natAbs := by
      rw [hB', Int.natAbs_mul, Int.natAbs_natCast]
    have hg_eq : g * Nat.gcd A.natAbs B'.natAbs = g * 1 := by
      calc
        g * Nat.gcd A.natAbs B'.natAbs = Nat.gcd (g * A.natAbs) (g * B'.natAbs) :=
          (Nat.gcd_mul_left g A.natAbs B'.natAbs).symm
        _ = Nat.gcd X₀.natAbs U₀.natAbs := by rw [← hXabs, ← hUabs]
        _ = g := rfl
        _ = g * 1 := (Nat.mul_one g).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hg_eq
  let lam : ℚ := (g : ℚ) / (L : ℚ)
  have hlam_ne : lam ≠ 0 := div_ne_zero (by exact_mod_cast hg_pos.ne') hL_ne
  refine ⟨A, B', lam, hlam_ne, hgcd_AB, ?_, ?_⟩
  · rw [hx_eq, hA]; dsimp [lam]; push_cast; ring
  · rw [hu_eq, hB']; dsimp [lam]; push_cast; ring

/-- Primitive twist-free 4-tuple `(b * A^9, -b * B'^9, -a * C^9, a * D^9)` (Paper §3.1). -/
def twistFreeTuple (A B' C D a : ℤ) (b : ℕ) : Fin 4 → ℤ :=
  ![(b : ℤ) * A ^ 9, -(b : ℤ) * B' ^ 9, -a * C ^ 9, a * D ^ 9]

/-- **Extraction of Primitive Twist-Free Collision Data (Paper §3)–(3)):**
Every nontrivial rational collision `diagPoly9 (t₀ : ℚ) x y = diagPoly9 (t₀ : ℚ) u z` (`0 < t₀`,
`(x, y) ≠ (u, z)`) produces coprime integer pairs `(A, B')`, `(C, D)` representing `[x : u]` and
`[z : y]`, a reduced fraction `a / b = (A^9 - B'^9) / (C^9 - D^9)` (`a ≠ 0`, `0 < b`,
`gcd(|a|, b) = 1`), and `w : ℚ` (`w ≠ 0`) with `(a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9` and
`(b : ℤ) * (A ^ 9 - B' ^ 9) = a * (C ^ 9 - D ^ 9)`. -/
theorem extract_twistFree_collision_data {t₀ : ℕ} (ht₀ : 0 < t₀) {x y u z : ℚ}
    (hne : (x, y) ≠ (u, z)) (hcoll : diagPoly9 (t₀ : ℚ) x y = diagPoly9 (t₀ : ℚ) u z) :
    ∃ (A B' C D a : ℤ) (b : ℕ) (lam₁ lam₂ w : ℚ),
      lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ w ≠ 0 ∧ a ≠ 0 ∧ 0 < b ∧
      Nat.gcd A.natAbs B'.natAbs = 1 ∧
      Nat.gcd C.natAbs D.natAbs = 1 ∧
      Nat.gcd a.natAbs b = 1 ∧
      x = lam₁ * (A : ℚ) ∧ u = lam₁ * (B' : ℚ) ∧
      z = lam₂ * (C : ℚ) ∧ y = lam₂ * (D : ℚ) ∧
      A ^ 9 - B' ^ 9 ≠ 0 ∧ C ^ 9 - D ^ 9 ≠ 0 ∧
      (b : ℤ) * (A ^ 9 - B' ^ 9) = a * (C ^ 9 - D ^ 9) ∧
      (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9 := by
  have ht₀_q : (t₀ : ℚ) ≠ 0 := by exact_mod_cast ht₀.ne'
  obtain ⟨hrel, hxu_ne, hzy_ne⟩ := diagPoly9_collision_diffs_ne_zero ht₀_q hne hcoll
  have hxu_nz : x ≠ 0 ∨ u ≠ 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩; simp at hxu_ne
  have hzy_nz : z ≠ 0 ∨ y ≠ 0 := by
    by_contra hboth; push Not at hboth
    rcases hboth with ⟨rfl, rfl⟩; simp at hzy_ne
  obtain ⟨A, B', lam₁, hlam₁, hgcdAB, hxA, huB⟩ := clear_denominators_rat_pair hxu_nz
  obtain ⟨C, D, lam₂, hlam₂, hgcdCD, hzC, hyD⟩ := clear_denominators_rat_pair hzy_nz
  have hAB_q : (A : ℚ) ^ 9 - (B' : ℚ) ^ 9 ≠ 0 := by
    intro h0
    apply hxu_ne
    rw [hxA, huB]
    calc
      (lam₁ * (A : ℚ)) ^ 9 - (lam₁ * (B' : ℚ)) ^ 9
          = lam₁ ^ 9 * ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hCD_q : (C : ℚ) ^ 9 - (D : ℚ) ^ 9 ≠ 0 := by
    intro h0
    apply hzy_ne
    rw [hzC, hyD]
    calc
      (lam₂ * (C : ℚ)) ^ 9 - (lam₂ * (D : ℚ)) ^ 9
          = lam₂ ^ 9 * ((C : ℚ) ^ 9 - (D : ℚ) ^ 9) := by ring
      _ = 0 := by rw [h0, mul_zero]
  have hAB_z : A ^ 9 - B' ^ 9 ≠ 0 := by
    intro h0; apply hAB_q; exact_mod_cast h0
  have hCD_z : C ^ 9 - D ^ 9 ≠ 0 := by
    intro h0; apply hCD_q; exact_mod_cast h0
  let q : ℚ := ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) / ((C : ℚ) ^ 9 - (D : ℚ) ^ 9)
  have hq_ne : q ≠ 0 := div_ne_zero hAB_q hCD_q
  let a : ℤ := q.num
  let b : ℕ := q.den
  let w : ℚ := lam₂ / lam₁
  have hw_ne : w ≠ 0 := div_ne_zero hlam₂ hlam₁
  have ha_ne : a ≠ 0 := Rat.num_ne_zero.mpr hq_ne
  have hb_pos : 0 < b := q.pos
  have hgcd_ab : Nat.gcd a.natAbs b = 1 := q.reduced
  have hab_eq_q : (a : ℚ) / (b : ℚ) = q := Rat.num_div_den q
  have hcross_q : (b : ℚ) * ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) =
      (a : ℚ) * ((C : ℚ) ^ 9 - (D : ℚ) ^ 9) := by
    have hb_ne_q : (b : ℚ) ≠ 0 := by exact_mod_cast hb_pos.ne'
    have h1 : (a : ℚ) / (b : ℚ) = ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) / ((C : ℚ) ^ 9 - (D : ℚ) ^ 9) :=
      hab_eq_q
    rw [div_eq_div_iff hb_ne_q hCD_q] at h1
    linarith
  have hcross_z : (b : ℤ) * (A ^ 9 - B' ^ 9) = a * (C ^ 9 - D ^ 9) := by
    exact_mod_cast hcross_q
  have htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9 := by
    have hrel' : lam₁ ^ 9 * ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) =
        (t₀ : ℚ) * (lam₂ ^ 9 * ((C : ℚ) ^ 9 - (D : ℚ) ^ 9)) := by
      calc
        lam₁ ^ 9 * ((A : ℚ) ^ 9 - (B' : ℚ) ^ 9) = x ^ 9 - u ^ 9 := by rw [hxA, huB]; ring
        _ = (t₀ : ℚ) * (z ^ 9 - y ^ 9) := hrel
        _ = (t₀ : ℚ) * (lam₂ ^ 9 * ((C : ℚ) ^ 9 - (D : ℚ) ^ 9)) := by rw [hzC, hyD]; ring
    rw [hab_eq_q]
    dsimp [q, w]
    field_simp [hCD_q, hlam₁]
    linarith
  exact ⟨A, B', C, D, a, b, lam₁, lam₂, w, hlam₁, hlam₂, hw_ne, ha_ne, hb_pos,
    hgcdAB, hgcdCD, hgcd_ab, hxA, huB, hzC, hyD, hAB_z, hCD_z, hcross_z, htwist⟩

/-- **Collective Primitivity of `twistFreeTuple` (Paper §3)):**
From `gcd(|A|, |B'|) = 1`, `gcd(|C|, |D|) = 1`, and `gcd(|a|, b) = 1`, the four integer entries
`(b * A^9, -b * B'^9, -a * C^9, a * D^9)` are collectively coprime (`gcd = 1`). -/
theorem twistFreeTuple_natAbs_gcd_eq_one {A B' C D a : ℤ} {b : ℕ}
    (hgcdAB : Nat.gcd A.natAbs B'.natAbs = 1)
    (hgcdCD : Nat.gcd C.natAbs D.natAbs = 1)
    (hgcd_ab : Nat.gcd a.natAbs b = 1) :
    Nat.gcd ((b : ℤ) * A ^ 9).natAbs
      (Nat.gcd (-(b : ℤ) * B' ^ 9).natAbs
        (Nat.gcd (-a * C ^ 9).natAbs (a * D ^ 9).natAbs)) = 1 := by
  set n0 := ((b : ℤ) * A ^ 9).natAbs
  set n1 := (-(b : ℤ) * B' ^ 9).natAbs
  set n2 := (-a * C ^ 9).natAbs
  set n3 := (a * D ^ 9).natAbs
  set g := Nat.gcd n0 (Nat.gcd n1 (Nat.gcd n2 n3))
  have hg_d0 : g ∣ n0 := Nat.gcd_dvd_left _ _
  have hg_r1 : g ∣ Nat.gcd n1 (Nat.gcd n2 n3) := Nat.gcd_dvd_right _ _
  have hg_d1 : g ∣ n1 := hg_r1.trans (Nat.gcd_dvd_left _ _)
  have hg_r2 : g ∣ Nat.gcd n2 n3 := hg_r1.trans (Nat.gcd_dvd_right _ _)
  have hg_d2 : g ∣ n2 := hg_r2.trans (Nat.gcd_dvd_left _ _)
  have hg_d3 : g ∣ n3 := hg_r2.trans (Nat.gcd_dvd_right _ _)
  by_contra hne1
  have hg_ne0 : g ≠ 0 := by
    intro hg0
    have h0 : n0 = 0 := zero_dvd_iff.mp (hg0 ▸ hg_d0)
    have h1 : n1 = 0 := zero_dvd_iff.mp (hg0 ▸ hg_d1)
    have h2 : n2 = 0 := zero_dvd_iff.mp (hg0 ▸ hg_d2)
    have h3 : n3 = 0 := zero_dvd_iff.mp (hg0 ▸ hg_d3)
    by_cases hb0 : b = 0
    · subst hb0
      simp only [Nat.gcd_zero_right] at hgcd_ab
      have ha_nz : a ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
      have hC0 : C = 0 := by
        have : -a * C ^ 9 = 0 := Int.natAbs_eq_zero.mp h2
        rcases mul_eq_zero.mp this with ha0 | hC9
        · exact absurd (neg_eq_zero.mp ha0) ha_nz
        · exact (pow_eq_zero_iff (by norm_num : 9 ≠ 0)).mp hC9
      have hD0 : D = 0 := by
        have : a * D ^ 9 = 0 := Int.natAbs_eq_zero.mp h3
        rcases mul_eq_zero.mp this with ha0 | hD9
        · exact absurd ha0 ha_nz
        · exact (pow_eq_zero_iff (by norm_num : 9 ≠ 0)).mp hD9
      subst hC0 hD0; simp at hgcdCD
    · have hb_z : (b : ℤ) ≠ 0 := by exact_mod_cast hb0
      have hA0 : A = 0 := by
        have : (b : ℤ) * A ^ 9 = 0 := Int.natAbs_eq_zero.mp h0
        rcases mul_eq_zero.mp this with hb_abs | hA9
        · exact absurd hb_abs hb_z
        · exact (pow_eq_zero_iff (by norm_num : 9 ≠ 0)).mp hA9
      have hB0 : B' = 0 := by
        have : -(b : ℤ) * B' ^ 9 = 0 := Int.natAbs_eq_zero.mp h1
        rcases mul_eq_zero.mp this with hb_abs | hB9
        · exact absurd (neg_eq_zero.mp hb_abs) hb_z
        · exact (pow_eq_zero_iff (by norm_num : 9 ≠ 0)).mp hB9
      subst hA0 hB0; simp at hgcdAB
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
  have hd0 : p ∣ b * A.natAbs ^ 9 := by
    have h := hpg.trans hg_d0
    dsimp [n0] at h
    rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
  have hd1 : p ∣ b * B'.natAbs ^ 9 := by
    have h := hpg.trans hg_d1
    dsimp [n1] at h
    rwa [neg_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
  have hd2 : p ∣ a.natAbs * C.natAbs ^ 9 := by
    have h := hpg.trans hg_d2
    dsimp [n2] at h
    rwa [neg_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h
  have hd3 : p ∣ a.natAbs * D.natAbs ^ 9 := by
    have h := hpg.trans hg_d3
    dsimp [n3] at h
    rwa [Int.natAbs_mul, Int.natAbs_pow] at h
  by_cases hpb : p ∣ b
  · have hpa_not : ¬ (p ∣ a.natAbs) := by
      intro hpa
      have h1 : p ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd hpa hpb
      rw [hgcd_ab] at h1
      exact hp.not_dvd_one h1
    have hpC : p ∣ C.natAbs :=
      hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd2).resolve_left hpa_not)
    have hpD : p ∣ D.natAbs :=
      hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd3).resolve_left hpa_not)
    have hCD : p ∣ Nat.gcd C.natAbs D.natAbs := Nat.dvd_gcd hpC hpD
    rw [hgcdCD] at hCD
    exact hp.not_dvd_one hCD
  · have hpA : p ∣ A.natAbs :=
      hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd0).resolve_left hpb)
    have hpB : p ∣ B'.natAbs :=
      hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd1).resolve_left hpb)
    have hAB : p ∣ Nat.gcd A.natAbs B'.natAbs := Nat.dvd_gcd hpA hpB
    rw [hgcdAB] at hAB
    exact hp.not_dvd_one hAB

/-- `Finset.univ.gcd` form of collective primitivity for `twistFreeTuple`. -/
theorem twistFreeTuple_finset_gcd_eq_one {A B' C D a : ℤ} {b : ℕ}
    (hgcdAB : Nat.gcd A.natAbs B'.natAbs = 1)
    (hgcdCD : Nat.gcd C.natAbs D.natAbs = 1)
    (hgcd_ab : Nat.gcd a.natAbs b = 1) :
    Finset.univ.gcd (twistFreeTuple A B' C D a b) = 1 := by
  have hnat := twistFreeTuple_natAbs_gcd_eq_one hgcdAB hgcdCD hgcd_ab
  set z := twistFreeTuple A B' C D a b
  set g : ℤ := Finset.univ.gcd z
  have hg_nonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
  have hd0 : g.natAbs ∣ (z 0).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 0))
  have hd1 : g.natAbs ∣ (z 1).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 1))
  have hd2 : g.natAbs ∣ (z 2).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 2))
  have hd3 : g.natAbs ∣ (z 3).natAbs :=
    Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 3))
  have hd_all : g.natAbs ∣
      Nat.gcd ((b : ℤ) * A ^ 9).natAbs
        (Nat.gcd (-(b : ℤ) * B' ^ 9).natAbs
          (Nat.gcd (-a * C ^ 9).natAbs (a * D ^ 9).natAbs)) :=
    Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 (Nat.dvd_gcd hd2 hd3))
  rw [hnat] at hd_all
  have hg1 : g.natAbs = 1 := Nat.eq_one_of_dvd_one hd_all
  omega

/-! ### Section 1C: Ninth-Power-Free Radical Decomposition & Radical Inequalities (Paper §3) -/

/-- Squarefree integer radical `∏_{p ∣ |z|} p` of `z : ℤ`. -/
def intRad (z : ℤ) : ℕ :=
  z.natAbs.primeFactors.prod id

/-- Prime-factor component `U = ∏_{p ∣ |a|b, p ∣ t₀} p` of `intRad (a * b)` dividing `t₀`. -/
def radSplitU (t₀ : ℕ) (a : ℤ) (b : ℕ) : ℕ :=
  ((a.natAbs * b).primeFactors.filter (· ∣ t₀)).prod id

/-- Prime-factor component `V = ∏_{p ∣ |a|b, p ∤ t₀} p` of `intRad (a * b)` outside `t₀`. -/
def radSplitV (t₀ : ℕ) (a : ℤ) (b : ℕ) : ℕ :=
  ((a.natAbs * b).primeFactors.filter (fun p => ¬ p ∣ t₀)).prod id

private theorem prod_primes_factorization_apply {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p) (q : ℕ) :
    (S.prod id).factorization q = if q ∈ S then 1 else 0 := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p s hp_not_mem ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_cons_self p s)
    have hs : ∀ r ∈ s, Nat.Prime r := fun r hr => hS r (Finset.mem_cons_of_mem hr)
    have hs_prod_ne : s.prod id ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r hr => (hs r hr).ne_zero
    rw [Finset.prod_cons, id_eq, Nat.factorization_mul hp.ne_zero hs_prod_ne,
      Finsupp.add_apply, ih hs, Nat.Prime.factorization hp]
    by_cases hqp : q = p
    · subst hqp
      simp [hp_not_mem]
    · simp [hqp]

/-- **Ninth-Power Twist Radical Decomposition (Paper §3):**
Whenever `(a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9` with `0 < t₀`, `0 < b`, `gcd(|a|, b) = 1`, and
`w ≠ 0`, setting `U = radSplitU t₀ a b` and `V = radSplitV t₀ a b` yields:
`intRad (a * b) = U * V`, `1 ≤ U ≤ t₀`, `1 ≤ V`, and `U * V ^ 9 ≤ |a| * b`. -/
theorem twist_radical_uv_decomposition {t₀ : ℕ} (ht₀ : 0 < t₀) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hgcd : Nat.gcd a.natAbs b = 1) {w : ℚ} (hw : w ≠ 0)
    (htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9) :
    intRad (a * (b : ℤ)) = radSplitU t₀ a b * radSplitV t₀ a b ∧
    1 ≤ radSplitU t₀ a b ∧
    radSplitU t₀ a b ≤ t₀ ∧
    1 ≤ radSplitV t₀ a b ∧
    radSplitU t₀ a b * (radSplitV t₀ a b) ^ 9 ≤ a.natAbs * b := by
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at htwist
    simp only [Int.cast_zero, zero_div] at htwist
    exact mul_ne_zero (by exact_mod_cast ht₀.ne') (pow_ne_zero 9 hw) htwist.symm
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha_ne
  set M : ℕ := a.natAbs * b
  have hM_pos : 0 < M := Nat.mul_pos ha_pos hb
  have hintRad_eq : intRad (a * (b : ℤ)) = M.primeFactors.prod id := by
    unfold intRad
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  set P₁ : Finset ℕ := M.primeFactors.filter (· ∣ t₀)
  set P₂ : Finset ℕ := M.primeFactors.filter (fun p => ¬ p ∣ t₀)
  have hUV_prod : M.primeFactors.prod id = radSplitU t₀ a b * radSplitV t₀ a b := by
    unfold radSplitU radSplitV
    exact (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· ∣ t₀) id).symm
  have hP₁_prime : ∀ p ∈ P₁, Nat.Prime p := fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hP₂_prime : ∀ p ∈ P₂, Nat.Prime p := fun p hp =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1).1
  have hU_pos : 0 < radSplitU t₀ a b :=
    Finset.prod_pos fun p hp => (hP₁_prime p hp).pos
  have hV_pos : 0 < radSplitV t₀ a b :=
    Finset.prod_pos fun p hp => (hP₂_prime p hp).pos
  have hU_le_t0 : radSplitU t₀ a b ≤ t₀ := by
    have hsub : P₁ ⊆ t₀.primeFactors := by
      intro p hp
      obtain ⟨hpM, hpt⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hpM).1, hpt, ht₀.ne'⟩
    have hdvd1 : P₁.prod id ∣ t₀.primeFactors.prod id := Finset.prod_dvd_prod_of_subset P₁ _ id hsub
    have hdvd2 : t₀.primeFactors.prod id ∣ t₀ := Nat.prod_primeFactors_dvd t₀
    exact Nat.le_of_dvd ht₀ (hdvd1.trans hdvd2)
  let wn : ℤ := w.num
  let wd : ℕ := w.den
  have hw_num_ne : wn ≠ 0 := Rat.num_ne_zero.mpr hw
  have hw_den_pos : 0 < wd := w.pos
  have hw_eq : w = (wn : ℚ) / (wd : ℚ) := (Rat.num_div_den w).symm
  have hnat_eq : a.natAbs * wd ^ 9 = b * t₀ * wn.natAbs ^ 9 := by
    have hb_q : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hwden_q : (wd : ℚ) ^ 9 ≠ 0 := pow_ne_zero 9 (by exact_mod_cast hw_den_pos.ne')
    have hq : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * ((wn : ℚ) ^ 9 / (wd : ℚ) ^ 9) := by
      rw [htwist, hw_eq, div_pow]
    rw [mul_div_assoc', div_eq_div_iff hb_q hwden_q] at hq
    have hz : a * (wd : ℤ) ^ 9 = (b : ℤ) * (t₀ : ℤ) * wn ^ 9 := by
      exact_mod_cast (show (a : ℚ) * (wd : ℚ) ^ 9 = (b : ℚ) * (t₀ : ℚ) * (wn : ℚ) ^ 9 by
        linarith)
    have habs := congrArg Int.natAbs hz
    simpa only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, mul_assoc] using habs
  have hUV9_dvd : radSplitU t₀ a b * (radSplitV t₀ a b) ^ 9 ∣ M := by
    have hUV9_ne : radSplitU t₀ a b * (radSplitV t₀ a b) ^ 9 ≠ 0 := by positivity
    rw [← Nat.factorization_le_iff_dvd hUV9_ne hM_pos.ne']
    intro q
    rw [Nat.factorization_mul hU_pos.ne' (pow_ne_zero 9 hV_pos.ne'),
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    change (P₁.prod id).factorization q + 9 * (P₂.prod id).factorization q ≤ M.factorization q
    rw [prod_primes_factorization_apply hP₁_prime q, prod_primes_factorization_apply hP₂_prime q]
    by_cases hq1 : q ∈ P₁
    · have hq2 : q ∉ P₂ := fun h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp hq1).2
      simp only [hq1, hq2, ↓reduceIte, mul_zero, add_zero]
      have hqM : q ∈ M.primeFactors := (Finset.mem_filter.mp hq1).1
      exact (Nat.mem_primeFactors.mp hqM |> fun ⟨hq_p, hq_dvd, _⟩ =>
        hq_p.dvd_iff_one_le_factorization hM_pos.ne' |>.mp hq_dvd)
    · by_cases hq2 : q ∈ P₂
      · simp only [hq1, hq2, ↓reduceIte, mul_one, zero_add]
        obtain ⟨hqM, hqt_not⟩ := Finset.mem_filter.mp hq2
        obtain ⟨hq_prime, hq_dvd_M, _⟩ := Nat.mem_primeFactors.mp hqM
        have hqt_fac : t₀.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqt_not
        have hfac_eq := congrArg (fun n : ℕ => n.factorization q) hnat_eq
        rw [Nat.factorization_mul ha_pos.ne' (pow_ne_zero 9 hw_den_pos.ne'),
          Nat.factorization_mul (Nat.mul_pos hb ht₀).ne'
            (pow_ne_zero 9 (Int.natAbs_pos.mpr hw_num_ne).ne'),
          Nat.factorization_mul hb.ne' ht₀.ne',
          Nat.factorization_pow, Nat.factorization_pow] at hfac_eq
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hqt_fac, add_zero] at hfac_eq
        have hM_fac : M.factorization q = a.natAbs.factorization q + b.factorization q := by
          dsimp [M]
          rw [Nat.factorization_mul ha_pos.ne' hb.ne', Finsupp.add_apply]
        rcases hq_prime.dvd_mul.mp hq_dvd_M with hqa | hqb
        · have hqb_not : ¬ (q ∣ b) := fun hqb' =>
            hq_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hqa hqb')
          have hbf0 : b.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqb_not
          have haf_pos : 1 ≤ a.natAbs.factorization q :=
            (hq_prime.dvd_iff_one_le_factorization ha_pos.ne').mp hqa
          omega
        · have hqa_not : ¬ (q ∣ a.natAbs) := fun hqa' =>
            hq_prime.not_dvd_one (hgcd ▸ Nat.dvd_gcd hqa' hqb)
          have haf0 : a.natAbs.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hqa_not
          have hbf_pos : 1 ≤ b.factorization q :=
            (hq_prime.dvd_iff_one_le_factorization hb.ne').mp hqb
          omega
      · simp [hq1, hq2]
  exact ⟨hintRad_eq.trans hUV_prod, hU_pos, hU_le_t0, hV_pos, Nat.le_of_dvd hM_pos hUV9_dvd⟩

/-- **Ninth-Power-Free Radical Inequality in `ℕ` (`rad(|ab|)^9 ≤ t₀^8 * |ab|`):** -/
theorem intRad_pow9_le_t0_pow8_mul_nat {t₀ : ℕ} (ht₀ : 0 < t₀) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hgcd : Nat.gcd a.natAbs b = 1) {w : ℚ} (hw : w ≠ 0)
    (htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9) :
    (intRad (a * (b : ℤ))) ^ 9 ≤ t₀ ^ 8 * (a.natAbs * b) := by
  obtain ⟨hrad, _, hU_le, _, hUV9⟩ := twist_radical_uv_decomposition ht₀ hb hgcd hw htwist
  set U := radSplitU t₀ a b
  set V := radSplitV t₀ a b
  calc
    (intRad (a * (b : ℤ))) ^ 9 = (U * V) ^ 9 := by rw [hrad]
    _ = U ^ 8 * (U * V ^ 9) := by ring
    _ ≤ t₀ ^ 8 * (a.natAbs * b) := Nat.mul_le_mul (Nat.pow_le_pow_left hU_le 8) hUV9

/-- **Ninth-Power-Free Radical Inequality over `ℝ` (`(intRad(ab))^9 ≤ t₀^8 * (|a| * b)`):** -/
theorem intRad_pow9_le_t0_pow8_mul_real {t₀ : ℕ} (ht₀ : 0 < t₀) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hgcd : Nat.gcd a.natAbs b = 1) {w : ℚ} (hw : w ≠ 0)
    (htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9) :
    (intRad (a * (b : ℤ)) : ℝ) ^ (9 : ℕ) ≤ (t₀ : ℝ) ^ (8 : ℕ) * (|(a : ℝ)| * (b : ℝ)) := by
  have hnat := intRad_pow9_le_t0_pow8_mul_nat ht₀ hb hgcd hw htwist
  have hreal : ((intRad (a * (b : ℤ)) ^ 9 : ℕ) : ℝ) ≤ ((t₀ ^ 8 * (a.natAbs * b) : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have habs : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  simpa only [Nat.cast_pow, Nat.cast_mul, habs] using hreal

/-- **Logarithmic Slack-`ε` Radical Inequality (`0 ≤ ε ≤ 7/2`):**
`(1 + ε) * log rad(|ab|) - (1/2) * log(|a| * b) ≤ (1/2 + ε) * log t₀`. -/
theorem log_intRad_slack_le_log_t0 {t₀ : ℕ} (ht₀ : 0 < t₀) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hgcd : Nat.gcd a.natAbs b = 1) {w : ℚ} (hw : w ≠ 0)
    (htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9)
    {ε : ℝ} (hε_lo : 0 ≤ ε) (hε_hi : ε ≤ 7 / 2) :
    (1 + ε) * Real.log (intRad (a * (b : ℤ)) : ℝ) -
        (1 / 2 : ℝ) * Real.log (|(a : ℝ)| * (b : ℝ)) ≤
      (1 / 2 + ε) * Real.log (t₀ : ℝ) := by
  obtain ⟨hrad, hU1, hUt0, hV1, hUV9⟩ := twist_radical_uv_decomposition ht₀ hb hgcd hw htwist
  set U := radSplitU t₀ a b
  set V := radSplitV t₀ a b
  have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU1
  have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast hV1
  have hlog_rad : Real.log (intRad (a * (b : ℤ)) : ℝ) = Real.log (U : ℝ) + Real.log (V : ℝ) := by
    rw [hrad, Nat.cast_mul, Real.log_mul hU_pos.ne' hV_pos.ne']
  have habs_eq : (a.natAbs * b : ℝ) = |(a : ℝ)| * (b : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hUV9_pos : (0 : ℝ) < ((U * V ^ 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_pos hU1 (pow_pos hV1 9))
  have hlog_ab : Real.log (U : ℝ) + 9 * Real.log (V : ℝ) ≤ Real.log (|(a : ℝ)| * (b : ℝ)) := by
    have hle := Real.log_le_log hUV9_pos (by
      rw [← habs_eq]; exact_mod_cast hUV9 : ((U * V ^ 9 : ℕ) : ℝ) ≤ |(a : ℝ)| * (b : ℝ))
    rw [Nat.cast_mul, Nat.cast_pow, Real.log_mul hU_pos.ne' (pow_ne_zero 9 hV_pos.ne'),
      Real.log_pow] at hle
    simpa using hle
  have hlog_U : Real.log (U : ℝ) ≤ Real.log (t₀ : ℝ) :=
    Real.log_le_log hU_pos (by exact_mod_cast hUt0)
  have hlog_V_nonneg : 0 ≤ Real.log (V : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hV1)
  rw [hlog_rad]
  nlinarith

/-- **Multiplicative Slack-`ε` Radical Inequality (`rad(|ab|)^{1+ε} * |ab|^{-1/2} ≤ t₀^{1/2+ε}`
for all `0 ≤ ε ≤ 7/2`):** -/
theorem intRad_rpow_mul_inv_sqrt_le_t0_rpow {t₀ : ℕ} (ht₀ : 0 < t₀) {a : ℤ} {b : ℕ}
    (hb : 0 < b) (hgcd : Nat.gcd a.natAbs b = 1) {w : ℚ} (hw : w ≠ 0)
    (htwist : (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9)
    {ε : ℝ} (hε_lo : 0 ≤ ε) (hε_hi : ε ≤ 7 / 2) :
    (intRad (a * (b : ℤ)) : ℝ) ^ (1 + ε) * (|(a : ℝ)| * (b : ℝ)) ^ (-(1 / 2 : ℝ)) ≤
      (t₀ : ℝ) ^ (1 / 2 + ε) := by
  have ha_ne : a ≠ 0 := by
    intro ha0
    rw [ha0] at htwist
    simp only [Int.cast_zero, zero_div] at htwist
    exact mul_ne_zero (by exact_mod_cast ht₀.ne') (pow_ne_zero 9 hw) htwist.symm
  have hlog := log_intRad_slack_le_log_t0 ht₀ hb hgcd hw htwist hε_lo hε_hi
  obtain ⟨hrad, hU1, _, hV1, _⟩ := twist_radical_uv_decomposition ht₀ hb hgcd hw htwist
  have hrad_pos : (0 : ℝ) < (intRad (a * (b : ℤ)) : ℝ) := by
    rw [hrad]; exact_mod_cast Nat.mul_pos hU1 hV1
  have hab_pos : (0 : ℝ) < |(a : ℝ)| * (b : ℝ) :=
    mul_pos (abs_pos.mpr (by exact_mod_cast ha_ne)) (by exact_mod_cast hb)
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀
  rw [Real.rpow_def_of_pos hrad_pos, Real.rpow_def_of_pos hab_pos, Real.rpow_def_of_pos ht0_pos,
    ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by linarith)

/-! ### Section 1D: Direct Weld to `SharpHigherAbcProp` (`n = 3` and `n = 2`, `ε = 1/8`, `F = E = ℚ`) -/

theorem finrank_rat_rat : Module.finrank ℚ ℚ = 1 :=
  Module.finrank_self ℚ

theorem normalizedLogDiscriminant_rat : normalizedLogDiscriminant ℚ = 0 := by
  unfold normalizedLogDiscriminant
  rw [NumberField.discr_rat]
  simp

theorem cost_rat (u : ℝ) : cost u ℚ = 1 := by
  unfold cost
  rw [finrank_rat_rat, normalizedLogDiscriminant_rat]
  simp

private theorem algebra_ringOfIntegers_rat_eq_id (inst : Algebra (𝓞 ℚ) (𝓞 ℚ)) :
    inst = Algebra.id (𝓞 ℚ) := by
  refine Algebra.algebra_ext inst (Algebra.id (𝓞 ℚ)) fun x => ?_
  have hx : x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) := by
    simpa using (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm
  rw [hx, map_intCast]
  rfl

private theorem ramificationIdx_self_heightOne {R : Type*} [CommRing R] [IsDedekindDomain R]
    (w : HeightOneSpectrum R) : w.asIdeal.ramificationIdx R = 1 := by
  have : w.asIdeal.IsPrime := w.isPrime
  exact Ideal.ramificationIdx_eq_one w.asIdeal R

theorem ramificationIdx_rat_self {inst : Algebra (𝓞 ℚ) (𝓞 ℚ)}
    (w : HeightOneSpectrum (𝓞 ℚ)) :
    @Ideal.ramificationIdx (𝓞 ℚ) _ w.asIdeal (𝓞 ℚ) _ inst = 1 := by
  rw [algebra_ringOfIntegers_rat_eq_id inst]
  exact ramificationIdx_self_heightOne w

theorem charge_rat_rat : charge ℚ ℚ = 0 := by
  unfold charge
  rw [finsum_eq_zero_of_forall_eq_zero, zero_div]
  intro w
  rw [ramificationIdx_rat_self w]
  simp

theorem finrank_ratioField_rat_le_one {ι : Type} (a : ι → ℚ) :
    Module.finrank ℚ (ratioField ℚ a) ≤ 1 := by
  calc
    Module.finrank ℚ (ratioField ℚ a)
        = Module.finrank ℚ (ratioField ℚ a).toSubalgebra.toSubmodule := rfl
    _ ≤ Module.finrank ℚ ℚ := Submodule.finrank_le _
    _ = 1 := Module.finrank_self ℚ

theorem tupleHeight_intCast_of_gcd_eq_one {ι : Type} [Fintype ι] [Nonempty ι]
    (z : ι → ℤ) (hgcd : Finset.univ.gcd z = 1) :
    tupleHeight (fun i => (z i : ℚ)) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) := by
  unfold tupleHeight
  have hlog : Height.logHeight (Int.cast ∘ z : ι → ℚ) = Real.log ((⨆ i, |z i| : ℤ) : ℝ) :=
    Rat.logHeight_eq_max_abs_of_gcd_eq_one hgcd
  rw [show (fun i => (z i : ℚ)) = (Int.cast ∘ z) from rfl, hlog, finrank_rat_rat, Nat.cast_one,
    div_one]

private def intIdealOf (I : Ideal (𝓞 ℚ)) : Ideal ℤ :=
  Ideal.map Rat.ringOfIntegersEquiv I

private theorem mem_intIdealOf_iff (I : Ideal (𝓞 ℚ)) (z : ℤ) :
    z ∈ intIdealOf I ↔ (z : 𝓞 ℚ) ∈ I := by
  unfold intIdealOf
  rw [Ideal.mem_map_iff_of_surjective Rat.ringOfIntegersEquiv Rat.ringOfIntegersEquiv.surjective]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) = x := by
      simpa using Rat.ringOfIntegersEquiv.symm_apply_apply x
    rwa [hx']
  · exact fun hz => ⟨(z : 𝓞 ℚ), hz, map_intCast Rat.ringOfIntegersEquiv z⟩

private theorem absNorm_intIdealOf_eq (I : Ideal (𝓞 ℚ)) :
    Ideal.absNorm (intIdealOf I) = Ideal.absNorm I := by
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  let f : 𝓞 ℚ ≃ₗ[ℤ] ℤ := Rat.ringOfIntegersEquiv.toAddEquiv.toIntLinearEquiv
  have hmap : Submodule.map f.toLinearMap (I.restrictScalars ℤ) = intIdealOf I := by
    ext z
    simp only [Submodule.mem_map, Submodule.restrictScalars_mem, mem_intIdealOf_iff]
    constructor
    · rintro ⟨x, hx, hfx⟩
      have hfx' : Rat.ringOfIntegersEquiv x = z := hfx
      rw [← hfx']
      have : ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) = x := by
        simpa using Rat.ringOfIntegersEquiv.symm_apply_apply x
      rwa [this]
    · exact fun hz => ⟨(z : 𝓞 ℚ), hz, map_intCast Rat.ringOfIntegersEquiv z⟩
  let e1 : (𝓞 ℚ ⧸ I) ≃ₗ[ℤ] (𝓞 ℚ ⧸ I.restrictScalars ℤ) :=
    Submodule.Quotient.restrictScalarsEquiv ℤ I
  let e2 : (𝓞 ℚ ⧸ I.restrictScalars ℤ) ≃ₗ[ℤ] (ℤ ⧸ intIdealOf I) :=
    Submodule.Quotient.equiv (I.restrictScalars ℤ) (intIdealOf I) f hmap
  exact (Nat.card_congr (e1.trans e2).toEquiv).symm

theorem prime_absNorm_heightOne_rat (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.Prime (Ideal.absNorm v.asIdeal) := by
  rw [← absNorm_intIdealOf_eq v.asIdeal, Int.prime_absNorm]
  have : (intIdealOf v.asIdeal).IsPrime :=
    Ideal.map_isPrime_of_equiv Rat.ringOfIntegersEquiv
  have hne : intIdealOf v.asIdeal ≠ ⊥ := by
    intro hbot
    apply v.ne_bot
    ext x
    simp only [Submodule.mem_bot]
    constructor
    · intro hx
      have hmem : Rat.ringOfIntegersEquiv x ∈ intIdealOf v.asIdeal :=
        Ideal.mem_map_of_mem _ hx
      rw [hbot, Submodule.mem_bot] at hmem
      exact Rat.ringOfIntegersEquiv.injective (by simpa using hmem)
    · rintro rfl
      exact v.asIdeal.zero_mem
  exact Ideal.prime_of_isPrime hne inferInstance

theorem absNorm_heightOne_rat_injective :
    Function.Injective (fun v : HeightOneSpectrum (𝓞 ℚ) => Ideal.absNorm v.asIdeal) := by
  intro v₁ v₂ heq
  dsimp at heq
  have hspan : intIdealOf v₁.asIdeal = intIdealOf v₂.asIdeal := by
    rw [← Int.ideal_span_absNorm_eq_self (intIdealOf v₁.asIdeal),
        ← Int.ideal_span_absNorm_eq_self (intIdealOf v₂.asIdeal),
        absNorm_intIdealOf_eq, absNorm_intIdealOf_eq, heq]
  ext x
  have hx : x = ((Rat.ringOfIntegersEquiv x : ℤ) : 𝓞 ℚ) := by
    simpa using (Rat.ringOfIntegersEquiv.symm_apply_apply x).symm
  rw [hx, ← mem_intIdealOf_iff, hspan, mem_intIdealOf_iff]

theorem valuation_rat_intCast_eq_one_iff (v : HeightOneSpectrum (𝓞 ℚ)) (z : ℤ) :
    v.valuation ℚ (z : ℚ) = 1 ↔ ¬ ((Ideal.absNorm v.asIdeal : ℤ) ∣ z) := by
  have halg : (z : ℚ) = algebraMap (𝓞 ℚ) ℚ (z : 𝓞 ℚ) := by simp
  rw [halg, v.valuation_eq_one_iff_notMem, ← mem_intIdealOf_iff]
  rw [← Int.ideal_span_absNorm_eq_self (intIdealOf v.asIdeal), absNorm_intIdealOf_eq,
      Ideal.mem_span_singleton]

theorem radical_intCast_support_dvd_prod {ι : Type} (z : ι → ℤ)
    (v : HeightOneSpectrum (𝓞 ℚ))
    (hv : ¬ ∀ i j, v.valuation ℚ (z i : ℚ) = v.valuation ℚ (z j : ℚ)) :
    ∃ i : ι, (Ideal.absNorm v.asIdeal : ℤ) ∣ z i := by
  by_contra hnone
  push Not at hnone
  apply hv
  intro i j
  rw [(valuation_rat_intCast_eq_one_iff v (z i)).mpr (hnone i),
      (valuation_rat_intCast_eq_one_iff v (z j)).mpr (hnone j)]

private theorem radical_le_log_primeFactors_of_support {ι : Type} (a : ι → ℚ) (M : ℕ)
    (hsupp : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (¬ ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j)) →
      Ideal.absNorm v.asIdeal ∈ M.primeFactors) :
    radical a ≤ Real.log ((M.primeFactors.prod id : ℕ) : ℝ) := by
  classical
  unfold radical
  set Pset : Finset ℕ := M.primeFactors
  set pOf : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => Ideal.absNorm v.asIdeal
  set term : HeightOneSpectrum (𝓞 ℚ) → ℝ := fun v =>
    if ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j)
    then 0 else Real.log (pOf v) / Module.finrank ℚ ℚ
  have hfin : (pOf ⁻¹' (Pset : Set ℕ)).Finite :=
    Pset.finite_toSet.preimage absNorm_heightOne_rat_injective.injOn
  let S : Finset (HeightOneSpectrum (𝓞 ℚ)) := hfin.toFinset
  have hsub : Function.support term ⊆ (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    intro v hv
    rw [Function.mem_support] at hv
    have hnot : ¬ ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j) :=
      fun hall => hv (if_pos hall)
    exact Finset.mem_coe.mpr ((Set.Finite.mem_toFinset hfin).mpr (hsupp v hnot))
  rw [finsum_eq_sum_of_support_subset term hsub]
  have hle1 : ∑ v ∈ S, term v ≤ ∑ v ∈ S, Real.log (pOf v : ℝ) := by
    refine Finset.sum_le_sum fun v _ => ?_
    dsimp only [term]
    rw [finrank_rat_rat, Nat.cast_one, div_one]
    split_ifs
    · exact Real.log_nonneg (by exact_mod_cast (prime_absNorm_heightOne_rat v).one_le)
    · exact le_rfl
  have himg : ∑ v ∈ S, Real.log (pOf v : ℝ) = ∑ p ∈ S.image pOf, Real.log (p : ℝ) := by
    rw [Finset.sum_image (fun v₁ _ v₂ _ h => absNorm_heightOne_rat_injective h)]
  have himg_sub : S.image pOf ⊆ Pset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, hv, rfl⟩
    exact (Set.Finite.mem_toFinset hfin).mp hv
  have hle2 : ∑ p ∈ S.image pOf, Real.log (p : ℝ) ≤ ∑ p ∈ Pset, Real.log (p : ℝ) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun p hp _ => ?_
    exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.one_le)
  have hlog_prod : ∑ p ∈ Pset, Real.log (p : ℝ) = Real.log ((Pset.prod id : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero)]
    rfl
  linarith [hle1, himg, hle2, hlog_prod]

private theorem fin4_sup'_univ {α : Type*} [LinearOrder α] (f : Fin 4 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (max (f 2) (f 3))) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0)) ?_
    refine max_le (Finset.le_sup' f (Finset.mem_univ 1)) ?_
    exact max_le (Finset.le_sup' f (Finset.mem_univ 2)) (Finset.le_sup' f (Finset.mem_univ 3))

private theorem fin3_sup'_univ {α : Type*} [LinearOrder α] (f : Fin 3 → α) :
    Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (max (f 1) (f 2)) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    fin_cases i
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  · refine max_le (Finset.le_sup' f (Finset.mem_univ 0)) ?_
    exact max_le (Finset.le_sup' f (Finset.mem_univ 1)) (Finset.le_sup' f (Finset.mem_univ 2))

private theorem rad_mul_le_mul {X Y : ℕ} (hX : 0 < X) (hY : 0 < Y) :
    (X * Y).primeFactors.prod id ≤ (X.primeFactors.prod id) * (Y.primeFactors.prod id) := by
  rw [Nat.primeFactors_mul hX.ne' hY.ne']
  calc
    (X.primeFactors ∪ Y.primeFactors).prod id
        ≤ ((X.primeFactors ∪ Y.primeFactors).prod id) *
            ((X.primeFactors ∩ Y.primeFactors).prod id) :=
          Nat.le_mul_of_pos_right _ (Finset.prod_pos fun p hp =>
            (Nat.mem_primeFactors.mp (Finset.mem_inter.mp hp).1).1.pos)
    _ = (X.primeFactors.prod id) * (Y.primeFactors.prod id) :=
          Finset.prod_union_inter

private theorem max_pow_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    max (x ^ n) (y ^ n) = (max x y) ^ n := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ hx h n)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hy h n)]

/-- **Multiplicative Height Lower Bound (Paper §3)):**
`max (b * R^9) (|a| * S^9) ^ 2 ≥ (|a| * b) * (R * S)^9`, hence in logarithmic form
`(1/2) * log(|a| * b) + (9/2) * log(R * S) ≤ log(max (b * R^9) (|a| * S^9))`. -/
theorem log_twistFree_height_lower_bound {a : ℤ} {b : ℕ} {R S : ℝ}
    (ha : a ≠ 0) (hb : 0 < b) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    (1 / 2 : ℝ) * Real.log (|(a : ℝ)| * (b : ℝ)) + (9 / 2 : ℝ) * Real.log (R * S) ≤
      Real.log (max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9)) := by
  set H : ℝ := max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9)
  have ha_pos : (0 : ℝ) < |(a : ℝ)| := abs_pos.mpr (by exact_mod_cast ha)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hR_pos : 0 < R := by linarith
  have hS_pos : 0 < S := by linarith
  have hH_pos : 0 < H := lt_of_lt_of_le (by positivity) (le_max_left ((b : ℝ) * R ^ 9) _)
  have h1 : (b : ℝ) * R ^ 9 ≤ H := le_max_left _ _
  have h2 : |(a : ℝ)| * S ^ 9 ≤ H := le_max_right _ _
  have hsq : (|(a : ℝ)| * (b : ℝ)) * (R * S) ^ 9 ≤ H ^ 2 := by
    calc
      (|(a : ℝ)| * (b : ℝ)) * (R * S) ^ 9
          = ((b : ℝ) * R ^ 9) * (|(a : ℝ)| * S ^ 9) := by ring
      _ ≤ H * H := mul_le_mul h1 h2 (by positivity) hH_pos.le
      _ = H ^ 2 := by ring
  have hlog := Real.log_le_log (by positivity) hsq
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private def nzAbs (x : ℤ) : ℕ :=
  if x = 0 then 1 else x.natAbs

private theorem nzAbs_pos (x : ℤ) : 0 < nzAbs x := by
  unfold nzAbs
  split_ifs with h
  · exact Nat.one_pos
  · exact Int.natAbs_pos.mpr h

private theorem nzAbs_le_max_left {x y : ℤ} (hgcd : Nat.gcd x.natAbs y.natAbs = 1) :
    nzAbs x ≤ max x.natAbs y.natAbs := by
  unfold nzAbs
  split_ifs with hx0
  · subst hx0
    simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hgcd ⊢
    omega
  · exact le_max_left _ _

private theorem nzAbs_le_max_right {x y : ℤ} (hgcd : Nat.gcd x.natAbs y.natAbs = 1) :
    nzAbs y ≤ max x.natAbs y.natAbs := by
  unfold nzAbs
  split_ifs with hy0
  · subst hy0
    simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcd ⊢
    omega
  · exact le_max_right _ _

private theorem sharpHigherAbc_three_term_zero_sum_eps_one_eighth (habc : SharpHigherAbcProp) :
    ∃ C₂ : ℝ, ∀ u v w : ℤ,
      u ≠ 0 → v ≠ 0 → w ≠ 0 → u + v + w = 0 →
      Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) = 1 →
      Real.log (max |(u : ℝ)| (max |(v : ℝ)| |(w : ℝ)|)) ≤
        (9 / 8 : ℝ) * Real.log (intRad (u * v * w) : ℝ) + C₂ := by
  obtain ⟨P₂, _, _, hP2_eq, hu⟩ := habc 2 le_rfl (1 / 8) (by norm_num) 1 le_rfl
  have hP1 : P₂ = 1 := hP2_eq rfl
  obtain ⟨C₂, hC₂⟩ := hu 1 one_pos
  refine ⟨C₂, ?_⟩
  intro u v w hu0 hv0 hw0 hsum_z hgcd_nat
  let zVec : Fin 3 → ℤ := ![u, v, w]
  let aVec : Fin 3 → ℚ := fun i => (zVec i : ℚ)
  have hgcd : Finset.univ.gcd zVec = 1 := by
    set g : ℤ := Finset.univ.gcd zVec
    have hg_nonneg : 0 ≤ g := Finset.Int.finsetGcd_nonneg
    have hd0 : g.natAbs ∣ u.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 0))
    have hd1 : g.natAbs ∣ v.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 1))
    have hd2 : g.natAbs ∣ w.natAbs :=
      Int.natAbs_dvd_natAbs.mpr (Finset.gcd_dvd (Finset.mem_univ 2))
    have hall : g.natAbs ∣ Nat.gcd u.natAbs (Nat.gcd v.natAbs w.natAbs) :=
      Nat.dvd_gcd hd0 (Nat.dvd_gcd hd1 hd2)
    rw [hgcd_nat] at hall
    have hg1 : g.natAbs = 1 := Nat.eq_one_of_dvd_one hall
    omega
  have hsum_q : ∑ i : Fin 3, aVec i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [aVec, zVec]
    exact_mod_cast hsum_z
  have hnz_q : ∀ i : Fin 3, aVec i ≠ 0 := by
    intro i; fin_cases i <;> simp [aVec, zVec, hu0, hv0, hw0]
  have haeval : MvPolynomial.aeval (aVec ∘ Fin.castSucc) P₂ ≠ 0 := by
    rw [hP1, map_one]; exact one_ne_zero
  have hmain := hC₂ ℚ ℚ aVec hsum_q hnz_q haeval (finrank_ratioField_rat_le_one aVec)
  rw [charge_rat_rat, add_zero, cost_rat, mul_one] at hmain
  have hht : tupleHeight aVec = Real.log (max |(u : ℝ)| (max |(v : ℝ)| |(w : ℝ)|)) := by
    rw [tupleHeight_intCast_of_gcd_eq_one zVec hgcd, ← Finset.sup'_univ_eq_ciSup, fin3_sup'_univ]
    dsimp [zVec]
    push_cast
    rfl
  have hrad : radical aVec ≤ Real.log (intRad (u * v * w) : ℝ) := by
    unfold intRad
    refine radical_le_log_primeFactors_of_support aVec (u * v * w).natAbs fun val hv => ?_
    obtain ⟨i, hi⟩ := radical_intCast_support_dvd_prod zVec val hv
    set p := Ideal.absNorm val.asIdeal
    have hp : Nat.Prime p := prime_absNorm_heightOne_rat val
    have huvw_ne : (u * v * w).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (mul_ne_zero (mul_ne_zero hu0 hv0) hw0)
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, huvw_ne⟩
    have hdvd_uvw : (p : ℤ) ∣ u * v * w := by
      fin_cases i
      · exact hi.trans ((dvd_mul_right u v).trans (dvd_mul_right (u * v) w))
      · exact hi.trans ((dvd_mul_left v u).trans (dvd_mul_right (u * v) w))
      · exact hi.trans (dvd_mul_left w (u * v))
    exact Int.ofNat_dvd.mp (hdvd_uvw.trans Int.dvd_natAbs_self)
  have hrad_mul := mul_le_mul_of_nonneg_left hrad (by norm_num : (0 : ℝ) ≤ 1 + 1 / 8)
  linarith

/-- **Part 1 Main Theorem (`Twist-Free SharpHigherAbcProp Off-Locus Height Bound`, Paper §3.1):**
Assuming `OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp` (used at `n = 3, ε = 1/8` when
`A * B' * C * D ≠ 0` and at `n = 2, P = 1, ε = 1/8` when `A * B' * C * D = 0`, both over
`F = E = ℚ`), there exist a **single** fixed nonzero homogeneous polynomial
`P : MvPolynomial (Fin 3) ℚ` and constants `C₀ > 0`, `C₁ > 0` (**all independent of `t₀`**) such
that for every positive `t₀ : ℕ` and every primitive twist-free collision tuple
`(b * A^9, -b * B'^9, -a * C^9, a * D^9)` with `(a : ℚ) / b = t₀ * w^9`:
- whenever `A * B' * C * D = 0` (no polynomial avoidance needed!) **or**
  `MvPolynomial.aeval ![b * A^9, -b * B'^9, -a * C^9] P ≠ 0`,
we have **both**:
1. `(max |A| |B'| * max |C| |D| : ℝ) ^ (9 / 4 : ℝ) ≤ C₀ * (t₀ : ℝ) ^ (5 / 8 : ℝ)`, and
2. `max |A| |B'| * max |C| |D| ≤ C₁ * (t₀ : ℝ) ^ (5 / 18 : ℝ)`. -/
theorem sharpHigherAbc_twistFree_offLocus_bound (habc : SharpHigherAbcProp) :
    ∃ (P : MvPolynomial (Fin 3) ℚ) (C₀ C₁ : ℝ),
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      0 < C₀ ∧
      0 < C₁ ∧
      ∀ (t₀ : ℕ), 0 < t₀ →
      ∀ (A B' C D a : ℤ) (b : ℕ) (w : ℚ),
        a ≠ 0 → 0 < b → w ≠ 0 →
        Nat.gcd A.natAbs B'.natAbs = 1 →
        Nat.gcd C.natAbs D.natAbs = 1 →
        Nat.gcd a.natAbs b = 1 →
        (b : ℤ) * (A ^ 9 - B' ^ 9) = a * (C ^ 9 - D ^ 9) →
        (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9 →
        (A * B' * C * D = 0 ∨
          MvPolynomial.aeval
            ![(b : ℚ) * (A : ℚ) ^ 9, -(b : ℚ) * (B' : ℚ) ^ 9, -(a : ℚ) * (C : ℚ) ^ 9] P ≠ 0) →
        (max |(A : ℝ)| |(B' : ℝ)| * max |(C : ℝ)| |(D : ℝ)|) ^ (9 / 4 : ℝ) ≤
          C₀ * (t₀ : ℝ) ^ (5 / 8 : ℝ) ∧
        max |(A : ℝ)| |(B' : ℝ)| * max |(C : ℝ)| |(D : ℝ)| ≤
          C₁ * (t₀ : ℝ) ^ (5 / 18 : ℝ) := by
  obtain ⟨P, hP_nz, hP_hom, _, hu3⟩ := habc 3 (by norm_num) (1 / 8) (by norm_num) 1 le_rfl
  obtain ⟨C₃, hC₃⟩ := hu3 1 one_pos
  obtain ⟨C₂, hC₂⟩ := sharpHigherAbc_three_term_zero_sum_eps_one_eighth habc
  let C_max : ℝ := max C₃ (max C₂ 0)
  let C₀ : ℝ := Real.exp C_max
  let C₁ : ℝ := C₀ ^ (4 / 9 : ℝ)
  have hC₀_pos : 0 < C₀ := Real.exp_pos C_max
  have hC₁_pos : 0 < C₁ := Real.rpow_pos_of_pos hC₀_pos (4 / 9 : ℝ)
  refine ⟨P, C₀, C₁, hP_nz, hP_hom, hC₀_pos, hC₁_pos, ?_⟩
  intro t₀ ht₀ A B' C D a b w ha hb hw hgcdAB hgcdCD hgcd_ab hcross htwist hoff
  set R_nat : ℕ := max A.natAbs B'.natAbs
  set S_nat : ℕ := max C.natAbs D.natAbs
  have hR_pos_nat : 1 ≤ R_nat := by
    by_contra h0
    have hA0 : A.natAbs = 0 := by omega
    have hB0 : B'.natAbs = 0 := by omega
    rw [hA0, hB0] at hgcdAB; simp at hgcdAB
  have hS_pos_nat : 1 ≤ S_nat := by
    by_contra h0
    have hC0 : C.natAbs = 0 := by omega
    have hD0 : D.natAbs = 0 := by omega
    rw [hC0, hD0] at hgcdCD; simp at hgcdCD
  set R : ℝ := max |(A : ℝ)| |(B' : ℝ)|
  set S : ℝ := max |(C : ℝ)| |(D : ℝ)|
  have hR_eq : R = (R_nat : ℝ) := by
    dsimp [R, R_nat]
    rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  have hS_eq : S = (S_nat : ℝ) := by
    dsimp [S, S_nat]
    rw [Nat.cast_max, Nat.cast_natAbs, Nat.cast_natAbs, Int.cast_abs, Int.cast_abs]
  have hR1 : 1 ≤ R := by rw [hR_eq]; exact_mod_cast hR_pos_nat
  have hS1 : 1 ≤ S := by rw [hS_eq]; exact_mod_cast hS_pos_nat
  have hRS_pos : 0 < R * S := by positivity
  have ht0_pos : (0 : ℝ) < (t₀ : ℝ) := by exact_mod_cast ht₀
  suffices hlog_main : (9 / 4 : ℝ) * Real.log (R * S) ≤ (5 / 8 : ℝ) * Real.log (t₀ : ℝ) + C_max by
    have hpow94 : (R * S) ^ (9 / 4 : ℝ) ≤ C₀ * (t₀ : ℝ) ^ (5 / 8 : ℝ) := by
      rw [Real.rpow_def_of_pos hRS_pos, Real.rpow_def_of_pos ht0_pos]
      dsimp [C₀]
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine ⟨hpow94, ?_⟩
    have h1 : R * S = ((R * S) ^ (9 / 4 : ℝ)) ^ (4 / 9 : ℝ) := by
      rw [← Real.rpow_mul hRS_pos.le]
      norm_num
    have h2 : (C₀ * (t₀ : ℝ) ^ (5 / 8 : ℝ)) ^ (4 / 9 : ℝ) = C₁ * (t₀ : ℝ) ^ (5 / 18 : ℝ) := by
      rw [Real.mul_rpow hC₀_pos.le (Real.rpow_nonneg ht0_pos.le _),
        ← Real.rpow_mul ht0_pos.le]
      dsimp [C₁]
      norm_num
    rw [h1, ← h2]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hRS_pos.le _) hpow94 (by norm_num)
  set K_nz : ℕ := nzAbs A * nzAbs B' * nzAbs C * nzAbs D
  have hK_pos : 0 < K_nz := by
    dsimp [K_nz]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (nzAbs_pos A) (nzAbs_pos B')) (nzAbs_pos C))
      (nzAbs_pos D)
  have hK_le : K_nz ≤ (R_nat * S_nat) ^ 2 := by
    have hA_le : nzAbs A ≤ R_nat := nzAbs_le_max_left hgcdAB
    have hB_le : nzAbs B' ≤ R_nat := nzAbs_le_max_right hgcdAB
    have hC_le : nzAbs C ≤ S_nat := nzAbs_le_max_left hgcdCD
    have hD_le : nzAbs D ≤ S_nat := nzAbs_le_max_right hgcdCD
    calc
      K_nz = nzAbs A * nzAbs B' * nzAbs C * nzAbs D := rfl
      _ ≤ R_nat * R_nat * S_nat * S_nat :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hA_le hB_le) hC_le) hD_le
      _ = (R_nat * S_nat) ^ 2 := by ring
  set M_ab : ℕ := a.natAbs * b
  have hMab_pos : 0 < M_ab := Nat.mul_pos (Int.natAbs_pos.mpr ha) hb
  have hlog_MK : Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) ≤
      Real.log (intRad (a * (b : ℤ)) : ℝ) + 2 * Real.log (R * S) := by
    have hmul_rad := rad_mul_le_mul hMab_pos hK_pos
    have hK_rad_le : K_nz.primeFactors.prod id ≤ (R_nat * S_nat) ^ 2 :=
      (Nat.le_of_dvd hK_pos (Nat.prod_primeFactors_dvd K_nz)).trans hK_le
    have hab_rad_eq : M_ab.primeFactors.prod id = intRad (a * (b : ℤ)) := by
      unfold intRad M_ab
      rw [Int.natAbs_mul, Int.natAbs_natCast]
    have hprod_pos : 0 < (M_ab * K_nz).primeFactors.prod id :=
      Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos hMab_pos hK_pos)
    have htot_le : (M_ab * K_nz).primeFactors.prod id ≤
        intRad (a * (b : ℤ)) * (R_nat * S_nat) ^ 2 := by
      rw [← hab_rad_eq]
      exact hmul_rad.trans (Nat.mul_le_mul_left _ hK_rad_le)
    have hlog := Real.log_le_log (by exact_mod_cast hprod_pos)
      (by exact_mod_cast htot_le :
        (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) ≤
          (intRad (a * (b : ℤ)) : ℝ) * ((R_nat * S_nat : ℕ) : ℝ) ^ 2)
    have hint_pos : (0 : ℝ) < (intRad (a * (b : ℤ)) : ℝ) := by
      rw [← hab_rad_eq]
      exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) hMab_pos
    rw [Real.log_mul hint_pos.ne' (pow_ne_zero 2 (by rw [Nat.cast_mul, ← hR_eq, ← hS_eq]; positivity)),
      Real.log_pow, Nat.cast_mul, ← hR_eq, ← hS_eq] at hlog
    simpa using hlog
  have hlog_slack := log_intRad_slack_le_log_t0 ht₀ hb hgcd_ab hw htwist
    (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num : (1 / 8 : ℝ) ≤ 7 / 2)
  have hht_lo := log_twistFree_height_lower_bound ha hb hR1 hS1
  let z0 : ℤ := (b : ℤ) * A ^ 9
  let z1 : ℤ := -(b : ℤ) * B' ^ 9
  let z2 : ℤ := -a * C ^ 9
  let z3 : ℤ := a * D ^ 9
  have hz_sum : z0 + z1 + z2 + z3 = 0 := by
    dsimp [z0, z1, z2, z3]; linear_combination hcross
  have hz_gcd := twistFreeTuple_natAbs_gcd_eq_one hgcdAB hgcdCD hgcd_ab
  have hmax_all : max |(z0 : ℝ)| (max |(z1 : ℝ)| (max |(z2 : ℝ)| |(z3 : ℝ)|)) =
      max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9) := by
    have hz0_abs : |(z0 : ℝ)| = (b : ℝ) * |(A : ℝ)| ^ 9 := by
      dsimp [z0]; push_cast; rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    have hz1_abs : |(z1 : ℝ)| = (b : ℝ) * |(B' : ℝ)| ^ 9 := by
      dsimp [z1]; push_cast; rw [neg_mul, abs_neg, abs_mul, abs_pow, abs_of_nonneg (by positivity)]
    have hz2_abs : |(z2 : ℝ)| = |(a : ℝ)| * |(C : ℝ)| ^ 9 := by
      dsimp [z2]; push_cast; rw [neg_mul, abs_neg, abs_mul, abs_pow]
    have hz3_abs : |(z3 : ℝ)| = |(a : ℝ)| * |(D : ℝ)| ^ 9 := by
      dsimp [z3]; push_cast; rw [abs_mul, abs_pow]
    rw [hz0_abs, hz1_abs, hz2_abs, hz3_abs, ← max_assoc,
      ← mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ b),
      ← mul_max_of_nonneg _ _ (abs_nonneg (a : ℝ)),
      max_pow_nonneg (abs_nonneg _) (abs_nonneg _) 9,
      max_pow_nonneg (abs_nonneg _) (abs_nonneg _) 9]
  have hdvd_z0 : A ≠ 0 → ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ z0 → p ∣ M_ab * K_nz := by
    intro hA0 p hp hpz
    have hpn : p ∣ b * A.natAbs ^ 9 := by
      have h := Int.ofNat_dvd.mp (hpz.trans Int.dvd_natAbs_self)
      dsimp [z0] at h
      rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
    rcases hp.dvd_mul.mp hpn with hpb | hpA9
    · exact (hpb.trans (dvd_mul_left b a.natAbs)).trans (dvd_mul_right M_ab K_nz)
    · have hpA : p ∣ nzAbs A := by unfold nzAbs; rw [if_neg hA0]; exact hp.dvd_of_dvd_pow hpA9
      exact (((hpA.trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)).trans
        (dvd_mul_right _ _)).trans (dvd_mul_left K_nz M_ab)
  have hdvd_z1 : B' ≠ 0 → ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ z1 → p ∣ M_ab * K_nz := by
    intro hB0 p hp hpz
    have hpn : p ∣ b * B'.natAbs ^ 9 := by
      have h := Int.ofNat_dvd.mp (hpz.trans Int.dvd_natAbs_self)
      dsimp [z1] at h
      rwa [neg_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h
    rcases hp.dvd_mul.mp hpn with hpb | hpB9
    · exact (hpb.trans (dvd_mul_left b a.natAbs)).trans (dvd_mul_right M_ab K_nz)
    · have hpB : p ∣ nzAbs B' := by unfold nzAbs; rw [if_neg hB0]; exact hp.dvd_of_dvd_pow hpB9
      exact (((hpB.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)).trans
        (dvd_mul_right _ _)).trans (dvd_mul_left K_nz M_ab)
  have hdvd_z2 : C ≠ 0 → ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ z2 → p ∣ M_ab * K_nz := by
    intro hC0 p hp hpz
    have hpn : p ∣ a.natAbs * C.natAbs ^ 9 := by
      have h := Int.ofNat_dvd.mp (hpz.trans Int.dvd_natAbs_self)
      dsimp [z2] at h
      rwa [neg_mul, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow] at h
    rcases hp.dvd_mul.mp hpn with hpa | hpC9
    · exact (hpa.trans (dvd_mul_right a.natAbs b)).trans (dvd_mul_right M_ab K_nz)
    · have hpC : p ∣ nzAbs C := by unfold nzAbs; rw [if_neg hC0]; exact hp.dvd_of_dvd_pow hpC9
      exact ((hpC.trans (dvd_mul_left _ _)).trans (dvd_mul_right _ _)).trans
        (dvd_mul_left K_nz M_ab)
  have hdvd_z3 : D ≠ 0 → ∀ p : ℕ, Nat.Prime p → (p : ℤ) ∣ z3 → p ∣ M_ab * K_nz := by
    intro hD0 p hp hpz
    have hpn : p ∣ a.natAbs * D.natAbs ^ 9 := by
      have h := Int.ofNat_dvd.mp (hpz.trans Int.dvd_natAbs_self)
      dsimp [z3] at h
      rwa [Int.natAbs_mul, Int.natAbs_pow] at h
    rcases hp.dvd_mul.mp hpn with hpa | hpD9
    · exact (hpa.trans (dvd_mul_right a.natAbs b)).trans (dvd_mul_right M_ab K_nz)
    · have hpD : p ∣ nzAbs D := by unfold nzAbs; rw [if_neg hD0]; exact hp.dvd_of_dvd_pow hpD9
      exact (hpD.trans (dvd_mul_left _ _)).trans (dvd_mul_left K_nz M_ab)
  by_cases hABCD : A * B' * C * D = 0
  · by_cases hAB_zero : A = 0 ∨ B' = 0
    · by_cases hCD_zero : C = 0 ∨ D = 0
      · have hR_one : R_nat = 1 := by
          rcases hAB_zero with rfl | rfl
          · simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hgcdAB
            dsimp [R_nat]; simp [hgcdAB]
          · simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcdAB
            dsimp [R_nat]; simp [hgcdAB]
        have hS_one : S_nat = 1 := by
          rcases hCD_zero with rfl | rfl
          · simp only [Int.natAbs_zero, Nat.gcd_zero_left] at hgcdCD
            dsimp [S_nat]; simp [hgcdCD]
          · simp only [Int.natAbs_zero, Nat.gcd_zero_right] at hgcdCD
            dsimp [S_nat]; simp [hgcdCD]
        have hRS_one : R * S = 1 := by rw [hR_eq, hS_eq, hR_one, hS_one]; norm_num
        rw [hRS_one, Real.log_one, mul_zero]
        have hlog_t0_nonneg : 0 ≤ Real.log (t₀ : ℝ) := Real.log_nonneg (by exact_mod_cast ht₀)
        have hC0_le : 0 ≤ C_max := (le_max_right C₂ 0).trans (le_max_right C₃ _)
        linarith
      · push Not at hCD_zero
        obtain ⟨hC0, hD0⟩ := hCD_zero
        have hz2_nz : z2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 9 hC0)
        have hz3_nz : z3 ≠ 0 := mul_ne_zero ha (pow_ne_zero 9 hD0)
        rcases hAB_zero with rfl | rfl
        · have hB0 : B' ≠ 0 := by intro h0; subst h0; simp at hgcdAB
          have hz1_nz : z1 ≠ 0 :=
            mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hb.ne')) (pow_ne_zero 9 hB0)
          have hz0_eq : z0 = 0 := by simp [z0]
          have hsum3 : z1 + z2 + z3 = 0 := by rw [hz0_eq, zero_add] at hz_sum; exact hz_sum
          have hgcd3 : Nat.gcd z1.natAbs (Nat.gcd z2.natAbs z3.natAbs) = 1 := by
            simpa [z0, z1, z2, z3] using hz_gcd
          have habc3 := hC₂ z1 z2 z3 hz1_nz hz2_nz hz3_nz hsum3 hgcd3
          have hmax3 : max |(z1 : ℝ)| (max |(z2 : ℝ)| |(z3 : ℝ)|) =
              max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9) := by
            have h0_le : (0 : ℝ) ≤ max |(z1 : ℝ)| (max |(z2 : ℝ)| |(z3 : ℝ)|) :=
              (abs_nonneg (z1 : ℝ)).trans (le_max_left _ _)
            rw [← hmax_all, hz0_eq, Int.cast_zero, abs_zero, max_eq_right h0_le]
          have hrad3 : intRad (z1 * z2 * z3) ≤ (M_ab * K_nz).primeFactors.prod id := by
            unfold intRad
            refine Nat.le_of_dvd
              (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos hMab_pos hK_pos))
              (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_)
            obtain ⟨hp_p, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
            rw [Nat.mem_primeFactors]
            refine ⟨hp_p, ?_, (Nat.mul_pos hMab_pos hK_pos).ne'⟩
            have hpz : (p : ℤ) ∣ z1 * z2 * z3 :=
              (Int.ofNat_dvd.mpr hp_dvd).trans Int.natAbs_dvd_self
            rcases Int.Prime.dvd_mul' hp_p hpz with hp12 | hp3
            · rcases Int.Prime.dvd_mul' hp_p hp12 with hp1 | hp2
              · exact hdvd_z1 hB0 p hp_p hp1
              · exact hdvd_z2 hC0 p hp_p hp2
            · exact hdvd_z3 hD0 p hp_p hp3
          have hlog_r3 : Real.log (intRad (z1 * z2 * z3) : ℝ) ≤
              Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) :=
            Real.log_le_log (by
              exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _)
                (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hz1_nz hz2_nz) hz3_nz)))
              (by exact_mod_cast hrad3)
          have hC2_le : C₂ ≤ C_max := (le_max_left C₂ 0).trans (le_max_right C₃ _)
          rw [hmax3] at habc3
          linarith
        · have hA0 : A ≠ 0 := by intro h0; subst h0; simp at hgcdAB
          have hz0_nz : z0 ≠ 0 := mul_ne_zero (by exact_mod_cast hb.ne') (pow_ne_zero 9 hA0)
          have hz1_eq : z1 = 0 := by simp [z1]
          have hsum3 : z0 + z2 + z3 = 0 := by rw [hz1_eq] at hz_sum; linarith
          have hgcd3 : Nat.gcd z0.natAbs (Nat.gcd z2.natAbs z3.natAbs) = 1 := by
            simpa [z0, z1, z2, z3] using hz_gcd
          have habc3 := hC₂ z0 z2 z3 hz0_nz hz2_nz hz3_nz hsum3 hgcd3
          have hmax3 : max |(z0 : ℝ)| (max |(z2 : ℝ)| |(z3 : ℝ)|) =
              max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9) := by
            have h0_le : (0 : ℝ) ≤ max |(z2 : ℝ)| |(z3 : ℝ)| :=
              (abs_nonneg (z2 : ℝ)).trans (le_max_left _ _)
            rw [← hmax_all, hz1_eq, Int.cast_zero, abs_zero, max_eq_right h0_le]
          have hrad3 : intRad (z0 * z2 * z3) ≤ (M_ab * K_nz).primeFactors.prod id := by
            unfold intRad
            refine Nat.le_of_dvd
              (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos hMab_pos hK_pos))
              (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_)
            obtain ⟨hp_p, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
            rw [Nat.mem_primeFactors]
            refine ⟨hp_p, ?_, (Nat.mul_pos hMab_pos hK_pos).ne'⟩
            have hpz : (p : ℤ) ∣ z0 * z2 * z3 :=
              (Int.ofNat_dvd.mpr hp_dvd).trans Int.natAbs_dvd_self
            rcases Int.Prime.dvd_mul' hp_p hpz with hp02 | hp3
            · rcases Int.Prime.dvd_mul' hp_p hp02 with hp0 | hp2
              · exact hdvd_z0 hA0 p hp_p hp0
              · exact hdvd_z2 hC0 p hp_p hp2
            · exact hdvd_z3 hD0 p hp_p hp3
          have hlog_r3 : Real.log (intRad (z0 * z2 * z3) : ℝ) ≤
              Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) :=
            Real.log_le_log (by
              exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _)
                (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hz0_nz hz2_nz) hz3_nz)))
              (by exact_mod_cast hrad3)
          have hC2_le : C₂ ≤ C_max := (le_max_left C₂ 0).trans (le_max_right C₃ _)
          rw [hmax3] at habc3
          linarith
    · push Not at hAB_zero
      obtain ⟨hA0, hB0⟩ := hAB_zero
      have hCD_zero : C = 0 ∨ D = 0 := by
        rcases mul_eq_zero.mp hABCD with hABC | hD0
        · rcases mul_eq_zero.mp hABC with hAB' | hC0
          · exfalso; exact mul_ne_zero hA0 hB0 hAB'
          · exact Or.inl hC0
        · exact Or.inr hD0
      have hz0_nz : z0 ≠ 0 := mul_ne_zero (by exact_mod_cast hb.ne') (pow_ne_zero 9 hA0)
      have hz1_nz : z1 ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hb.ne')) (pow_ne_zero 9 hB0)
      rcases hCD_zero with rfl | rfl
      · have hD0 : D ≠ 0 := by intro h0; subst h0; simp at hgcdCD
        have hz3_nz : z3 ≠ 0 := mul_ne_zero ha (pow_ne_zero 9 hD0)
        have hz2_eq : z2 = 0 := by simp [z2]
        have hsum3 : z0 + z1 + z3 = 0 := by rw [hz2_eq] at hz_sum; linarith
        have hgcd3 : Nat.gcd z0.natAbs (Nat.gcd z1.natAbs z3.natAbs) = 1 := by
          simpa [z0, z1, z2, z3] using hz_gcd
        have habc3 := hC₂ z0 z1 z3 hz0_nz hz1_nz hz3_nz hsum3 hgcd3
        have hmax3 : max |(z0 : ℝ)| (max |(z1 : ℝ)| |(z3 : ℝ)|) =
            max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9) := by
          have h23 : max |(z2 : ℝ)| |(z3 : ℝ)| = |(z3 : ℝ)| := by
            rw [hz2_eq, Int.cast_zero, abs_zero, max_eq_right (abs_nonneg (z3 : ℝ))]
          rw [← hmax_all, h23]
        have hrad3 : intRad (z0 * z1 * z3) ≤ (M_ab * K_nz).primeFactors.prod id := by
          unfold intRad
          refine Nat.le_of_dvd
            (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos hMab_pos hK_pos))
            (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_)
          obtain ⟨hp_p, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
          rw [Nat.mem_primeFactors]
          refine ⟨hp_p, ?_, (Nat.mul_pos hMab_pos hK_pos).ne'⟩
          have hpz : (p : ℤ) ∣ z0 * z1 * z3 :=
            (Int.ofNat_dvd.mpr hp_dvd).trans Int.natAbs_dvd_self
          rcases Int.Prime.dvd_mul' hp_p hpz with hp01 | hp3
          · rcases Int.Prime.dvd_mul' hp_p hp01 with hp0 | hp1
            · exact hdvd_z0 hA0 p hp_p hp0
            · exact hdvd_z1 hB0 p hp_p hp1
          · exact hdvd_z3 hD0 p hp_p hp3
        have hlog_r3 : Real.log (intRad (z0 * z1 * z3) : ℝ) ≤
            Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) :=
          Real.log_le_log (by
            exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _)
              (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hz0_nz hz1_nz) hz3_nz)))
            (by exact_mod_cast hrad3)
        have hC2_le : C₂ ≤ C_max := (le_max_left C₂ 0).trans (le_max_right C₃ _)
        rw [hmax3] at habc3
        linarith
      · have hC0 : C ≠ 0 := by intro h0; subst h0; simp at hgcdCD
        have hz2_nz : z2 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 9 hC0)
        have hz3_eq : z3 = 0 := by simp [z3]
        have hsum3 : z0 + z1 + z2 = 0 := by rw [hz3_eq] at hz_sum; linarith
        have hgcd3 : Nat.gcd z0.natAbs (Nat.gcd z1.natAbs z2.natAbs) = 1 := by
          simpa [z0, z1, z2, z3] using hz_gcd
        have habc3 := hC₂ z0 z1 z2 hz0_nz hz1_nz hz2_nz hsum3 hgcd3
        have hmax3 : max |(z0 : ℝ)| (max |(z1 : ℝ)| |(z2 : ℝ)|) =
            max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9) := by
          have h23 : max |(z2 : ℝ)| |(z3 : ℝ)| = |(z2 : ℝ)| := by
            rw [hz3_eq, Int.cast_zero, abs_zero, max_eq_left (abs_nonneg (z2 : ℝ))]
          rw [← hmax_all, h23]
        have hrad3 : intRad (z0 * z1 * z2) ≤ (M_ab * K_nz).primeFactors.prod id := by
          unfold intRad
          refine Nat.le_of_dvd
            (Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _) (Nat.mul_pos hMab_pos hK_pos))
            (Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_)
          obtain ⟨hp_p, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
          rw [Nat.mem_primeFactors]
          refine ⟨hp_p, ?_, (Nat.mul_pos hMab_pos hK_pos).ne'⟩
          have hpz : (p : ℤ) ∣ z0 * z1 * z2 :=
            (Int.ofNat_dvd.mpr hp_dvd).trans Int.natAbs_dvd_self
          rcases Int.Prime.dvd_mul' hp_p hpz with hp01 | hp2
          · rcases Int.Prime.dvd_mul' hp_p hp01 with hp0 | hp1
            · exact hdvd_z0 hA0 p hp_p hp0
            · exact hdvd_z1 hB0 p hp_p hp1
          · exact hdvd_z2 hC0 p hp_p hp2
        have hlog_r3 : Real.log (intRad (z0 * z1 * z2) : ℝ) ≤
            Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) :=
          Real.log_le_log (by
            exact_mod_cast Nat.pos_of_dvd_of_pos (Nat.prod_primeFactors_dvd _)
              (Int.natAbs_pos.mpr (mul_ne_zero (mul_ne_zero hz0_nz hz1_nz) hz2_nz)))
            (by exact_mod_cast hrad3)
        have hC2_le : C₂ ≤ C_max := (le_max_left C₂ 0).trans (le_max_right C₃ _)
        rw [hmax3] at habc3
        linarith
  · have hP_eval : MvPolynomial.aeval
        ![(b : ℚ) * (A : ℚ) ^ 9, -(b : ℚ) * (B' : ℚ) ^ 9, -(a : ℚ) * (C : ℚ) ^ 9] P ≠ 0 :=
      hoff.resolve_left hABCD
    have hD0 : D ≠ 0 := right_ne_zero_of_mul hABCD
    have hABC : A * B' * C ≠ 0 := left_ne_zero_of_mul hABCD
    have hC0 : C ≠ 0 := right_ne_zero_of_mul hABC
    have hAB : A * B' ≠ 0 := left_ne_zero_of_mul hABC
    have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB
    have hB0 : B' ≠ 0 := right_ne_zero_of_mul hAB
    let zVec : Fin 4 → ℤ := twistFreeTuple A B' C D a b
    let aVec : Fin 4 → ℚ := fun i => (zVec i : ℚ)
    have hsum_q : ∑ i : Fin 4, aVec i = 0 := by
      rw [Fin.sum_univ_four]
      dsimp [aVec, zVec, twistFreeTuple]
      exact_mod_cast hz_sum
    have hnz_q : ∀ i : Fin 4, aVec i ≠ 0 := by
      intro i; fin_cases i
      · change ((z0 : ℤ) : ℚ) ≠ 0
        exact_mod_cast (mul_ne_zero (by exact_mod_cast hb.ne') (pow_ne_zero 9 hA0) : z0 ≠ 0)
      · change ((z1 : ℤ) : ℚ) ≠ 0
        exact_mod_cast (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hb.ne'))
          (pow_ne_zero 9 hB0) : z1 ≠ 0)
      · change ((z2 : ℤ) : ℚ) ≠ 0
        exact_mod_cast (mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero 9 hC0) : z2 ≠ 0)
      · change ((z3 : ℤ) : ℚ) ≠ 0
        exact_mod_cast (mul_ne_zero ha (pow_ne_zero 9 hD0) : z3 ≠ 0)
    have haeval : MvPolynomial.aeval (aVec ∘ Fin.castSucc) P ≠ 0 := by
      have hcast : aVec ∘ Fin.castSucc =
          ![(b : ℚ) * (A : ℚ) ^ 9, -(b : ℚ) * (B' : ℚ) ^ 9, -(a : ℚ) * (C : ℚ) ^ 9] := by
        funext i; fin_cases i <;> simp [aVec, zVec, twistFreeTuple]
      rwa [hcast]
    have hmain := hC₃ ℚ ℚ aVec hsum_q hnz_q haeval (finrank_ratioField_rat_le_one aVec)
    rw [charge_rat_rat, add_zero, cost_rat, mul_one] at hmain
    have hht : tupleHeight aVec = Real.log (max ((b : ℝ) * R ^ 9) (|(a : ℝ)| * S ^ 9)) := by
      rw [tupleHeight_intCast_of_gcd_eq_one zVec
          (twistFreeTuple_finset_gcd_eq_one hgcdAB hgcdCD hgcd_ab),
        ← Finset.sup'_univ_eq_ciSup, fin4_sup'_univ]
      have hz0_v : zVec 0 = z0 := rfl
      have hz1_v : zVec 1 = z1 := rfl
      have hz2_v : zVec 2 = z2 := rfl
      have hz3_v : zVec 3 = z3 := rfl
      rw [hz0_v, hz1_v, hz2_v, hz3_v]
      push_cast
      exact congrArg Real.log hmax_all
    have hrad : radical aVec ≤ Real.log (((M_ab * K_nz).primeFactors.prod id : ℕ) : ℝ) := by
      refine radical_le_log_primeFactors_of_support aVec (M_ab * K_nz) fun val hv => ?_
      obtain ⟨i, hi⟩ := radical_intCast_support_dvd_prod zVec val hv
      set p := Ideal.absNorm val.asIdeal
      have hp : Nat.Prime p := prime_absNorm_heightOne_rat val
      rw [Nat.mem_primeFactors]
      refine ⟨hp, ?_, (Nat.mul_pos hMab_pos hK_pos).ne'⟩
      fin_cases i
      · exact hdvd_z0 hA0 p hp hi
      · exact hdvd_z1 hB0 p hp hi
      · exact hdvd_z2 hC0 p hp hi
      · exact hdvd_z3 hD0 p hp hi
    have hrad_mul := mul_le_mul_of_nonneg_left (hrad.trans hlog_MK)
      (by norm_num : (0 : ℝ) ≤ 1 + 1 / 8)
    have hC3_le : C₃ ≤ C_max := le_max_left C₃ _
    linarith

/-- **Direct Rational Collision Off-Locus Corollary (Paper §3):**
Under `SharpHigherAbcProp`, there exist a single fixed nonzero homogeneous polynomial
`P : MvPolynomial (Fin 3) ℚ` and constants `C₀ > 0`, `C₁ > 0` (**independent of `t₀`**) such that
every nontrivial rational collision `diagPoly9 (t₀ : ℚ) x y = diagPoly9 (t₀ : ℚ) u z` (`0 < t₀`,
`(x, y) ≠ (u, z)`) clears denominators to primitive projective pairs `(A, B')`, `(C, D)` and
reduced fraction `a / b` for which either `(b*A^9, -b*B'^9, -a*C^9)` lies on `V(P)` (with
`A * B' * C * D ≠ 0`), or `(max |A| |B'| * max |C| |D|)^(9/4) ≤ C₀ * t₀^(5/8)` (`RS ≤ C₁ * t₀^(5/18)`). -/
theorem sharpHigherAbc_diagPoly9_collision_offLocus (habc : SharpHigherAbcProp) :
    ∃ (P : MvPolynomial (Fin 3) ℚ) (C₀ C₁ : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ 0 < C₀ ∧ 0 < C₁ ∧
      ∀ (t₀ : ℕ), 0 < t₀ → ∀ x y u z : ℚ,
        (x, y) ≠ (u, z) →
        diagPoly9 (t₀ : ℚ) x y = diagPoly9 (t₀ : ℚ) u z →
        ∃ (A B' C D a : ℤ) (b : ℕ) (lam₁ lam₂ w : ℚ),
          lam₁ ≠ 0 ∧ lam₂ ≠ 0 ∧ w ≠ 0 ∧ a ≠ 0 ∧ 0 < b ∧
          Nat.gcd A.natAbs B'.natAbs = 1 ∧
          Nat.gcd C.natAbs D.natAbs = 1 ∧
          Nat.gcd a.natAbs b = 1 ∧
          x = lam₁ * (A : ℚ) ∧ u = lam₁ * (B' : ℚ) ∧
          z = lam₂ * (C : ℚ) ∧ y = lam₂ * (D : ℚ) ∧
          (b : ℤ) * (A ^ 9 - B' ^ 9) = a * (C ^ 9 - D ^ 9) ∧
          (a : ℚ) / (b : ℚ) = (t₀ : ℚ) * w ^ 9 ∧
          ((A * B' * C * D ≠ 0 ∧
              MvPolynomial.aeval
                ![(b : ℚ) * (A : ℚ) ^ 9, -(b : ℚ) * (B' : ℚ) ^ 9, -(a : ℚ) * (C : ℚ) ^ 9] P = 0) ∨
            ((max |(A : ℝ)| |(B' : ℝ)| * max |(C : ℝ)| |(D : ℝ)|) ^ (9 / 4 : ℝ) ≤
                C₀ * (t₀ : ℝ) ^ (5 / 8 : ℝ) ∧
              max |(A : ℝ)| |(B' : ℝ)| * max |(C : ℝ)| |(D : ℝ)| ≤
                C₁ * (t₀ : ℝ) ^ (5 / 18 : ℝ))) := by
  obtain ⟨P, C₀, C₁, hP_nz, hP_hom, hC₀, hC₁, hbound⟩ :=
    sharpHigherAbc_twistFree_offLocus_bound habc
  refine ⟨P, C₀, C₁, hP_nz, hP_hom, hC₀, hC₁, ?_⟩
  intro t₀ ht₀ x y u z hne hcoll
  obtain ⟨A, B', C, D, a, b, lam₁, lam₂, w, hlam₁, hlam₂, hw, ha, hb,
    hgcdAB, hgcdCD, hgcd_ab, hxA, huB, hzC, hyD, _, _, hcross, htwist⟩ :=
    extract_twistFree_collision_data ht₀ hne hcoll
  refine ⟨A, B', C, D, a, b, lam₁, lam₂, w, hlam₁, hlam₂, hw, ha, hb,
    hgcdAB, hgcdCD, hgcd_ab, hxA, huB, hzC, hyD, hcross, htwist, ?_⟩
  by_cases hoff : A * B' * C * D = 0 ∨
      MvPolynomial.aeval
        ![(b : ℚ) * (A : ℚ) ^ 9, -(b : ℚ) * (B' : ℚ) ^ 9, -(a : ℚ) * (C : ℚ) ^ 9] P ≠ 0
  · exact Or.inr (hbound t₀ ht₀ A B' C D a b w ha hb hw hgcdAB hgcdCD hgcd_ab hcross htwist hoff)
  · push Not at hoff
    exact Or.inl hoff

-- ============================================================================
-- PART 2: Weighted Wronskian Equal-Order Column Cancellation (`Loss ≤ 2`) &
-- Curve Characteristic Bounds (Paper §3)
-- ============================================================================

/-! ### Section 2A: `3 × 3` Polynomial Wronskian & Equal-Order Column Cancellation (`Loss ≤ 2`) -/

/-- Explicit `3 × 3` determinant over any commutative ring `R`. -/
def det3 {R : Type*} [CommRing R] (a₀ b₀ c₀ a₁ b₁ c₁ a₂ b₂ c₂ : R) : R :=
  a₀ * (b₁ * c₂ - c₁ * b₂) - b₀ * (a₁ * c₂ - c₁ * a₂) + c₀ * (a₁ * b₂ - b₁ * a₂)

/-- Universal `3 × 3` Wronskian `W(s₁, s₂, s₃)` of derivative orders `0, 1, 2`. -/
def wronskian3 {R : Type*} [CommRing R] (D : R →+ R) (s₁ s₂ s₃ : R) : R :=
  det3 s₁ s₂ s₃ (D s₁) (D s₂) (D s₃) (D (D s₁)) (D (D s₂)) (D (D s₃))

/-- Polynomial `3 × 3` Wronskian `W(f₁, f₂, f₃)` over `R[X]` using `Polynomial.derivative`. -/
def polyWronskian3 {R : Type*} [CommRing R] (f₁ f₂ f₃ : R[X]) : R[X] :=
  wronskian3 Polynomial.derivative.toAddMonoidHom f₁ f₂ f₃

private theorem derivative_C_mul_eq {R : Type*} [CommRing R] (c : R) (f : R[X]) :
    (Polynomial.C c * f).derivative = Polynomial.C c * f.derivative := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add]

/-- **Column-Subtraction Invariance of `polyWronskian3` (Paper §3):**
Subtracting any constant multiple `C c * f₁` of column 1 from column 2 leaves
`polyWronskian3 f₁ f₂ f₃` identically unchanged over any commutative ring `R`. -/
theorem polyWronskian3_sub_C_mul_col1 {R : Type*} [CommRing R] (c : R) (f₁ f₂ f₃ : R[X]) :
    polyWronskian3 f₁ (f₂ - Polynomial.C c * f₁) f₃ = polyWronskian3 f₁ f₂ f₃ := by
  unfold polyWronskian3 wronskian3 det3
  simp only [LinearMap.toAddMonoidHom_coe, map_sub, derivative_C_mul_eq]
  ring

private theorem derivative_X_pow_succ {R : Type*} [CommRing R] (n : ℕ) :
    (Polynomial.X ^ (n + 1) : R[X]).derivative = ((n + 1 : ℕ) : R[X]) * Polynomial.X ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (Polynomial.X : R[X]) (m + 1), Polynomial.derivative_mul, ih,
      Polynomial.derivative_X]
    push_cast
    ring

/-- Differentiation drops `X`-power divisibility by at most `1`: `X^k ∣ f → X^(k - 1) ∣ f'`. -/
theorem X_pow_sub_one_dvd_derivative {R : Type*} [CommRing R] {k : ℕ} {f : R[X]}
    (hf : Polynomial.X ^ k ∣ f) : Polynomial.X ^ (k - 1) ∣ f.derivative := by
  rcases k with _ | n
  · simp
  · obtain ⟨q, rfl⟩ := hf
    rw [Nat.add_sub_cancel, Polynomial.derivative_mul, derivative_X_pow_succ]
    refine ⟨((n + 1 : ℕ) : R[X]) * q + Polynomial.X * q.derivative, ?_⟩
    ring

private theorem X_pow_le_dvd_mul {R : Type*} [CommRing R] {i j r : ℕ} {P Q : R[X]}
    (hP : Polynomial.X ^ i ∣ P) (hQ : Polynomial.X ^ j ∣ Q) (hle : r ≤ i + j) :
    Polynomial.X ^ r ∣ P * Q := by
  have hmul : Polynomial.X ^ (i + j) ∣ P * Q := by
    rw [pow_add]
    exact mul_dvd_mul hP hQ
  exact (pow_dvd_pow Polynomial.X hle).trans hmul

/-- **Shifted-Column Divisibility Lemma (`m` and `m + 1 → 2m - 2`):**
Over any commutative ring `R`, if `1 ≤ m`, `X ^ m ∣ f₁`, and `X ^ (m + 1) ∣ g₂`, then
`X ^ (2 * m - 2) ∣ polyWronskian3 f₁ g₂ f₃` for every `f₃ : R[X]`. -/
theorem X_pow_two_mul_sub_two_dvd_polyWronskian3_of_shifted {R : Type*} [CommRing R]
    {m : ℕ} (hm : 1 ≤ m) {f₁ g₂ f₃ : R[X]}
    (hf₁ : Polynomial.X ^ m ∣ f₁) (hg₂ : Polynomial.X ^ (m + 1) ∣ g₂) :
    Polynomial.X ^ (2 * m - 2) ∣ polyWronskian3 f₁ g₂ f₃ := by
  have ha0 : Polynomial.X ^ m ∣ f₁ := hf₁
  have ha1 : Polynomial.X ^ (m - 1) ∣ f₁.derivative := X_pow_sub_one_dvd_derivative ha0
  have ha2 : Polynomial.X ^ (m - 2) ∣ f₁.derivative.derivative := by
    simpa [Nat.sub_sub] using X_pow_sub_one_dvd_derivative ha1
  have hb0 : Polynomial.X ^ (m + 1) ∣ g₂ := hg₂
  have hb1 : Polynomial.X ^ m ∣ g₂.derivative := by
    simpa using X_pow_sub_one_dvd_derivative hb0
  have hb2 : Polynomial.X ^ (m - 1) ∣ g₂.derivative.derivative :=
    X_pow_sub_one_dvd_derivative hb1
  have hm01 : Polynomial.X ^ (2 * m - 2) ∣ f₁ * g₂.derivative - g₂ * f₁.derivative :=
    dvd_sub (X_pow_le_dvd_mul ha0 hb1 (by omega)) (X_pow_le_dvd_mul hb0 ha1 (by omega))
  have hm02 : Polynomial.X ^ (2 * m - 2) ∣ f₁ * g₂.derivative.derivative - g₂ * f₁.derivative.derivative :=
    dvd_sub (X_pow_le_dvd_mul ha0 hb2 (by omega)) (X_pow_le_dvd_mul hb0 ha2 (by omega))
  have hm12 : Polynomial.X ^ (2 * m - 2) ∣
      f₁.derivative * g₂.derivative.derivative - g₂.derivative * f₁.derivative.derivative :=
    dvd_sub (X_pow_le_dvd_mul ha1 hb2 (by omega)) (X_pow_le_dvd_mul hb1 ha2 (by omega))
  have hexpand : polyWronskian3 f₁ g₂ f₃ =
      f₃.derivative.derivative * (f₁ * g₂.derivative - g₂ * f₁.derivative) -
        f₃.derivative * (f₁ * g₂.derivative.derivative - g₂ * f₁.derivative.derivative) +
        f₃ * (f₁.derivative * g₂.derivative.derivative - g₂.derivative * f₁.derivative.derivative) := by
    unfold polyWronskian3 wronskian3 det3
    simp only [LinearMap.toAddMonoidHom_coe]
    ring
  rw [hexpand]
  exact dvd_add
    (dvd_sub (dvd_mul_of_dvd_right hm01 _) (dvd_mul_of_dvd_right hm02 _))
    (dvd_mul_of_dvd_right hm12 _)

/-- **Equal-Order Column Cancellation Theorem over Any Field `K` (`Loss ≤ 2`):**
If `f₁ = X ^ m * u₁` and `f₂ = X ^ m * u₂` (`1 ≤ m`) with `u₁(0) ≠ 0` and `u₂(0) ≠ 0`, then
setting `c = u₂(0) / u₁(0) ≠ 0` raises column 2's valuation to `X ^ (m + 1) ∣ (f₂ - C c * f₁)`
and proves `X ^ (2 * m - 2) ∣ polyWronskian3 f₁ f₂ f₃` (`loss = 2m - (2m - 2) = 2`, strictly
improving the naive distinct-order bound `3` to `2`). -/
theorem polyWronskian3_equal_order_cancellation_field {K : Type*} [Field K]
    {m : ℕ} (hm : 1 ≤ m) {u₁ u₂ f₃ : K[X]}
    (hu₁ : u₁.eval 0 ≠ 0) (hu₂ : u₂.eval 0 ≠ 0) :
    let f₁ : K[X] := Polynomial.X ^ m * u₁
    let f₂ : K[X] := Polynomial.X ^ m * u₂
    let c : K := u₂.eval 0 / u₁.eval 0
    c ≠ 0 ∧
    Polynomial.X ^ (m + 1) ∣ (f₂ - Polynomial.C c * f₁) ∧
    Polynomial.X ^ (2 * m - 2) ∣ polyWronskian3 f₁ f₂ f₃ := by
  dsimp only
  set c : K := u₂.eval 0 / u₁.eval 0
  have hc_ne : c ≠ 0 := div_ne_zero hu₂ hu₁
  have hroot : (u₂ - Polynomial.C c * u₁).IsRoot 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
    dsimp [c]
    rw [div_mul_cancel₀ _ hu₁, sub_self]
  have hX_dvd : Polynomial.X ∣ (u₂ - Polynomial.C c * u₁) := by
    have hd := Polynomial.dvd_iff_isRoot.mpr hroot
    simpa using hd
  obtain ⟨h, hh⟩ := hX_dvd
  have hshift_dvd : Polynomial.X ^ (m + 1) ∣
      (Polynomial.X ^ m * u₂ - Polynomial.C c * (Polynomial.X ^ m * u₁)) := by
    refine ⟨h, ?_⟩
    calc
      Polynomial.X ^ m * u₂ - Polynomial.C c * (Polynomial.X ^ m * u₁)
          = Polynomial.X ^ m * (u₂ - Polynomial.C c * u₁) := by ring
      _ = Polynomial.X ^ m * (Polynomial.X * h) := by rw [hh]
      _ = Polynomial.X ^ (m + 1) * h := by ring
  have hw_dvd : Polynomial.X ^ (2 * m - 2) ∣
      polyWronskian3 (Polynomial.X ^ m * u₁) (Polynomial.X ^ m * u₂) f₃ := by
    rw [← polyWronskian3_sub_C_mul_col1 c (Polynomial.X ^ m * u₁) (Polynomial.X ^ m * u₂) f₃]
    exact X_pow_two_mul_sub_two_dvd_polyWronskian3_of_shifted hm ⟨u₁, rfl⟩ hshift_dvd
  exact ⟨hc_ne, hshift_dvd, hw_dvd⟩

/-- Specialization of `polyWronskian3_equal_order_cancellation_field` to `Polynomial ℚ` (`ℚ[X]`). -/
theorem polyWronskian3_equal_order_cancellation_rat
    {m : ℕ} (hm : 1 ≤ m) {u₁ u₂ f₃ : ℚ[X]}
    (hu₁ : u₁.eval 0 ≠ 0) (hu₂ : u₂.eval 0 ≠ 0) :
    Polynomial.X ^ (m + 1) ∣
        (Polynomial.X ^ m * u₂ - Polynomial.C (u₂.eval 0 / u₁.eval 0) * (Polynomial.X ^ m * u₁)) ∧
      Polynomial.X ^ (2 * m - 2) ∣
        polyWronskian3 (Polynomial.X ^ m * u₁) (Polynomial.X ^ m * u₂) f₃ := by
  obtain ⟨_, h1, h2⟩ := polyWronskian3_equal_order_cancellation_field hm hu₁ hu₂ (f₃ := f₃)
  exact ⟨h1, h2⟩

private theorem derivative_natCast_mul_X_pow_succ {R : Type*} [CommRing R] (c n : ℕ) :
    ((c : R[X]) * Polynomial.X ^ (n + 1)).derivative =
      (c : R[X]) * ((n + 1 : ℕ) : R[X]) * Polynomial.X ^ n := by
  rw [Polynomial.derivative_mul, Polynomial.derivative_natCast, zero_mul, zero_add,
    derivative_X_pow_succ]
  ring

/-- **Exact Sharpness of `Loss = 2` (`f₁ = X^m, f₂ = X^m(1 + X), f₃ = 1` in `ℚ[X]`):**
`polyWronskian3 (X^m) (X^m * (1 + X)) 1 = m(m + 1) X^(2m - 2)` (`exact valuation 2m - 2`,
exact loss `2`, nonzero for all `m ≥ 1`), whereas distinct modulo-`9` orders `(X, X^10, 1)` give
`90 X^8` (`1 + 10 - 8 = 3`, exact loss `3`). -/
theorem polyWronskian3_equal_order_sharpness_rat {m : ℕ} (hm : 1 ≤ m) :
    polyWronskian3 (Polynomial.X ^ m : ℚ[X]) (Polynomial.X ^ m * (1 + Polynomial.X)) 1 =
      Polynomial.C ((m : ℚ) * ((m : ℚ) + 1)) * Polynomial.X ^ (2 * m - 2) ∧
    polyWronskian3 (Polynomial.X : ℚ[X]) (Polynomial.X ^ 10) 1 =
      Polynomial.C 90 * Polynomial.X ^ 8 := by
  constructor
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsub := polyWronskian3_sub_C_mul_col1 (1 : ℚ)
      (Polynomial.X ^ (k + 1) : ℚ[X]) (Polynomial.X ^ (k + 1) * (1 + Polynomial.X)) 1
    have hdiff : (Polynomial.X ^ (k + 1) * (1 + Polynomial.X) : ℚ[X]) -
        Polynomial.C 1 * Polynomial.X ^ (k + 1) = Polynomial.X ^ (k + 2) := by
      simp only [map_one]
      ring
    rw [hdiff] at hsub
    rw [← hsub]
    unfold polyWronskian3 wronskian3 det3
    simp only [LinearMap.toAddMonoidHom_coe, Polynomial.derivative_one, Polynomial.derivative_zero]
    rcases k with _ | j
    · rw [derivative_X_pow_succ 0, derivative_X_pow_succ 1,
        derivative_natCast_mul_X_pow_succ 2 0]
      simp
      ring
    · rw [derivative_X_pow_succ (j + 1), show j + 1 + 2 = (j + 2) + 1 by omega,
        derivative_X_pow_succ (j + 2),
        derivative_natCast_mul_X_pow_succ (j + 1 + 1) j,
        derivative_natCast_mul_X_pow_succ (j + 2 + 1) (j + 1)]
      have hexp : 2 * (j + 1 + 1) - 2 = j + (j + 1) + 1 := by omega
      rw [hexp]
      simp only [Polynomial.C_mul, Polynomial.C_add, Polynomial.C_1, Polynomial.C_eq_natCast,
        Nat.cast_add, Nat.cast_one]
      ring
  · unfold polyWronskian3 wronskian3 det3
    simp only [LinearMap.toAddMonoidHom_coe, Polynomial.derivative_one, Polynomial.derivative_zero,
      Polynomial.derivative_X]
    rw [show (10 : ℕ) = 9 + 1 by rfl, derivative_X_pow_succ 9,
      derivative_natCast_mul_X_pow_succ 10 8]
    simp only [map_ofNat]
    push_cast
    ring

/-! ### Section 2B: Universal Marked Local-Loss Bound, Global Summation `(8)`, & Curve `χ` Bounds -/

/-- Modulo-`9` congruence of distinct orders forces gap `|m₁ - m₂| ≥ 9`. -/
theorem mod9_distinct_orders_gap_ge_nine {m₁ m₂ : ℕ} (hne : m₁ ≠ m₂)
    (hmod : m₁ % 9 = m₂ % 9) : 9 ≤ |(m₁ : ℤ) - (m₂ : ℤ)| := by
  rcases le_total (m₁ : ℤ) (m₂ : ℤ) with hle | hle
  · rw [abs_of_nonpos (by omega)]
    omega
  · rw [abs_of_nonneg (by omega)]
    omega

/-- **Universal Marked Local-Loss Bound (Paper §3):**
At any marked point `Q` with positive vanishing-pair orders `m₁, m₂ ≥ g_Q`:
- if `m₁ = m₂` and `δ_Q ≤ 2` (from equal-order column cancellation!), **or**
- if `|(m₁ : ℤ) - (m₂ : ℤ)| ≥ 9` and `δ_Q ≤ 3` (naive distinct-order bound),
then `δ_Q ≤ 2 + (2 / 9) * (m₁ + m₂ - 2 * g_Q)`. -/
theorem universal_marked_local_loss_bound {m₁ m₂ g_Q : ℕ} {δ_Q : ℚ}
    (hm₁ : g_Q ≤ m₁) (hm₂ : g_Q ≤ m₂)
    (hcases : (m₁ = m₂ ∧ δ_Q ≤ 2) ∨ (9 ≤ |(m₁ : ℤ) - (m₂ : ℤ)| ∧ δ_Q ≤ 3)) :
    δ_Q ≤ 2 + (2 / 9 : ℚ) * ((m₁ : ℚ) + (m₂ : ℚ) - 2 * (g_Q : ℚ)) := by
  rcases hcases with ⟨heq, hδ2⟩ | ⟨hgap, hδ3⟩
  · have hnonneg : (0 : ℚ) ≤ (m₁ : ℚ) + (m₂ : ℚ) - 2 * (g_Q : ℚ) := by
      have h1 : (g_Q : ℚ) ≤ (m₁ : ℚ) := by exact_mod_cast hm₁
      have h2 : (g_Q : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hm₂
      linarith
    linarith
  · have hsum_ge_9 : (9 : ℚ) ≤ (m₁ : ℚ) + (m₂ : ℚ) - 2 * (g_Q : ℚ) := by
      have hnat_9 : 9 + 2 * g_Q ≤ m₁ + m₂ := by
        rcases le_total (m₁ : ℤ) (m₂ : ℤ) with hle | hle
        · rw [abs_of_nonpos (by omega)] at hgap; omega
        · rw [abs_of_nonneg (by omega)] at hgap; omega
      have hq : ((9 + 2 * g_Q : ℕ) : ℚ) ≤ ((m₁ + m₂ : ℕ) : ℚ) := by exact_mod_cast hnat_9
      push_cast at hq
      linarith
    linarith

/-- **Global Wronskian Loss Inequality (Paper §3)):**
Summing local losses across unmarked points (`δ ≤ (2/9) M_unmarked`) and `l` marked points
(`δ ≤ 2l + (2/9)(M_marked - 2G)`), where total section order `M_unmarked + M_marked = 4 D₀` and
total loss `δ_total ≥ 4 D₀ - (3 D₀ + 6g - 6) = D₀ + 6 - 6g`, yields
`D₀ / 9 + 6 - 6g ≤ 2l - (4/9) G`. -/
theorem global_wronskian_loss_ineq_eight {D₀ g l G M_unmarked M_marked : ℕ} {δ_total : ℚ}
    (hdeg_sum : M_unmarked + M_marked = 4 * D₀)
    (hW_deg : (D₀ : ℚ) + 6 - 6 * (g : ℚ) ≤ δ_total)
    (hlocal_sum : δ_total ≤
      (2 / 9 : ℚ) * (M_unmarked : ℚ) +
        (2 * (l : ℚ) + (2 / 9 : ℚ) * ((M_marked : ℚ) - 2 * (G : ℚ)))) :
    (D₀ : ℚ) / 9 + 6 - 6 * (g : ℚ) ≤ 2 * (l : ℚ) - (4 / 9 : ℚ) * (G : ℚ) := by
  have hdeg_q : (M_unmarked : ℚ) + (M_marked : ℚ) = 4 * (D₀ : ℚ) := by exact_mod_cast hdeg_sum
  linarith

/-- Marked orbifold Euler characteristic `χ = 2g - 2 + l - G / 9` (Paper §3). -/
def curveChi (g l G : ℕ) : ℚ :=
  2 * (g : ℚ) - 2 + (l : ℚ) - (1 / 9 : ℚ) * (G : ℚ)

/-- **`2/9`-Integrality of `curveChi` (Paper §3):**
Whenever each of the `l` marked weights `g_i` belongs to `{1, 3}` (`gcd(9, |v_Q|) ∈ {1, 3}`),
`curveChi g l (∑ i, g_i)` is an integral multiple of `2 / 9`. -/
theorem curveChi_two_ninths_integral (g l : ℕ) (w : Fin l → ℕ)
    (hw : ∀ i : Fin l, w i = 1 ∨ w i = 3) :
    ∃ m : ℤ, curveChi g l (∑ i, w i) = (2 / 9 : ℚ) * (m : ℚ) := by
  have hpar : ∃ k : ℕ, ∑ i : Fin l, w i = l + 2 * k := by
    clear g
    induction l with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k', hk'⟩ := ih (fun i => w i.castSucc) (fun i => hw i.castSucc)
      rcases hw (Fin.last n) with h1 | h3
      · refine ⟨k', ?_⟩
        rw [Fin.sum_univ_castSucc, hk', h1]
        omega
      · refine ⟨k' + 1, ?_⟩
        rw [Fin.sum_univ_castSucc, hk', h3]
        omega
  obtain ⟨k, hk⟩ := hpar
  refine ⟨9 * (g : ℤ) - 9 + 4 * (l : ℤ) - (k : ℤ), ?_⟩
  unfold curveChi
  rw [hk]
  push_cast
  ring

/-- **Genus-Zero Mark Lower Bound (`l ≥ 5`):**
For `g = 0`, `D₀ ≥ 9`, `l ≤ G`, inequality `(8)` forces `5 ≤ l`. -/
theorem genus_zero_marks_at_least_five {D₀ l G : ℕ} (hD₀ : 9 ≤ D₀) (hlG : l ≤ G)
    (h8 : (D₀ : ℚ) / 9 + 6 - 6 * (0 : ℚ) ≤ 2 * (l : ℚ) - (4 / 9 : ℚ) * (G : ℚ)) :
    5 ≤ l := by
  have hD : (9 : ℚ) ≤ (D₀ : ℚ) := by exact_mod_cast hD₀
  have hG : (l : ℚ) ≤ (G : ℚ) := by exact_mod_cast hlG
  have hl_q : (9 / 2 : ℚ) ≤ (l : ℚ) := by linarith
  have hl_z : (9 : ℚ) ≤ 2 * (l : ℚ) := by linarith
  have hl_nat : 9 ≤ 2 * l := by exact_mod_cast hl_z
  omega

/-- **Genus-Zero Small-Case Bounds (`l = 5 → D₀ < 18` and `l = 6, G ≥ 8 → D₀ < 27`):** -/
theorem genus_zero_small_mark_degree_bounds {D₀ G : ℕ} :
    (5 ≤ G → (D₀ : ℚ) / 9 + 6 ≤ 2 * (5 : ℚ) - (4 / 9 : ℚ) * (G : ℚ) → D₀ ≤ 16) ∧
    (8 ≤ G → (D₀ : ℚ) / 9 + 6 ≤ 2 * (6 : ℚ) - (4 / 9 : ℚ) * (G : ℚ) → D₀ ≤ 22) := by
  constructor
  · intro hG h8
    have hGq : (5 : ℚ) ≤ (G : ℚ) := by exact_mod_cast hG
    have hDq : (D₀ : ℚ) ≤ 16 := by linarith
    exact_mod_cast hDq
  · intro hG h8
    have hGq : (8 : ℚ) ≤ (G : ℚ) := by exact_mod_cast hG
    have hDq : (D₀ : ℚ) ≤ 22 := by linarith
    exact_mod_cast hDq

/-- **Genus-Zero Characteristic Bound (`(8) ⟹ χ ≥ 10/3`)):**
For `g = 0` and `D₀ ≥ 9`, inequality `(8)` implies `curveChi 0 l G ≥ 10 / 3` whenever
`7 ≤ l` **or** `(l = 6 ∧ G = 6)`. -/
theorem curveChi_ge_ten_thirds_of_genus_zero {D₀ l G : ℕ} (hD₀ : 9 ≤ D₀)
    (h8 : (D₀ : ℚ) / 9 + 6 - 6 * (0 : ℚ) ≤ 2 * (l : ℚ) - (4 / 9 : ℚ) * (G : ℚ))
    (hcase : 7 ≤ l ∨ (l = 6 ∧ G = 6)) :
    (10 / 3 : ℚ) ≤ curveChi 0 l G := by
  unfold curveChi
  rcases hcase with hl7 | ⟨rfl, rfl⟩
  · have hD : (9 : ℚ) ≤ (D₀ : ℚ) := by exact_mod_cast hD₀
    have h4G_q : 4 * (G : ℚ) ≤ 18 * (l : ℚ) - 63 := by linarith
    have h4G_z : 4 * (G : ℤ) ≤ 18 * (l : ℤ) - 63 := by exact_mod_cast h4G_q
    by_cases hl_eq7 : l = 7
    · subst hl_eq7
      have hG15 : G ≤ 15 := by omega
      have hG15_q : (G : ℚ) ≤ 15 := by exact_mod_cast hG15
      linarith
    · have hl8 : 8 ≤ l := by omega
      have hl8_q : (8 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl8
      linarith
  · norm_num

/-- **Genus-One Characteristic Positivity (`(8) ⟹ l ≥ 1 ∧ χ ≥ 3/4 > 0`)):**
For `g = 1` and `D₀ ≥ 9`, inequality `(8)` unconditionally forces `1 ≤ l` and
`0 < curveChi 1 l G` (`in fact curveChi 1 l G ≥ 3 / 4`). -/
theorem curveChi_pos_of_genus_one {D₀ l G : ℕ} (hD₀ : 9 ≤ D₀)
    (h8 : (D₀ : ℚ) / 9 + 6 - 6 * (1 : ℚ) ≤ 2 * (l : ℚ) - (4 / 9 : ℚ) * (G : ℚ)) :
    1 ≤ l ∧ (3 / 4 : ℚ) ≤ curveChi 1 l G ∧ 0 < curveChi 1 l G := by
  have hD : (9 : ℚ) ≤ (D₀ : ℚ) := by exact_mod_cast hD₀
  have hG_nonneg : (0 : ℚ) ≤ (G : ℚ) := by positivity
  have hl_pos_q : (1 : ℚ) ≤ 2 * (l : ℚ) := by linarith
  have hl_pos_nat : 1 ≤ 2 * l := by exact_mod_cast hl_pos_q
  have hl1 : 1 ≤ l := by omega
  have hl1_q : (1 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl1
  unfold curveChi
  have hchi : (3 / 4 : ℚ) ≤ 2 * (1 : ℚ) - 2 + (l : ℚ) - (1 / 9 : ℚ) * (G : ℚ) := by linarith
  exact ⟨hl1, hchi, by linarith⟩

-- ============================================================================
-- PART 3: Generalized Power Diophantine Tuples — Both Nonnegative-`B_6` AND
-- Positive-Only-`B_6` Quadruple Impossibility & `(2, 3)` Bipartite Bound
-- (Paper §5)
-- ============================================================================

/-! ### Section 3A: `B_h` Power-Sidon Definitions (`NonnegBh` & `PosBh`) & Padding Monotonicity -/

/-- Nonnegative-base `B_h` property for `k`-th powers (`NonnegBh 6 k` is definitionally identical
to `FourVertex.B6 k`). -/
def NonnegBh (h k : ℕ) : Prop :=
  ∀ x y : Multiset ℕ, x.card = h → y.card = h →
    (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y

/-- Nonnegative-base `B_6` property (`FourVertex.B6`). -/
abbrev NonnegB6 (k : ℕ) : Prop := NonnegBh 6 k

/-- **Positive-only** `B_h` property for `k`-th powers: multiset uniqueness is assumed **only**
when all `h` bases on both sides are strictly positive (`0 < v`). -/
def PosBh (h k : ℕ) : Prop :=
  ∀ x y : Multiset ℕ, x.card = h → y.card = h →
    (∀ v ∈ x, 0 < v) → (∀ v ∈ y, 0 < v) →
    (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y

/-- Positive-only `B_6` property (Paper §5). -/
abbrev PosB6 (k : ℕ) : Prop := PosBh 6 k

/-- `u : ℤ` is a nonnegative integer `k`-th power (`∃ r : ℕ, (r : ℤ)^k = u`). -/
def Power (k : ℕ) (u : ℤ) : Prop :=
  ∃ r : ℕ, (r : ℤ) ^ k = u

theorem nonnegBh_implies_posBh {h k : ℕ} (hh : NonnegBh h k) : PosBh h k :=
  fun x y hx hy _ _ hsum => hh x y hx hy hsum

/-- **Positive-Base Padding Monotonicity (`PosBh h₂ k → PosBh h₁ k` for `h₁ ≤ h₂`):**
Padding both multisets with `h₂ - h₁` copies of `1 > 0` descends `PosBh h₂ k` to `PosBh h₁ k`
(in particular `PosB6 k → PosBh 3 k` and `PosBh 3 k → PosBh 2 k`). -/
theorem posBh_mono {h₁ h₂ k : ℕ} (hle : h₁ ≤ h₂) (hh : PosBh h₂ k) : PosBh h₁ k := by
  intro x y hx hy hx_pos hy_pos hsum
  let pad : Multiset ℕ := Multiset.replicate (h₂ - h₁) 1
  have hpad_card : pad.card = h₂ - h₁ := Multiset.card_replicate _ _
  have hpad_pos : ∀ v ∈ pad, 0 < v := by
    intro v hv
    rw [Multiset.eq_of_mem_replicate hv]
    exact Nat.one_pos
  have heq : x + pad = y + pad := by
    apply hh (x + pad) (y + pad)
    · rw [Multiset.card_add, hx, hpad_card]; omega
    · rw [Multiset.card_add, hy, hpad_card]; omega
    · intro v hv
      rcases Multiset.mem_add.mp hv with hvx | hvp
      · exact hx_pos v hvx
      · exact hpad_pos v hvp
    · intro v hv
      rcases Multiset.mem_add.mp hv with hvy | hvp
      · exact hy_pos v hvy
      · exact hpad_pos v hvp
    · rw [Multiset.map_add, Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hsum]
  exact add_right_cancel heq

/-- Zero exponent `k = 0` never satisfies `PosBh h 0` for `h ≥ 1`. -/
theorem not_posBh_zero {h : ℕ} (hh : 1 ≤ h) : ¬ PosBh h 0 := by
  intro h0
  let x : Multiset ℕ := Multiset.replicate h 1
  let y : Multiset ℕ := Multiset.replicate h 2
  have hxy : x = y := by
    apply h0 x y (Multiset.card_replicate h 1) (Multiset.card_replicate h 2)
    · intro v hv; rw [Multiset.eq_of_mem_replicate hv]; norm_num
    · intro v hv; rw [Multiset.eq_of_mem_replicate hv]; norm_num
    · simp [x, y]
  have hmem : (1 : ℕ) ∈ y := hxy ▸ Multiset.mem_replicate.mpr ⟨by omega, rfl⟩
  have h12 : (1 : ℕ) = 2 := Multiset.eq_of_mem_replicate hmem
  omega

/-! ### Section 3B: Complete 4-Vertex First- and Second-Moment Identities (Paper §5) -/

/-- Opposite-edge product `P₁ = (a*b + n)*(c*d + n)`. -/
def edgeProd1 (a b c d n : ℤ) : ℤ := (a * b + n) * (c * d + n)
/-- Opposite-edge product `P₂ = (a*c + n)*(b*d + n)`. -/
def edgeProd2 (a b c d n : ℤ) : ℤ := (a * c + n) * (b * d + n)
/-- Opposite-edge product `P₃ = (a*d + n)*(b*c + n)`. -/
def edgeProd3 (a b c d n : ℤ) : ℤ := (a * d + n) * (b * c + n)

/-- Opposite-edge sum `S₁ = (a*b + n) + (c*d + n)`. -/
def edgeSum1 (a b c d n : ℤ) : ℤ := (a * b + n) + (c * d + n)
/-- Opposite-edge sum `S₂ = (a*c + n) + (b*d + n)`. -/
def edgeSum2 (a b c d n : ℤ) : ℤ := (a * c + n) + (b * d + n)
/-- Opposite-edge sum `S₃ = (a*d + n) + (b*c + n)`. -/
def edgeSum3 (a b c d n : ℤ) : ℤ := (a * d + n) + (b * c + n)

/-- Common affine constant `C = a*b*c*d - n^2` (Paper §5). -/
def edgeConst (a b c d n : ℤ) : ℤ := a * b * c * d - n ^ 2

/-- Cyclic moment functional `u*v*(w+x) + w*x*(y+z) + y*z*(u+v)` (`FourVertex.cyclic`). -/
def cyclicMoment (u v w x y z : ℤ) : ℤ :=
  u * v * (w + x) + w * x * (y + z) + y * z * (u + v)

/-- Common linear relation `P_i = n * S_i + C` for all three opposite pairs (Paper §5). -/
theorem edgeProd_eq_linear_edgeSum (a b c d n : ℤ) :
    edgeProd1 a b c d n = n * edgeSum1 a b c d n + edgeConst a b c d n ∧
    edgeProd2 a b c d n = n * edgeSum2 a b c d n + edgeConst a b c d n ∧
    edgeProd3 a b c d n = n * edgeSum3 a b c d n + edgeConst a b c d n := by
  unfold edgeProd1 edgeProd2 edgeProd3 edgeSum1 edgeSum2 edgeSum3 edgeConst
  refine ⟨by ring, by ring, by ring⟩

/-- Factored pairwise differences of `S_i` and `P_i` (Paper §5). -/
theorem edgeSum_and_edgeProd_diffs (a b c d n : ℤ) :
    edgeSum1 a b c d n - edgeSum2 a b c d n = (a - d) * (b - c) ∧
    edgeSum2 a b c d n - edgeSum3 a b c d n = (a - b) * (c - d) ∧
    edgeSum1 a b c d n - edgeSum3 a b c d n = (a - c) * (b - d) ∧
    edgeProd2 a b c d n - edgeProd1 a b c d n = -n * (a - d) * (b - c) ∧
    edgeProd3 a b c d n - edgeProd1 a b c d n = -n * (a - c) * (b - d) ∧
    edgeProd3 a b c d n - edgeProd2 a b c d n = -n * (a - b) * (c - d) := by
  unfold edgeSum1 edgeSum2 edgeSum3 edgeProd1 edgeProd2 edgeProd3
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- **First-Moment Identity (`∑ P_i S_{i+1} = ∑ P_i S_{i-1}`, Paper §5):** -/
theorem four_vertex_first_moment_eq (a b c d n : ℤ) :
    edgeProd1 a b c d n * edgeSum2 a b c d n +
      edgeProd2 a b c d n * edgeSum3 a b c d n +
      edgeProd3 a b c d n * edgeSum1 a b c d n =
    edgeProd1 a b c d n * edgeSum3 a b c d n +
      edgeProd3 a b c d n * edgeSum2 a b c d n +
      edgeProd2 a b c d n * edgeSum1 a b c d n := by
  unfold edgeProd1 edgeProd2 edgeProd3 edgeSum1 edgeSum2 edgeSum3
  ring

/-- `cyclicMoment` form of the first-moment identity (`matching FourVertex.same_first`). -/
theorem same_first_cyclicMoment (a b c d n : ℤ) :
    cyclicMoment (a * b + n) (c * d + n) (a * c + n) (b * d + n) (a * d + n) (b * c + n) =
    cyclicMoment (a * b + n) (c * d + n) (a * d + n) (b * c + n) (a * c + n) (b * d + n) := by
  unfold cyclicMoment
  ring

/-- Quadratic squared-sum identity `n^2 * (u_i^2 + v_i^2) = P_i^2 - 2*a*b*c*d*P_i + C^2`
(Paper §5). -/
theorem edge_sq_sum_identity (a b c d n : ℤ) :
    n ^ 2 * ((a * b + n) ^ 2 + (c * d + n) ^ 2) =
      (edgeProd1 a b c d n) ^ 2 - 2 * a * b * c * d * edgeProd1 a b c d n +
        (edgeConst a b c d n) ^ 2 ∧
    n ^ 2 * ((a * c + n) ^ 2 + (b * d + n) ^ 2) =
      (edgeProd2 a b c d n) ^ 2 - 2 * a * b * c * d * edgeProd2 a b c d n +
        (edgeConst a b c d n) ^ 2 ∧
    n ^ 2 * ((a * d + n) ^ 2 + (b * c + n) ^ 2) =
      (edgeProd3 a b c d n) ^ 2 - 2 * a * b * c * d * edgeProd3 a b c d n +
        (edgeConst a b c d n) ^ 2 := by
  unfold edgeProd1 edgeProd2 edgeProd3 edgeConst
  refine ⟨by ring, by ring, by ring⟩

/-- **Second-Moment Alternating Vandermonde Identity (Paper §5) & `FourVertex.second_difference`):**
Proves **both**:
1. `n^2 * (M₂⁺ - M₂⁻) = 2 * a * b * c * d * (P₂ - P₁) * (P₃ - P₁) * (P₃ - P₂)`, and
2. `M₂⁺ - M₂⁻ = -2 * n * a * b * c * d * (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d)`. -/
theorem four_vertex_second_moment_vandermonde (a b c d n : ℤ) :
    n ^ 2 *
        (cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * c + n) ^ 2) ((b * d + n) ^ 2)
            ((a * d + n) ^ 2) ((b * c + n) ^ 2) -
          cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * d + n) ^ 2) ((b * c + n) ^ 2)
            ((a * c + n) ^ 2) ((b * d + n) ^ 2)) =
      2 * a * b * c * d *
        (edgeProd2 a b c d n - edgeProd1 a b c d n) *
        (edgeProd3 a b c d n - edgeProd1 a b c d n) *
        (edgeProd3 a b c d n - edgeProd2 a b c d n) ∧
    cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * c + n) ^ 2) ((b * d + n) ^ 2)
        ((a * d + n) ^ 2) ((b * c + n) ^ 2) -
      cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * d + n) ^ 2) ((b * c + n) ^ 2)
        ((a * c + n) ^ 2) ((b * d + n) ^ 2) =
      -2 * n * a * b * c * d * (a - b) * (a - c) * (a - d) * (b - c) * (b - d) * (c - d) := by
  unfold cyclicMoment edgeProd1 edgeProd2 edgeProd3
  refine ⟨by ring, by ring⟩

/-- Nonvanishing of the alternating Vandermonde expression `2 * a * b * c * d * (P₂ - P₁) * (P₃ - P₁) * (P₃ - P₂) ≠ 0`
whenever `n ≠ 0` and `0 < a < b < c < d`. -/
theorem four_vertex_vandermonde_ne_zero {a b c d n : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) :
    2 * a * b * c * d *
      (edgeProd2 a b c d n - edgeProd1 a b c d n) *
      (edgeProd3 a b c d n - edgeProd1 a b c d n) *
      (edgeProd3 a b c d n - edgeProd2 a b c d n) ≠ 0 := by
  obtain ⟨_, _, _, hd21, hd31, hd32⟩ := edgeSum_and_edgeProd_diffs a b c d n
  rw [hd21, hd31, hd32]
  repeat' first | apply mul_ne_zero | omega

/-! ### Section 3C: Unique Possible Zero & Both Positive-Only-`B_6` AND Nonnegative-`B_6` Theorems -/

/-- **Unique Possible Zero Lemma (Paper §5):**
If `1 ≤ k`, `0 < a < b < c < d`, and all six shifted products are nonnegative `k`-th powers, then
`0 ≤ a * b + n` and the remaining five shifted products `c*d + n, a*c + n, b*d + n, a*d + n, b*c + n`
are all **strictly positive** (`so only a*b + n can possibly vanish`). -/
theorem unique_possible_zero_ab_add_n {k : ℕ} {a b c d n : ℤ}
    (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : Power k (a * b + n)) :
    0 ≤ a * b + n ∧
    0 < c * d + n ∧ 0 < a * c + n ∧ 0 < b * d + n ∧ 0 < a * d + n ∧ 0 < b * c + n := by
  obtain ⟨U, hU⟩ := h1
  have hab_nonneg : 0 ≤ a * b + n := by
    rw [← hU]; positivity
  have hb_pos : 0 < b := ha.trans hab
  have hac : a * b < a * c := mul_lt_mul_of_pos_left hbc ha
  have had : a * b < a * d := mul_lt_mul_of_pos_left (hbc.trans hcd) ha
  have hbc_p : a * b < b * c := by
    calc
      a * b < b * b := mul_lt_mul_of_pos_right hab hb_pos
      _ < b * c := mul_lt_mul_of_pos_left hbc hb_pos
  have hbd_p : a * b < b * d := hbc_p.trans (mul_lt_mul_of_pos_left hcd hb_pos)
  have hcd_p : a * b < c * d := had.trans (mul_lt_mul_of_pos_right (hab.trans hbc) (hb_pos.trans (hbc.trans hcd)))
  refine ⟨hab_nonneg, by omega, by omega, by omega, by omega, by omega⟩

private theorem nat_base_pos_of_pow_pos {k r : ℕ} (hk : 1 ≤ k) (hpos : 0 < (r : ℤ) ^ k) :
    0 < r := by
  by_contra hr0
  have hr : r = 0 := by omega
  subst hr
  simp [zero_pow (by omega : k ≠ 0)] at hpos

/-- **Strengthened Positive-Only `B_6` Quadruple Impossibility (Paper §5):**
For **any** exponent `k` whose **positive** `k`-th powers form a `B_6` sequence (`PosB6 k`), no
four positive integers `0 < a < b < c < d` can make all six shifted products `x * y + n` (`n ≠ 0`)
nonnegative `k`-th powers (`handling the unique possible zero a*b + n = 0 via PosB6 → PosBh 3`). -/
theorem no_four_of_posB6 {k : ℕ} (hB6 : PosB6 k) {a b c d n : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : Power k (a * b + n)) (h2 : Power k (c * d + n))
    (h3 : Power k (a * c + n)) (h4 : Power k (b * d + n))
    (h5 : Power k (a * d + n)) (h6 : Power k (b * c + n)) : False := by
  by_cases hk0 : k = 0
  · subst hk0
    exact not_posBh_zero (by norm_num : 1 ≤ 6) hB6
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨_, hcd_pos, hac_pos, hbd_pos, had_pos, hbc_pos⟩ :=
      unique_possible_zero_ab_add_n ha hab hbc hcd h1
    obtain ⟨U, hU⟩ := h1
    obtain ⟨V, hV⟩ := h2
    obtain ⟨W, hW⟩ := h3
    obtain ⟨X, hX⟩ := h4
    obtain ⟨Y, hY⟩ := h5
    obtain ⟨Z, hZ⟩ := h6
    have hVp : 0 < V := nat_base_pos_of_pow_pos hk1 (hV.symm ▸ hcd_pos)
    have hWp : 0 < W := nat_base_pos_of_pow_pos hk1 (hW.symm ▸ hac_pos)
    have hXp : 0 < X := nat_base_pos_of_pow_pos hk1 (hX.symm ▸ hbd_pos)
    have hYp : 0 < Y := nat_base_pos_of_pow_pos hk1 (hY.symm ▸ had_pos)
    have hZp : 0 < Z := nat_base_pos_of_pow_pos hk1 (hZ.symm ▸ hbc_pos)
    have hfirst := same_first_cyclicMoment a b c d n
    have hsecond_eq :
        cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * c + n) ^ 2) ((b * d + n) ^ 2)
          ((a * d + n) ^ 2) ((b * c + n) ^ 2) =
        cyclicMoment ((a * b + n) ^ 2) ((c * d + n) ^ 2) ((a * d + n) ^ 2) ((b * c + n) ^ 2)
          ((a * c + n) ^ 2) ((b * d + n) ^ 2) := by
      by_cases hU0 : U = 0
      · -- Unique zero case `a * b + n = 0`: descend `PosB6 k → PosBh 3 k` via padding!
        have hab0 : a * b + n = 0 := by
          rw [← hU, hU0]
          simp [zero_pow (by omega : k ≠ 0)]
        have hB3 : PosBh 3 k := posBh_mono (by norm_num : 3 ≤ 6) hB6
        let L₃ : Multiset ℕ := {W * X * Y, W * X * Z, Y * Z * V}
        let R₃ : Multiset ℕ := {Y * Z * W, Y * Z * X, W * X * V}
        have hL₃_R₃ : L₃ = R₃ := by
          apply hB3 L₃ R₃ (by simp [L₃]) (by simp [R₃])
          · intro m hm
            simp only [L₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> positivity
          · intro m hm
            simp only [R₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl <;> positivity
          · simp only [L₃, R₃, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
              Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow]
            rw [hV, hW, hX, hY, hZ]
            unfold cyclicMoment at hfirst
            rw [hab0] at hfirst
            linear_combination hfirst
        have he := congrArg (fun s : Multiset ℕ => (s.map (fun i : ℕ => ((i : ℤ) ^ k) ^ 2)).sum) hL₃_R₃
        simp only [L₃, R₃, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow] at he
        rw [hV, hW, hX, hY, hZ] at he
        unfold cyclicMoment
        rw [hab0]
        linear_combination he
      · -- Strictly positive case `0 < U`: apply `PosB6 k` directly on all 6 terms!
        have hUp : 0 < U := by omega
        let L₆ : Multiset ℕ := {U * V * W, U * V * X, W * X * Y, W * X * Z, Y * Z * U, Y * Z * V}
        let R₆ : Multiset ℕ := {U * V * Y, U * V * Z, Y * Z * W, Y * Z * X, W * X * U, W * X * V}
        have hL₆_R₆ : L₆ = R₆ := by
          apply hB6 L₆ R₆ (by simp [L₆]) (by simp [R₆])
          · intro m hm
            simp only [L₆, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
          · intro m hm
            simp only [R₆, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> positivity
          · simp only [L₆, R₆, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
              Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow]
            rw [hU, hV, hW, hX, hY, hZ]
            unfold cyclicMoment at hfirst
            linear_combination hfirst
        have he := congrArg (fun s : Multiset ℕ => (s.map (fun i : ℕ => ((i : ℤ) ^ k) ^ 2)).sum) hL₆_R₆
        simp only [L₆, R₆, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow] at he
        rw [hU, hV, hW, hX, hY, hZ] at he
        unfold cyclicMoment
        linear_combination he
    obtain ⟨hvand_eq, _⟩ := four_vertex_second_moment_vandermonde a b c d n
    rw [hsecond_eq, sub_self, mul_zero] at hvand_eq
    exact four_vertex_vandermonde_ne_zero hn ha hab hbc hcd hvand_eq.symm

/-- **Nonnegative-`B_6` Quadruple Impossibility (`matching FourVertex.no_four`):** -/
theorem no_four_of_nonnegB6 {k : ℕ} (hB6 : NonnegB6 k) {a b c d n : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (h1 : Power k (a * b + n)) (h2 : Power k (c * d + n))
    (h3 : Power k (a * c + n)) (h4 : Power k (b * d + n))
    (h5 : Power k (a * d + n)) (h6 : Power k (b * c + n)) : False :=
  no_four_of_posB6 (nonnegBh_implies_posBh hB6) hn ha hab hbc hcd h1 h2 h3 h4 h5 h6

private theorem extract_four_strict_from_finset {S : Finset ℕ} (hcard : 4 ≤ S.card) :
    ∃ a b c d : ℕ, a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ a < b ∧ b < c ∧ c < d := by
  have h0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' h0
  have haS : a ∈ S := Finset.min'_mem S h0
  let S₁ := S.erase a
  have hc1 : 3 ≤ S₁.card := by rw [Finset.card_erase_of_mem haS]; omega
  have h1 : S₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := S₁.min' h1
  have hbS₁ : b ∈ S₁ := Finset.min'_mem S₁ h1
  have hbS : b ∈ S := Finset.mem_of_mem_erase hbS₁
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hbS) (Finset.ne_of_mem_erase hbS₁).symm
  let S₂ := S₁.erase b
  have hc2 : 2 ≤ S₂.card := by rw [Finset.card_erase_of_mem hbS₁]; omega
  have h2 : S₂.Nonempty := Finset.card_pos.mp (by omega)
  let c := S₂.min' h2
  have hcS₂ : c ∈ S₂ := Finset.min'_mem S₂ h2
  have hcS₁ : c ∈ S₁ := Finset.mem_of_mem_erase hcS₂
  have hcS : c ∈ S := Finset.mem_of_mem_erase hcS₁
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le S₁ c hcS₁) (Finset.ne_of_mem_erase hcS₂).symm
  let S₃ := S₂.erase c
  have hc3 : 1 ≤ S₃.card := by rw [Finset.card_erase_of_mem hcS₂]; omega
  have h3 : S₃.Nonempty := Finset.card_pos.mp (by omega)
  let d := S₃.min' h3
  have hdS₃ : d ∈ S₃ := Finset.min'_mem S₃ h3
  have hdS₂ : d ∈ S₂ := Finset.mem_of_mem_erase hdS₃
  have hdS : d ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hdS₂)
  have hcd : c < d := lt_of_le_of_ne (Finset.min'_le S₂ d hdS₂) (Finset.ne_of_mem_erase hdS₃).symm
  exact ⟨a, b, c, d, haS, hbS, hcS, hdS, hab, hbc, hcd⟩

/-- **Generalized Diophantine Tuple Size Bound (`PosB6 k ⟹ S.card ≤ 3`, Paper §5):**
For any nonzero shift `n : ℤ` and any finite set `S : Finset ℕ` of positive integers whose distinct
pairs satisfy `Power k (a * b + n)`, `PosB6 k` implies `S.card ≤ 3`. -/
theorem diophantine_tuple_card_le_three_of_posB6 {k : ℕ} (hB6 : PosB6 k) {n : ℤ} (hn : n ≠ 0)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Power k ((x : ℤ) * (y : ℤ) + n)) :
    S.card ≤ 3 := by
  by_contra hlt
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hbc, hcd⟩ :=
    extract_four_strict_from_finset (by omega : 4 ≤ S.card)
  exact no_four_of_posB6 hB6 hn
    (by exact_mod_cast hpos a ha)
    (by exact_mod_cast hab)
    (by exact_mod_cast hbc)
    (by exact_mod_cast hcd)
    (hpair a ha b hb (by omega))
    (hpair c hc d hd (by omega))
    (hpair a ha c hc (by omega))
    (hpair b hb d hd (by omega))
    (hpair a ha d hd (by omega))
    (hpair b hb c hc (by omega))

/-! ### Section 3D: `(2, 3)` Bipartite Row-of-Ones Impossibility & Cardinality Bound (Paper §5) -/

/-- **Row-of-Ones Determinant Identity (Paper §5):**
For `U_i = a * c_i + n` and `V_i = b * c_i + n`, `det3 1 1 1 U₁ U₂ U₃ V₁ V₂ V₃ = 0`, giving
`U₁ * V₂ + U₂ * V₃ + U₃ * V₁ = U₁ * V₃ + U₃ * V₂ + U₂ * V₁`. -/
theorem bipartite_row_of_ones_identity (a b c₁ c₂ c₃ n : ℤ) :
    let U₁ := a * c₁ + n
    let U₂ := a * c₂ + n
    let U₃ := a * c₃ + n
    let V₁ := b * c₁ + n
    let V₂ := b * c₂ + n
    let V₃ := b * c₃ + n
    det3 1 1 1 U₁ U₂ U₃ V₁ V₂ V₃ = 0 ∧
    U₁ * V₂ + U₂ * V₃ + U₃ * V₁ = U₁ * V₃ + U₃ * V₂ + U₂ * V₁ ∧
    U₁ * V₂ - U₂ * V₁ = n * (a - b) * (c₁ - c₂) ∧
    U₂ * V₃ - U₃ * V₂ = n * (a - b) * (c₂ - c₃) := by
  dsimp only
  unfold det3
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- **Two-Against-Three Bipartite Impossibility (`PosBh 3 k`, Paper §5):**
Under `PosBh 3 k` (`and hence under PosB6 k`), no two positive integers `0 < a < b` can work
against three positive integers `0 < c₁ < c₂ < c₃` (`n ≠ 0`) with all six `a*c_i + n`, `b*c_i + n`
nonnegative `k`-th powers (`handling the unique possible zero a*c₁ + n = 0 via PosBh 3 → PosBh 2`). -/
theorem no_two_against_three_of_posB3 {k : ℕ} (hB3 : PosBh 3 k) {a b c₁ c₂ c₃ n : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂₃ : c₂ < c₃)
    (hu₁ : Power k (a * c₁ + n)) (hu₂ : Power k (a * c₂ + n)) (hu₃ : Power k (a * c₃ + n))
    (hv₁ : Power k (b * c₁ + n)) (hv₂ : Power k (b * c₂ + n)) (hv₃ : Power k (b * c₃ + n)) :
    False := by
  by_cases hk0 : k = 0
  · subst hk0
    exact not_posBh_zero (by norm_num : 1 ≤ 3) hB3
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨u₁, hU₁⟩ := hu₁
    obtain ⟨u₂, hU₂⟩ := hu₂
    obtain ⟨u₃, hU₃⟩ := hu₃
    obtain ⟨v₁, hV₁⟩ := hv₁
    obtain ⟨v₂, hV₂⟩ := hv₂
    obtain ⟨v₃, hV₃⟩ := hv₃
    set U₁ : ℤ := a * c₁ + n
    set U₂ : ℤ := a * c₂ + n
    set U₃ : ℤ := a * c₃ + n
    set V₁ : ℤ := b * c₁ + n
    set V₂ : ℤ := b * c₂ + n
    set V₃ : ℤ := b * c₃ + n
    have hU₁_nonneg : 0 ≤ U₁ := by rw [← hU₁]; positivity
    have hb_pos : 0 < b := ha.trans hab
    have hU₁_lt_U₂ : U₁ < U₂ := by
      dsimp [U₁, U₂]; have := mul_lt_mul_of_pos_left hc₁₂ ha; omega
    have hU₂_lt_U₃ : U₂ < U₃ := by
      dsimp [U₂, U₃]; have := mul_lt_mul_of_pos_left hc₂₃ ha; omega
    have hU₁_lt_V₁ : U₁ < V₁ := by
      dsimp [U₁, V₁]; have := mul_lt_mul_of_pos_right hab hc₁; omega
    have hV₁_lt_V₂ : V₁ < V₂ := by
      dsimp [V₁, V₂]; have := mul_lt_mul_of_pos_left hc₁₂ hb_pos; omega
    have hV₂_lt_V₃ : V₂ < V₃ := by
      dsimp [V₂, V₃]; have := mul_lt_mul_of_pos_left hc₂₃ hb_pos; omega
    have hu₂_pos : 0 < u₂ := nat_base_pos_of_pow_pos hk1 (hU₂.symm ▸ by omega)
    have hu₃_pos : 0 < u₃ := nat_base_pos_of_pow_pos hk1 (hU₃.symm ▸ by omega)
    have hv₁_pos : 0 < v₁ := nat_base_pos_of_pow_pos hk1 (hV₁.symm ▸ by omega)
    have hv₂_pos : 0 < v₂ := nat_base_pos_of_pow_pos hk1 (hV₂.symm ▸ by omega)
    have hv₃_pos : 0 < v₃ := nat_base_pos_of_pow_pos hk1 (hV₃.symm ▸ by omega)
    obtain ⟨_, hrow, hdiff12, hdiff23⟩ := bipartite_row_of_ones_identity a b c₁ c₂ c₃ n
    by_cases hu₁0 : u₁ = 0
    · -- Unique zero case `U₁ = 0`: descend `PosBh 3 k → PosBh 2 k` via padding!
      have hU₁_zero : U₁ = 0 := by
        rw [← hU₁, hu₁0]
        simp [zero_pow (by omega : k ≠ 0)]
      have hB2 : PosBh 2 k := posBh_mono (by norm_num : 2 ≤ 3) hB3
      let L₂ : Multiset ℕ := {u₂ * v₃, u₃ * v₁}
      let R₂ : Multiset ℕ := {u₃ * v₂, u₂ * v₁}
      have hL₂_R₂ : L₂ = R₂ := by
        apply hB2 L₂ R₂ (by simp [L₂]) (by simp [R₂])
        · intro m hm
          simp only [L₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> positivity
        · intro m hm
          simp only [R₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with rfl | rfl <;> positivity
        · simp only [L₂, R₂, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow]
          rw [hU₂, hU₃, hV₁, hV₂, hV₃]
          change U₂ * V₃ + U₃ * V₁ = U₃ * V₂ + U₂ * V₁
          change U₁ * V₂ + U₂ * V₃ + U₃ * V₁ = U₁ * V₃ + U₃ * V₂ + U₂ * V₁ at hrow
          rw [hU₁_zero] at hrow
          linarith
      have hmem : u₂ * v₃ ∈ R₂ := hL₂_R₂ ▸ Multiset.mem_cons_self _ _
      simp only [R₂, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with heq1 | heq2
      · have hpow := congrArg (fun m : ℕ => (m : ℤ) ^ k) heq1
        simp only [Nat.cast_mul, mul_pow] at hpow
        rw [hU₂, hU₃, hV₂, hV₃] at hpow
        change U₂ * V₃ = U₃ * V₂ at hpow
        have hnz : n * (a - b) * (c₂ - c₃) ≠ 0 := by
          repeat' first | apply mul_ne_zero | omega
        exact hnz (by linarith [hdiff23, hpow])
      · have hv31 : v₃ = v₁ := Nat.eq_of_mul_eq_mul_left hu₂_pos heq2
        have hV31 : V₃ = V₁ := by rw [← hV₃, ← hV₁, hv31]
        omega
    · -- Strictly positive case `0 < u₁`: apply `PosBh 3 k` directly!
      have hu₁_pos : 0 < u₁ := by omega
      have hU₁_pos : 0 < U₁ := by rw [← hU₁]; positivity
      let L₃ : Multiset ℕ := {u₁ * v₂, u₂ * v₃, u₃ * v₁}
      let R₃ : Multiset ℕ := {u₁ * v₃, u₃ * v₂, u₂ * v₁}
      have hL₃_R₃ : L₃ = R₃ := by
        apply hB3 L₃ R₃ (by simp [L₃]) (by simp [R₃])
        · intro m hm
          simp only [L₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> positivity
        · intro m hm
          simp only [R₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl <;> positivity
        · simp only [L₃, R₃, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
            Multiset.sum_cons, Multiset.sum_singleton, Nat.cast_mul, mul_pow]
          rw [hU₁, hU₂, hU₃, hV₁, hV₂, hV₃]
          change U₁ * V₂ + (U₂ * V₃ + U₃ * V₁) = U₁ * V₃ + (U₃ * V₂ + U₂ * V₁)
          change U₁ * V₂ + U₂ * V₃ + U₃ * V₁ = U₁ * V₃ + U₃ * V₂ + U₂ * V₁ at hrow
          linarith [hrow]
      have hmem : u₁ * v₂ ∈ R₃ := hL₃_R₃ ▸ Multiset.mem_cons_self _ _
      simp only [R₃, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
      rcases hmem with heq1 | heq2 | heq3
      · have hv23 : v₂ = v₃ := Nat.eq_of_mul_eq_mul_left hu₁_pos heq1
        have hV23 : V₂ = V₃ := by rw [← hV₂, ← hV₃, hv23]
        omega
      · have hu13 : u₁ = u₃ := Nat.eq_of_mul_eq_mul_right hv₂_pos heq2
        have hU13 : U₁ = U₃ := by rw [← hU₁, ← hU₃, hu13]
        omega
      · have hpow := congrArg (fun m : ℕ => (m : ℤ) ^ k) heq3
        simp only [Nat.cast_mul, mul_pow] at hpow
        rw [hU₁, hU₂, hV₁, hV₂] at hpow
        change U₁ * V₂ = U₂ * V₁ at hpow
        have hnz : n * (a - b) * (c₁ - c₂) ≠ 0 := by
          repeat' first | apply mul_ne_zero | omega
        exact hnz (by linarith [hdiff12, hpow])

/-- Corollary of `no_two_against_three_of_posB3` under `PosB6 k`. -/
theorem no_two_against_three_of_posB6 {k : ℕ} (hB6 : PosB6 k) {a b c₁ c₂ c₃ n : ℤ}
    (hn : n ≠ 0) (ha : 0 < a) (hab : a < b)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂₃ : c₂ < c₃)
    (hu₁ : Power k (a * c₁ + n)) (hu₂ : Power k (a * c₂ + n)) (hu₃ : Power k (a * c₃ + n))
    (hv₁ : Power k (b * c₁ + n)) (hv₂ : Power k (b * c₂ + n)) (hv₃ : Power k (b * c₃ + n)) :
    False :=
  no_two_against_three_of_posB3 (posBh_mono (by norm_num : 3 ≤ 6) hB6)
    hn ha hab hc₁ hc₁₂ hc₂₃ hu₁ hu₂ hu₃ hv₁ hv₂ hv₃

private theorem extract_two_strict_from_finset {A : Finset ℕ} (hcard : 2 ≤ A.card) :
    ∃ a b : ℕ, a ∈ A ∧ b ∈ A ∧ a < b := by
  have h0 : A.Nonempty := Finset.card_pos.mp (by omega)
  let a := A.min' h0
  have haA : a ∈ A := Finset.min'_mem A h0
  let A₁ := A.erase a
  have hc1 : 1 ≤ A₁.card := by rw [Finset.card_erase_of_mem haA]; omega
  have h1 : A₁.Nonempty := Finset.card_pos.mp (by omega)
  let b := A₁.min' h1
  have hbA₁ : b ∈ A₁ := Finset.min'_mem A₁ h1
  have hbA : b ∈ A := Finset.mem_of_mem_erase hbA₁
  exact ⟨a, b, haA, hbA, lt_of_le_of_ne (Finset.min'_le A b hbA) (Finset.ne_of_mem_erase hbA₁).symm⟩

private theorem extract_three_strict_from_finset {B : Finset ℕ} (hcard : 3 ≤ B.card) :
    ∃ c₁ c₂ c₃ : ℕ, c₁ ∈ B ∧ c₂ ∈ B ∧ c₃ ∈ B ∧ c₁ < c₂ ∧ c₂ < c₃ := by
  have h0 : B.Nonempty := Finset.card_pos.mp (by omega)
  let c₁ := B.min' h0
  have hc₁B : c₁ ∈ B := Finset.min'_mem B h0
  let B₁ := B.erase c₁
  have hk1 : 2 ≤ B₁.card := by rw [Finset.card_erase_of_mem hc₁B]; omega
  obtain ⟨c₂, c₃, hc₂B₁, hc₃B₁, hc₂₃⟩ := extract_two_strict_from_finset hk1
  have hc₂B : c₂ ∈ B := Finset.mem_of_mem_erase hc₂B₁
  have hc₃B : c₃ ∈ B := Finset.mem_of_mem_erase hc₃B₁
  have hc₁₂ : c₁ < c₂ :=
    lt_of_le_of_ne (Finset.min'_le B c₂ hc₂B) (Finset.ne_of_mem_erase hc₂B₁).symm
  exact ⟨c₁, c₂, c₃, hc₁B, hc₂B, hc₃B, hc₁₂, hc₂₃⟩

/-- **Bipartite Diophantine Tuple Cardinality Bound (Paper §5):**
Under `PosBh 3 k` (`and hence under PosB6 k`), if `A, B : Finset ℕ` are sets of positive integers
both of size `≥ 2` such that `a * b + n` (`n ≠ 0`) is a nonnegative `k`-th power for all
`a ∈ A, b ∈ B`, then `A.card = 2 ∧ B.card = 2` (`each side has size at most 2`). -/
theorem bipartite_diophantine_card_eq_two_of_posB3 {k : ℕ} (hB3 : PosBh 3 k) {n : ℤ} (hn : n ≠ 0)
    (A B : Finset ℕ) (hA_pos : ∀ x ∈ A, 0 < x) (hB_pos : ∀ y ∈ B, 0 < y)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, Power k ((a : ℤ) * (b : ℤ) + n)) :
    A.card = 2 ∧ B.card = 2 := by
  have hB_le : B.card ≤ 2 := by
    by_contra hB_gt
    obtain ⟨a, b, haA, hbA, hab⟩ := extract_two_strict_from_finset hA2
    obtain ⟨c₁, c₂, c₃, hc₁B, hc₂B, hc₃B, hc₁₂, hc₂₃⟩ :=
      extract_three_strict_from_finset (by omega : 3 ≤ B.card)
    exact no_two_against_three_of_posB3 hB3 hn
      (by exact_mod_cast hA_pos a haA) (by exact_mod_cast hab)
      (by exact_mod_cast hB_pos c₁ hc₁B) (by exact_mod_cast hc₁₂) (by exact_mod_cast hc₂₃)
      (hcross a haA c₁ hc₁B) (hcross a haA c₂ hc₂B) (hcross a haA c₃ hc₃B)
      (hcross b hbA c₁ hc₁B) (hcross b hbA c₂ hc₂B) (hcross b hbA c₃ hc₃B)
  have hA_le : A.card ≤ 2 := by
    by_contra hA_gt
    obtain ⟨b₁, b₂, hb₁B, hb₂B, hb₁₂⟩ := extract_two_strict_from_finset hB2
    obtain ⟨a₁, a₂, a₃, ha₁A, ha₂A, ha₃A, ha₁₂, ha₂₃⟩ :=
      extract_three_strict_from_finset (by omega : 3 ≤ A.card)
    have hswap : ∀ x ∈ B, ∀ y ∈ A, Power k ((x : ℤ) * (y : ℤ) + n) := by
      intro x hx y hy
      rw [mul_comm]
      exact hcross y hy x hx
    exact no_two_against_three_of_posB3 hB3 hn
      (by exact_mod_cast hB_pos b₁ hb₁B) (by exact_mod_cast hb₁₂)
      (by exact_mod_cast hA_pos a₁ ha₁A) (by exact_mod_cast ha₁₂) (by exact_mod_cast ha₂₃)
      (hswap b₁ hb₁B a₁ ha₁A) (hswap b₁ hb₁B a₂ ha₂A) (hswap b₁ hb₁B a₃ ha₃A)
      (hswap b₂ hb₂B a₁ ha₁A) (hswap b₂ hb₂B a₂ ha₂A) (hswap b₂ hb₂B a₃ ha₃A)
  exact ⟨by omega, by omega⟩

end RationalInjectionsAndTuples

end

-- ============================================================================
-- Exhaustive Axiom Audit (`#print axioms` on Every Public Declaration)
-- ============================================================================

#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.normalizedLogDiscriminant
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.cost
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.charge
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.tupleHeight
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.radical
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.ratioField
#print axioms RationalInjectionsAndTuples.OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp

#print axioms RationalInjectionsAndTuples.diagPoly9
#print axioms RationalInjectionsAndTuples.diagPoly9_rescale_eq
#print axioms RationalInjectionsAndTuples.diagPoly9_injective_iff_of_pow9_mul
#print axioms RationalInjectionsAndTuples.rat_pow9_injective
#print axioms RationalInjectionsAndTuples.diagPoly9_collision_diffs_ne_zero
#print axioms RationalInjectionsAndTuples.clear_denominators_rat_pair
#print axioms RationalInjectionsAndTuples.twistFreeTuple
#print axioms RationalInjectionsAndTuples.extract_twistFree_collision_data
#print axioms RationalInjectionsAndTuples.twistFreeTuple_natAbs_gcd_eq_one
#print axioms RationalInjectionsAndTuples.twistFreeTuple_finset_gcd_eq_one
#print axioms RationalInjectionsAndTuples.intRad
#print axioms RationalInjectionsAndTuples.radSplitU
#print axioms RationalInjectionsAndTuples.radSplitV
#print axioms RationalInjectionsAndTuples.twist_radical_uv_decomposition
#print axioms RationalInjectionsAndTuples.intRad_pow9_le_t0_pow8_mul_nat
#print axioms RationalInjectionsAndTuples.intRad_pow9_le_t0_pow8_mul_real
#print axioms RationalInjectionsAndTuples.log_intRad_slack_le_log_t0
#print axioms RationalInjectionsAndTuples.intRad_rpow_mul_inv_sqrt_le_t0_rpow
#print axioms RationalInjectionsAndTuples.finrank_rat_rat
#print axioms RationalInjectionsAndTuples.normalizedLogDiscriminant_rat
#print axioms RationalInjectionsAndTuples.cost_rat
#print axioms RationalInjectionsAndTuples.ramificationIdx_rat_self
#print axioms RationalInjectionsAndTuples.charge_rat_rat
#print axioms RationalInjectionsAndTuples.finrank_ratioField_rat_le_one
#print axioms RationalInjectionsAndTuples.tupleHeight_intCast_of_gcd_eq_one
#print axioms RationalInjectionsAndTuples.prime_absNorm_heightOne_rat
#print axioms RationalInjectionsAndTuples.absNorm_heightOne_rat_injective
#print axioms RationalInjectionsAndTuples.valuation_rat_intCast_eq_one_iff
#print axioms RationalInjectionsAndTuples.radical_intCast_support_dvd_prod
#print axioms RationalInjectionsAndTuples.log_twistFree_height_lower_bound
#print axioms RationalInjectionsAndTuples.sharpHigherAbc_twistFree_offLocus_bound
#print axioms RationalInjectionsAndTuples.sharpHigherAbc_diagPoly9_collision_offLocus

#print axioms RationalInjectionsAndTuples.det3
#print axioms RationalInjectionsAndTuples.wronskian3
#print axioms RationalInjectionsAndTuples.polyWronskian3
#print axioms RationalInjectionsAndTuples.polyWronskian3_sub_C_mul_col1
#print axioms RationalInjectionsAndTuples.X_pow_sub_one_dvd_derivative
#print axioms RationalInjectionsAndTuples.X_pow_two_mul_sub_two_dvd_polyWronskian3_of_shifted
#print axioms RationalInjectionsAndTuples.polyWronskian3_equal_order_cancellation_field
#print axioms RationalInjectionsAndTuples.polyWronskian3_equal_order_cancellation_rat
#print axioms RationalInjectionsAndTuples.polyWronskian3_equal_order_sharpness_rat
#print axioms RationalInjectionsAndTuples.mod9_distinct_orders_gap_ge_nine
#print axioms RationalInjectionsAndTuples.universal_marked_local_loss_bound
#print axioms RationalInjectionsAndTuples.global_wronskian_loss_ineq_eight
#print axioms RationalInjectionsAndTuples.curveChi
#print axioms RationalInjectionsAndTuples.curveChi_two_ninths_integral
#print axioms RationalInjectionsAndTuples.genus_zero_marks_at_least_five
#print axioms RationalInjectionsAndTuples.genus_zero_small_mark_degree_bounds
#print axioms RationalInjectionsAndTuples.curveChi_ge_ten_thirds_of_genus_zero
#print axioms RationalInjectionsAndTuples.curveChi_pos_of_genus_one

#print axioms RationalInjectionsAndTuples.NonnegBh
#print axioms RationalInjectionsAndTuples.NonnegB6
#print axioms RationalInjectionsAndTuples.PosBh
#print axioms RationalInjectionsAndTuples.PosB6
#print axioms RationalInjectionsAndTuples.Power
#print axioms RationalInjectionsAndTuples.nonnegBh_implies_posBh
#print axioms RationalInjectionsAndTuples.posBh_mono
#print axioms RationalInjectionsAndTuples.not_posBh_zero
#print axioms RationalInjectionsAndTuples.edgeProd1
#print axioms RationalInjectionsAndTuples.edgeProd2
#print axioms RationalInjectionsAndTuples.edgeProd3
#print axioms RationalInjectionsAndTuples.edgeSum1
#print axioms RationalInjectionsAndTuples.edgeSum2
#print axioms RationalInjectionsAndTuples.edgeSum3
#print axioms RationalInjectionsAndTuples.edgeConst
#print axioms RationalInjectionsAndTuples.cyclicMoment
#print axioms RationalInjectionsAndTuples.edgeProd_eq_linear_edgeSum
#print axioms RationalInjectionsAndTuples.edgeSum_and_edgeProd_diffs
#print axioms RationalInjectionsAndTuples.four_vertex_first_moment_eq
#print axioms RationalInjectionsAndTuples.same_first_cyclicMoment
#print axioms RationalInjectionsAndTuples.edge_sq_sum_identity
#print axioms RationalInjectionsAndTuples.four_vertex_second_moment_vandermonde
#print axioms RationalInjectionsAndTuples.four_vertex_vandermonde_ne_zero
#print axioms RationalInjectionsAndTuples.unique_possible_zero_ab_add_n
#print axioms RationalInjectionsAndTuples.no_four_of_posB6
#print axioms RationalInjectionsAndTuples.no_four_of_nonnegB6
#print axioms RationalInjectionsAndTuples.diophantine_tuple_card_le_three_of_posB6
#print axioms RationalInjectionsAndTuples.bipartite_row_of_ones_identity
#print axioms RationalInjectionsAndTuples.no_two_against_three_of_posB3
#print axioms RationalInjectionsAndTuples.no_two_against_three_of_posB6
#print axioms RationalInjectionsAndTuples.bipartite_diophantine_card_eq_two_of_posB3
