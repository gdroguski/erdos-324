module

public import Erdos324FromSharpHigherAbc
public import RationalInjectionsAndTuples

public section

open NumberField IsDedekindDomain
open scoped Classical Polynomial

private lemma sharpHigherAbcProp_of_inline
    (habc_in : ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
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
                  (1 + Real.log |NumberField.discr F| / Module.finrank ℚ F))) :
    OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbcProp := by
  intro n hn ε hε b hb
  obtain ⟨P, hP_nz, hP_hom, hP2, hu⟩ := habc_in n hn ε hε b hb
  refine ⟨P, hP_nz, hP_hom, hP2, fun u hu_pos => ?_⟩
  obtain ⟨C, hC⟩ := hu u hu_pos
  refine ⟨C, fun F E _ _ _ _ _ a hsum hne haeval hfin => ?_⟩
  have hraw := hC F E a hsum hne haeval hfin
  dsimp only [OAI.NumberTheory.Vojta.Unbounded.tupleHeight,
    OAI.NumberTheory.Vojta.Unbounded.radical,
    OAI.NumberTheory.Vojta.Unbounded.charge,
    OAI.NumberTheory.Vojta.Unbounded.cost,
    OAI.NumberTheory.Vojta.normalizedLogDiscriminant]
  convert hraw using 4
  refine finsum_congr fun v => ?_
  congr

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
    ∃ f : ℤ[X], {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) :=
  fun habc => _root_.erdos_324_of_sharpHigherAbc (sharpHigherAbcProp_of_inline habc)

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
        {(a, b) : ℕ × ℕ | a < b}.InjOn fun (a, b) => f.eval (a : ℤ) + f.eval (b : ℤ) :=
  fun habc => all_large_deg9_powerPoly_of_sharpHigherAbc (sharpHigherAbcProp_of_inline habc)

theorem Sidon324.diophantine_tuple_card_le_three_of_posB6
    {k : ℕ}
    (hB6 : ∀ x y : Multiset ℕ, x.card = 6 → y.card = 6 →
      (∀ v ∈ x, 0 < v) → (∀ v ∈ y, 0 < v) →
      (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y)
    {n : ℤ} (hn : n ≠ 0)
    (S : Finset ℕ) (hpos : ∀ x ∈ S, 0 < x)
    (hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃ r : ℕ, (r : ℤ) ^ k = (x : ℤ) * (y : ℤ) + n) :
    S.card ≤ 3 :=
  RationalInjectionsAndTuples.diophantine_tuple_card_le_three_of_posB6 hB6 hn S hpos hpair

theorem Sidon324.bipartite_diophantine_card_eq_two_of_posB3
    {k : ℕ}
    (hB3 : ∀ x y : Multiset ℕ, x.card = 3 → y.card = 3 →
      (∀ v ∈ x, 0 < v) → (∀ v ∈ y, 0 < v) →
      (x.map (fun v : ℕ => (v : ℤ) ^ k)).sum = (y.map (fun v : ℕ => (v : ℤ) ^ k)).sum → x = y)
    {n : ℤ} (hn : n ≠ 0)
    (A B : Finset ℕ) (hA_pos : ∀ x ∈ A, 0 < x) (hB_pos : ∀ y ∈ B, 0 < y)
    (hA2 : 2 ≤ A.card) (hB2 : 2 ≤ B.card)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ∃ r : ℕ, (r : ℤ) ^ k = (a : ℤ) * (b : ℤ) + n) :
    A.card = 2 ∧ B.card = 2 :=
  RationalInjectionsAndTuples.bipartite_diophantine_card_eq_two_of_posB3
    hB3 hn A B hA_pos hB_pos hA2 hB2 hcross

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
  dsimp only
  change (Polynomial.X : ℚ[X]) ^ (2 * m - 2) ∣
    RationalInjectionsAndTuples.polyWronskian3 (Polynomial.X ^ m * u₁) (Polynomial.X ^ m * u₂) f₃
  by_cases hu₂ : u₂.eval 0 = 0
  · have hX_dvd : Polynomial.X ∣ u₂ := by
      have hd := Polynomial.dvd_iff_isRoot.mpr hu₂
      simpa using hd
    obtain ⟨h, hh⟩ := hX_dvd
    have hg₂ : Polynomial.X ^ (m + 1) ∣ Polynomial.X ^ m * u₂ := ⟨h, by rw [hh]; ring⟩
    exact RationalInjectionsAndTuples.X_pow_two_mul_sub_two_dvd_polyWronskian3_of_shifted
      hm ⟨u₁, rfl⟩ hg₂
  · exact (RationalInjectionsAndTuples.polyWronskian3_equal_order_cancellation_rat
      hm hu₁ hu₂ (f₃ := f₃)).2

end
