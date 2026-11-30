import NlsGge.Signed.PhysicalPeriodPlane

/-! The positive finite canonical and free normalizers, and their exact common
Jacobian. The conclusion is the literal final clause of the approved probe. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe
open NlsGge.Hierarchy.Positive

theorem physical_period_normalizers (L : ℝ) (hL : 0 < L) :
    ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
        (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ)
        (P : ℕ →₀ ℝ) (N : ℕ),
        let β : ℕ → ℝ := fun j => σ j + P j
        ∃ hE : EnergySummable β L N,
        ∃ hE₁ : EnergySummable (scaledCoefficients L β) 1 N,
          0 < rawCanonical β L N hE ∧ rawCanonical β L N hE < ⊤ ∧
          0 < rawCanonical (scaledCoefficients L β) 1 N hE₁ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ < ⊤ ∧
          0 < rawFree (evenSeries σ) L N ∧ rawFree (evenSeries σ) L N < ⊤ ∧
          0 < rawFree (evenSeries (scaledCoefficients L σ)) 1 N ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N < ⊤ ∧
          rawCanonical (scaledCoefficients L β) 1 N hE₁ =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawCanonical β L N hE ∧
          rawFree (evenSeries (scaledCoefficients L σ)) 1 N =
            ENNReal.ofReal (L ^ (2 * N + 1)) * rawFree (evenSeries σ) L N ∧
          rawFree (evenSeries σ) L N =
            ENNReal.ofReal (∏ i : Fin (2 * N + 1),
              Real.pi / evenSeries σ (physicalFrequency L (mode N i))) ∧
          0 < (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal ∧
          (rawCanonical (scaledCoefficients L β) 1 N hE₁).toReal /
              (rawFree (evenSeries (scaledCoefficients L σ)) 1 N).toReal =
            (rawCanonical β L N hE).toReal / (rawFree (evenSeries σ) L N).toReal := by
  intro p b hp hb σ hσ P N
  dsimp only
  obtain ⟨B, η, hσW⟩ := hσ
  have hσ₁ := (convexReference_physical_period L hL p b hp hb σ B η hσW).2.1
  obtain ⟨hE₁, hm₁, hpos₁, hfin₁⟩ :
      ∃ hE₁ : EnergySummable (scaledCoefficients L (fun j => σ j + P j)) 1 N,
        Measurable (fun z : Plane N => ∑' j, scaledCoefficients L (fun j => σ j + P j) j *
          periodCharge j 1 (CP7PhysicalPeriodProbe.planeField 1 N z)) ∧
        0 < rawCanonical (scaledCoefficients L (fun j => σ j + P j)) 1 N hE₁ ∧
        rawCanonical (scaledCoefficients L (fun j => σ j + P j)) 1 N hE₁ < ⊤ := by
    apply Eq.mpr (congrArg (fun c : ℕ → ℝ =>
      ∃ hE : EnergySummable c 1 N,
        Measurable (fun z : Plane N => ∑' j, c j *
          periodCharge j 1 (CP7PhysicalPeriodProbe.planeField 1 N z)) ∧
        0 < rawCanonical c 1 N hE ∧ rawCanonical c 1 N hE < ⊤)
      (scaledCoefficients_add_poly L σ P))
    exact unit_raw_canonical hp (div_pos hb hL) (scaledCoefficients L σ)
      ⟨B / L, η / L, hσ₁⟩ (scaledPolynomial L P) N
  have hE : EnergySummable (fun j => σ j + P j) L N := by
    intro z
    exact (hE₁ ((Real.sqrt L) • z)).congr (plane_energy_term_scaling L hL _ N z)
  have hcan : rawCanonical (scaledCoefficients L (fun j => σ j + P j)) 1 N hE₁ =
      ENNReal.ofReal (L ^ (2 * N + 1)) * rawCanonical (fun j => σ j + P j) L N hE := by
    unfold rawCanonical
    have h := plane_lintegral_scaling L hL N
      (fun z => ENNReal.ofReal (Real.exp (-∑' j,
        scaledCoefficients L (fun j => σ j + P j) j * periodCharge j 1 (CP7PhysicalPeriodProbe.planeField 1 N z))))
      (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hm₁.neg))
    simp_rw [plane_energy_term_scaling L hL] at h
    exact h
  have hJ : 0 < ENNReal.ofReal (L ^ (2 * N + 1)) := ENNReal.ofReal_pos.mpr (pow_pos hL _)
  have hinv : rawCanonical (fun j => σ j + P j) L N hE =
      (ENNReal.ofReal (L ^ (2 * N + 1)))⁻¹ *
        rawCanonical (scaledCoefficients L (fun j => σ j + P j)) 1 N hE₁ := by
    rw [hcan, ENNReal.inv_mul_cancel_left hJ.ne' ENNReal.ofReal_ne_top]
  have hpos : 0 < rawCanonical (fun j => σ j + P j) L N hE := by
    rw [hinv]
    exact ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top, hpos₁⟩
  have hfin : rawCanonical (fun j => σ j + P j) L N hE < ⊤ := by
    rw [hinv]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hJ) hfin₁
  have hS : ∀ r : ℝ, 0 < evenSeries σ r := by
    intro r
    have h1 := factorialSymbol_one_le (b := b) (show 0 < p by linarith) r
    have h2 := IsConvexReferenceWith.le_evenSeries (show 0 < p by linarith) hσW r
    nlinarith [hσW.2.1]
  obtain ⟨hfpos, hffin, hfprod⟩ := rawFree_pos_finite_product (evenSeries σ) L N (fun i => hS _)
  have hrate := (convexReference_physical_period L hL p b hp hb σ B η hσW).2.2
  have hS₁ : ∀ i : Fin (2 * N + 1), 0 < evenSeries (scaledCoefficients L σ) (physicalFrequency 1 (mode N i)) := by
    intro i
    have h := hrate (mode N i)
    have hpS := hS (physicalFrequency L (mode N i))
    nlinarith
  obtain ⟨hfpos₁, hffin₁, -⟩ := rawFree_pos_finite_product (evenSeries (scaledCoefficients L σ)) 1 N hS₁
  have hfree : rawFree (evenSeries (scaledCoefficients L σ)) 1 N =
      ENNReal.ofReal (L ^ (2 * N + 1)) * rawFree (evenSeries σ) L N := by
    unfold rawFree
    have hm : Measurable (fun z : Plane N => ENNReal.ofReal (Real.exp
        (-∑ i : Fin (2 * N + 1), evenSeries (scaledCoefficients L σ)
          (physicalFrequency 1 (mode N i)) * ‖z i‖ ^ 2))) := by fun_prop
    have h := plane_lintegral_scaling L hL N _ hm
    have he (z : Plane N) : (∑ i : Fin (2 * N + 1), evenSeries (scaledCoefficients L σ)
        (physicalFrequency 1 (mode N i)) * ‖((Real.sqrt L) • z) i‖ ^ 2) =
        ∑ i : Fin (2 * N + 1), evenSeries σ (physicalFrequency L (mode N i)) * ‖z i‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hL),
        mul_pow, Real.sq_sqrt hL.le]
      rw [← mul_assoc, mul_comm _ L, hrate]
    simp_rw [he] at h
    exact h
  refine ⟨hE, hE₁, hpos, hfin, hpos₁, hfin₁, hfpos, hffin, hfpos₁, hffin₁,
    hcan, hfree, hfprod, div_pos (ENNReal.toReal_pos hpos.ne' hfin.ne)
      (ENNReal.toReal_pos hfpos.ne' hffin.ne), ?_⟩
  rw [hcan, hfree, ENNReal.toReal_mul, ENNReal.toReal_mul]
  exact mul_div_mul_left _ _ (ENNReal.toReal_pos hJ.ne' ENNReal.ofReal_ne_top).ne'

end NlsGge.Signed.Periodic
