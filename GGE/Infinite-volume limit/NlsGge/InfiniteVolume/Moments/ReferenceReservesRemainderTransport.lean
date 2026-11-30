import NlsGge.Signed.PhysicalPeriodSpectral
import NlsGge.Signed.PhysicalPeriodSymbols
import NlsGge.InfiniteVolume.Moments.ReferenceReservesWeightedCarrier

/-! Exact physical-period transport of the full gap-difference series.
Integrability precedes each change of variables, and absolute summability
precedes every claim identifying the full sums. -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Pilot NlsGge.SpectralFoundations
open NlsGge.InfiniteVolume CP7PhysicalPeriodProbe

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Physical height and physical endpoints give precisely the unit-data
summand with coefficient `2/(π L)`, for the SAME physical field. -/
theorem physical_remainderTerm_transport (S : ℝ → ℝ) (hS : Continuous S)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L) (n : ℤ) :
    IntervalIntegrable (fun x => (S (2 * x) - S (2 * Real.pi * n / L)) *
      physicalHeight L u x) volume (gapLower L u n) (gapUpper L u n) ∧
    (2 * L / Real.pi) * (∫ x in (gapLower L u n)..(gapUpper L u n),
      (S (2 * x) - S (2 * Real.pi * n / L)) * physicalHeight L u x) =
      remainderTermFP S L (unitL2 L u) n := by
  have hc : Continuous (fun x => (S (2 * x) - S (2 * Real.pi * n / L)) *
      physicalHeight L u x) := ((hS.comp (continuous_const.mul continuous_id)).sub continuous_const).mul
    (continuous_physicalHeight L hL u)
  refine ⟨hc.intervalIntegrable _ _, ?_⟩
  let g : ℝ → ℝ := fun x => (S (2 * x / L) - S (2 * Real.pi * n / L)) *
    actualGapHeightE02_38 (unitL2 L u) x
  have he : (fun x => (S (2 * x) - S (2 * Real.pi * n / L)) * physicalHeight L u x) =
      fun x => L⁻¹ * g (L * x) := by
    funext x
    rw [physicalHeight_eq_unit_height L hL u]
    dsimp [g]
    rw [show 2 * (L * x) / L = 2 * x by field_simp]
    ring
  rw [he, intervalIntegral.integral_const_mul, gapLower, gapUpper,
    intervalIntegral.integral_comp_mul_left g hL.ne',
    mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hL.ne']
  unfold remainderTermFP
  dsimp [g]
  field_simp

/-- The rescaled reference is `S₁(r)=L⁻¹ S(r/L)`, with no missing amplitude
or action factor. Its unit summand equals the original physical summand. -/
theorem remainderTerm_scaledCoefficients {p b : ℝ} (hp : 2 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (w : PhysicalL2) (n : ℤ) :
    remainderTermFP (evenSeries (scaledCoefficients L σ)) 1 w n =
      remainderTermFP (evenSeries σ) L w n := by
  obtain ⟨B, η, hW⟩ := hσ
  have hs := evenSeries_summable_of_bound (by linarith : 0 < p) hW.2.2.1
  have he (r : ℝ) := (evenSeries_scaledCoefficients L hL σ r (hs _)).2
  unfold remainderTermFP
  simp only [div_one, mul_one, he]
  simp_rw [← mul_sub, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

/-- All physical summands and the full physical sum are identified after
absolute convergence has been supplied, including every low and zero mode. -/
theorem physical_remainder_series_transport (S : ℝ → ℝ) (hS : Continuous S)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (hs : Summable (fun n : ℤ => |remainderTermFP S L (unitL2 L u) n|)) :
    Summable (fun n : ℤ => |(2 * L / Real.pi) *
      (∫ x in (gapLower L u n)..(gapUpper L u n),
        (S (2 * x) - S (2 * Real.pi * n / L)) * physicalHeight L u x)|) ∧
    (∑' n : ℤ, (2 * L / Real.pi) *
      (∫ x in (gapLower L u n)..(gapUpper L u n),
        (S (2 * x) - S (2 * Real.pi * n / L)) * physicalHeight L u x)) =
      remainderLFP S L (unitL2 L u) := by
  simp_rw [(physical_remainderTerm_transport S hS L hL u _).2]
  exact ⟨hs, rfl⟩

/-- Full-series physical-period continuity and absolute convergence on the
transported weighted carrier. The two external interfaces stay conditional. -/
theorem physical_weighted_remainder_continuous_conditional
    (hWeighted :
      ∀ {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
          (hS : IsConvexReference p b sc) {s : ℝ} (_hs1 : 1 / 2 < s) (_hs2 : s < 1 - 1 / p),
          
          (∃ T Tinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, T x n = NlsGge.ThirdConsultation.PDE.actualT38 x n) ∧ (∀ x n, Tinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n) ∧
            AnalyticOnNhd ℝ T Set.univ ∧ AnalyticOnNhd ℝ Tinv Set.univ ∧
            Function.LeftInverse Tinv T ∧ Function.RightInverse Tinv T) ∧
          
          (∃ K Kinv : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1 →
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1,
            (∀ x n, K x n = NlsGge.ThirdConsultation.PDE.actualT38 x n - x n) ∧ (∀ x n, Kinv x n = NlsGge.ThirdConsultation.PDE.actualTinv38 x n - x n) ∧
            AnalyticOnNhd ℝ K Set.univ ∧ AnalyticOnNhd ℝ Kinv Set.univ) ∧
          
          (∃ J : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS (s - 1)) 1 →L[ℝ]
              WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1, ∀ y n, J y n = y n) ∧
          
          (∃ J : WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1 →L[ℝ]
              WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hS s) 1,
            (∀ x n, J x n = x n) ∧
            ∀ (ι : Type) (e : HilbertBasis ι ℝ (WeightedCircle (convexCMWeight (lt_trans zero_lt_two hp) hS) 1)),
              Summable fun i => ‖J (e i)‖ ^ 2) ∧
          
          ((∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ, NlsGge.ThirdConsultation.PDE.actualT38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualT38 x)) ∧
            (∀ x ∈ NlsGge.Birkhoff.seqSobolev38 0, ∀ θ : ℝ,
              NlsGge.ThirdConsultation.PDE.actualTinv38 (NlsGge.Birkhoff.rotSeq38 θ x) = NlsGge.Birkhoff.rotSeq38 θ (NlsGge.ThirdConsultation.PDE.actualTinv38 x))))
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    let σ₁ := scaledCoefficients L σ
    let hσ₁ : IsConvexReference p (b / L) σ₁ :=
      ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
    (∀ x : WeightedCircle (convexEWeight (by linarith) hσ₁ s) 1,
      Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
        (convexEField hp (div_pos hb hL) hσ₁ s x) n|)) ∧
    Continuous (fun x : WeightedCircle (convexEWeight (by linarith) hσ₁ s) 1 =>
      remainderLFP (evenSeries σ) L (convexEField hp (div_pos hb hL) hσ₁ s x)) := by
  dsimp only
  have hS : IsConvexReference p b σ := ⟨B, η, hσ⟩
  have hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L σ) :=
    ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
  obtain ⟨hs, hc⟩ := weighted_remainder_continuous_conditional hWeighted hBirkhoff
    hp (div_pos hb hL) hσ₁ hs1 hs2
  refine ⟨fun x => ?_, ?_⟩
  · simpa only [remainderTerm_scaledCoefficients hp hS L hL] using hs x
  · simpa only [remainderLFP, remainderTerm_scaledCoefficients hp hS L hL] using hc

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
