import NlsGge.Signed.FiniteTiltsFP05Limits

/-!
# FP-05 pieces: exponential reserve of `G_P`, tilted convergence, uniform integrability (hard-chain, round 42)

From the approved FP-11 statement (explicit hypothesis) and charge interpolation:
* `reserve_data_of_FP11`: the FP-11 reference laws and, for EVERY `q ≥ 0`, one constant bounding `E e^{q|G_P|}` under
  every Fourier law, every finite-gap law (all finite active sets) and the limit.
Generic (unconditional):
* `tendsto_polyTilt'`, `tendsto_polyExp`: bounded-test convergence of the `e^{-G_P}` tilts and convergence of
  `E e^{-G_P}` along any family with a uniform `e^{2|G_P|}` reserve.
* `setIntegral_gt_le`: `∫_{w>R} w ≤ R⁻¹ ∫ w²` (the tail estimate of `proof:FP-05`, last paragraph).
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

open NlsGge.Signed.Periodic.CP7FP11Probe

noncomputable section

/-- the Sobolev reading of `G_P` in an order `M` above `m`, `deg P`, `1` -/
theorem sobolev_reading (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (m : ℕ) :
    ∃ (M : ℕ) (hmM : m ≤ M) (F : PeriodicSobolev L M → ℝ), Continuous F ∧
      (fun u => F (physicalSobolevEmbedding L hL M u)) = fun u => -polyCharge P L u := by
  set k := P.support.sup id + 1
  refine ⟨max m k, le_max_left _ _, fun x => -polyChargeSobolev P L hL (max m k)
    (le_trans (Nat.succ_pos _) (le_max_right _ _))
    (fun j hj => le_trans (Nat.le_succ_of_le (Finset.le_sup (f := id) hj)) (le_max_right _ _)) x,
    (continuous_polyChargeSobolev _ _ _ _ _ _).neg, funext fun u => ?_⟩
  simp only [polyChargeSobolev_smooth]

/-- tilted bounded-test convergence along any family with a uniform `e^{2|G_P|}` reserve -/
theorem tendsto_polyTilt' {L : ℝ} (hL : 0 < L) (P : ℕ →₀ ℝ)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ (M : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L M) ℝ),
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL M u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL M u) ∂μ)))
    (K : ℝ) (hK : 0 ≤ K)
    (hres : ∀ n, Integrable (fun u => Real.exp (2 * |polyCharge P L u|)) (μn n))
    (hresb : ∀ n, (∫ u, Real.exp (2 * |polyCharge P L u|) ∂μn n) ≤ K)
    (m : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂(μn n).tilted (fun u => -polyCharge P L u))
      atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ.tilted (fun u => -polyCharge P L u))) := by
  obtain ⟨M, hmM, F, hF, hFe⟩ := sobolev_reading L hL P m
  letI : MeasurableSpace (PeriodicSobolev L M) := borel _
  haveI : BorelSpace (PeriodicSobolev L M) := ⟨rfl⟩
  have he := NlsGge.Signed.Periodic.ReferenceIndependence.measurable_physicalSobolevEmbedding L hL M
  have hdom : ∀ u, 2 * |F (physicalSobolevEmbedding L hL M u)| ≤ 2 * |polyCharge P L u| := fun u => by
    have := congrFun hFe u; rw [this, abs_neg]
  have h := tendsto_tilted_bcf μn μ (physicalSobolevEmbedding L hL M) he (hweak M) F hF
    (fun u => 2 * |polyCharge P L u|) hres K hK hresb hdom (test_lift L hmM H)
  rw [hFe] at h
  simpa only [test_lift_apply] using h

/-- convergence of `E e^{-G_P}` along any family with a uniform `e^{2|G_P|}` reserve -/
theorem tendsto_polyExp {L : ℝ} (hL : 0 < L) (P : ℕ →₀ ℝ)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ (M : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L M) ℝ),
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL M u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL M u) ∂μ)))
    (K : ℝ) (hK : 0 ≤ K)
    (hres : ∀ n, Integrable (fun u => Real.exp (2 * |polyCharge P L u|)) (μn n))
    (hresb : ∀ n, (∫ u, Real.exp (2 * |polyCharge P L u|) ∂μn n) ≤ K) :
    Tendsto (fun n => ∫ u, Real.exp (-polyCharge P L u) ∂μn n) atTop
      (𝓝 (∫ u, Real.exp (-polyCharge P L u) ∂μ)) := by
  obtain ⟨M, -, F, hF, hFe⟩ := sobolev_reading L hL P 0
  letI : MeasurableSpace (PeriodicSobolev L M) := borel _
  haveI : BorelSpace (PeriodicSobolev L M) := ⟨rfl⟩
  have he := NlsGge.Signed.Periodic.ReferenceIndependence.measurable_physicalSobolevEmbedding L hL M
  have hFe' : ∀ u, F (physicalSobolevEmbedding L hL M u) = -polyCharge P L u := fun u => congrFun hFe u
  have hsq : ∀ u, Real.exp (F (physicalSobolevEmbedding L hL M u)) ^ 2 ≤ Real.exp (2 * |polyCharge P L u|) :=
    fun u => by
      rw [hFe', ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; linarith [neg_abs_le (polyCharge P L u)])
  have hm : Measurable (fun u => Real.exp (F (physicalSobolevEmbedding L hL M u))) :=
    Real.measurable_exp.comp (hF.measurable.comp he)
  have hsqi : ∀ n, Integrable (fun u => Real.exp (F (physicalSobolevEmbedding L hL M u)) ^ 2) (μn n) :=
    fun n => (hres n).mono' (hm.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsq u)
  have hsqb : ∀ n, (∫ u, Real.exp (F (physicalSobolevEmbedding L hL M u)) ^ 2 ∂μn n) ≤ K := fun n =>
    (integral_mono (hsqi n) (hres n) hsq).trans (hresb n)
  have h := NlsGge.InfiniteVolume.Moments.ReferenceReserves.tendsto_moments_of_bounded_tests μn μ
    (physicalSobolevEmbedding L hL M) (hweak M) (fun y => Real.exp (F y)) (Real.continuous_exp.comp hF)
    (fun _ => Real.exp_nonneg _) hm hsqi K hK hsqb
  simpa only [hFe'] using h.2.2.2.2

/-- tail estimate `∫_{w>R} w ≤ R⁻¹ ∫ w²` -/
theorem setIntegral_gt_le {X : Type*} [MeasurableSpace X] (ν : Measure X) (w : X → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (hw2 : Integrable (fun x => w x ^ 2) ν) (R : ℝ) (hR : 0 < R) :
    ∫ x in {x | R < w x}, w x ∂ν ≤ R⁻¹ * ∫ x, w x ^ 2 ∂ν := by
  have hS : MeasurableSet {x | R < w x} := measurableSet_lt measurable_const hw
  have hle : ∀ x ∈ {x | R < w x}, w x ≤ R⁻¹ * w x ^ 2 := fun x hx => by
    have hx' : R < w x := hx
    rw [le_inv_mul_iff₀ hR, sq]
    exact mul_le_mul_of_nonneg_right hx'.le (hw0 x)
  calc ∫ x in {x | R < w x}, w x ∂ν ≤ ∫ x in {x | R < w x}, R⁻¹ * w x ^ 2 ∂ν :=
        setIntegral_mono_on (((hw2.const_mul R⁻¹).integrableOn).mono' hw.aestronglyMeasurable
          ((ae_restrict_iff' hS).2 (Eventually.of_forall fun x hx => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hw0 x)]; exact hle x hx)))
          (hw2.const_mul R⁻¹).integrableOn hS hle
    _ ≤ ∫ x, R⁻¹ * w x ^ 2 ∂ν :=
        setIntegral_le_integral (hw2.const_mul R⁻¹) (Eventually.of_forall fun x =>
          mul_nonneg (inv_nonneg.2 hR.le) (sq_nonneg _))
    _ = R⁻¹ * ∫ x, w x ^ 2 ∂ν := integral_const_mul _ _

/-- the FP-11 reference laws with an `e^{q|G_P|}` reserve bound for EVERY `q ≥ 0` (conditional on FP-11) -/
theorem reserve_data_of_FP11 (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hW : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) :
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤)
      (μ : Measure (SmoothPeriodic L)),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))) ∧
      (∀ Λ, IsProbabilityMeasure (FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ))) ∧
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u)
            ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)))
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u)
              ∂(FiniteGap.finiteGapLaw σ L hL (Λs j) (hEG (Λs j)) (hPG (Λs j)) (hFG (Λs j))))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      ∀ q : ℝ, 0 ≤ q → ∃ K : ℝ, 0 ≤ K ∧
        (Integrable (fun u => Real.exp (q * |polyCharge P L u|)) μ ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂μ) ≤ K) ∧
        (∀ N, Integrable (fun u => Real.exp (q * |polyCharge P L u|)) (fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)) ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))) ≤ K) ∧
        (∀ Λ, Integrable (fun u => Real.exp (q * |polyCharge P L u|))
            (FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)) ∧
          (∫ u, Real.exp (q * |polyCharge P L u|) ∂(FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ))) ≤ K) := by
  set k := P.support.sup id + 1 with hkdef
  have hk0 : 0 < k := Nat.succ_pos _
  have hkP : ∀ j ∈ P.support, j < k := fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  have h := hFP11 p b hp hb σ B η hW L hL k
  dsimp only at h
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hconv, hwm, hfin⟩ := h
  set d : ℝ := η * factorialWeight p b k / 4 with hd
  have hdpos : 0 < d := by have := hW.2.1; have := factorialWeight_pos (p := p) hb k; positivity
  have hQm : Measurable (fun u : SmoothPeriodic L => Real.exp (d * periodCharge k L u.val.toFun)) :=
    Real.measurable_exp.comp (((FiniteGap.measurable_periodCharge_smoothLocal L k).comp
      measurable_subtype_coe).const_mul d)
  set A := ⨆ N : ℕ, ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
    ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))
  set Bg := ⨆ Λ : Finset ℤ, ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
    ∂(FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ))
  set Cμ := ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun)) ∂μ
  have hTfin : A + Bg + Cμ < ⊤ := hfin
  set T := (A + Bg + Cμ).toReal
  -- one transfer: reserve bound under ρ with lintegral ≤ A + Bg + Cμ
  have transfer : ∀ (ρ : Measure (SmoothPeriodic L)),
      (∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun)) ∂ρ) ≤ A + Bg + Cμ →
      ∀ q : ℝ, 0 ≤ q → ∀ Cq : ℝ, (∀ u : SmoothPeriodic L,
        q * |polyCharge P L u| ≤ d * periodCharge k L u.val.toFun + Cq * L) →
      Integrable (fun u => Real.exp (q * |polyCharge P L u|)) ρ ∧
        (∫ u, Real.exp (q * |polyCharge P L u|) ∂ρ) ≤ Real.exp (Cq * L) * T := by
    intro ρ hρ q hq Cq hCq
    obtain ⟨hi, hb'⟩ := NlsGge.InfiniteVolume.Moments.ReferenceReserves.integrable_of_lintegral_bound ρ _ hQm
      (fun _ => Real.exp_nonneg _) _ hTfin hρ
    have hdomu : ∀ u, Real.exp (q * |polyCharge P L u|) ≤
        Real.exp (Cq * L) * Real.exp (d * periodCharge k L u.val.toFun) := fun u => by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hCq u])
    have hm : Measurable (fun u => Real.exp (q * |polyCharge P L u|)) :=
      Real.measurable_exp.comp ((measurable_polyCharge P L).abs.const_mul q)
    have hI : Integrable (fun u => Real.exp (q * |polyCharge P L u|)) ρ :=
      (hi.const_mul (Real.exp (Cq * L))).mono' hm.aestronglyMeasurable (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]; exact hdomu u)
    refine ⟨hI, (integral_mono hI (hi.const_mul _) hdomu).trans ?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hb' (Real.exp_nonneg _)
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hconv, fun q hq => ?_⟩
  obtain ⟨Cq, -, hCq⟩ := polyCharge_abs_le P q d hq hdpos k hk0 hkP
  refine ⟨Real.exp (Cq * L) * T, mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg,
    transfer μ (le_add_left le_rfl) q hq Cq (hCq L hL),
    fun N => transfer _ ((le_iSup (fun N => ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
        ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))) N).trans
        ((le_add_right le_rfl).trans (le_add_right le_rfl))) q hq Cq (hCq L hL),
    fun Λ => transfer _ ((le_iSup (fun Λ => ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
        ∂(FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ))) Λ).trans
        ((le_add_left le_rfl).trans (le_add_right le_rfl))) q hq Cq (hCq L hL)⟩

end

end NlsGge.Signed.Periodic.FiniteTiltsFP05
