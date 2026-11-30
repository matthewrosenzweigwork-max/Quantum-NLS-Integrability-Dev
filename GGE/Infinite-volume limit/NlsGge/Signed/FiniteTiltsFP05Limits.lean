import NlsGge.Signed.FiniteTiltsFP05Weak
import NlsGge.Signed.FiniteTiltsFP05Sobolev
import NlsGge.Signed.FiniteTiltsFP05FP11Statement

/-!
# FP-05 pieces CONDITIONAL on the approved FP-11 statement (hard-chain, round 42)

`proof:FP-05`: with `k` above the degree of `P`, charge interpolation (`polyCharge_abs_le`) and the FP-11 reserve
`sup E e^{d_k Q_{2k}} < ∞` (approximations and limit) bound `E e^{q|G_P|}` uniformly; the tilts `e^{-G_P}` of the FP-11
reference laws then converge, against every bounded continuous test of every fixed Sobolev order, to the tilt of the
FP-11 reference limit (`tendsto_tilted_bcf` through the continuous Sobolev extension `polyChargeSobolev`).
`tilt_limits_of_FP11` takes `FP11Statement` explicitly (conditional work; never a root).  NOT covered here (they need
FP-06, whose statement is rejected/on hold): the reference likelihood `f_S`, `Z^F_{S,L,N} → Z_{S,L}`, the weighted-space
laws of FP-05.  The identification of the tilted reference laws with the physical `S+P` laws is the hierarchy's
finite-tilt identity (`FiniteTilts.fourier_tilt_of_reference`), to be combined after its build.
-/

set_option autoImplicit false
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.FiniteTiltsFP05

open NlsGge.Signed.Periodic.CP7FP11Probe

noncomputable section

/-- weak convergence of the tilts along any family satisfying the FP-11 type reserve -/
theorem tendsto_polyTilt {L : ℝ} (hL : 0 < L) (P : ℕ →₀ ℝ) (k : ℕ) (hk0 : 0 < k)
    (hkP : ∀ j ∈ P.support, j < k) (d C : ℝ) (hC : 0 ≤ C)
    (hCb : ∀ u : SmoothPeriodic L, 2 * |polyCharge P L u| ≤ d * periodCharge k L u.val.toFun + C * L)
    (μn : ℕ → Measure (SmoothPeriodic L)) (μ : Measure (SmoothPeriodic L))
    [∀ n, IsProbabilityMeasure (μn n)] [IsProbabilityMeasure μ]
    (hweak : ∀ (M : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L M) ℝ),
      Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL M u) ∂μn n) atTop
        (𝓝 (∫ u, H (physicalSobolevEmbedding L hL M u) ∂μ)))
    (T : ℝ) (hT : 0 ≤ T)
    (hres : ∀ n, Integrable (fun u : SmoothPeriodic L => Real.exp (d * periodCharge k L u.val.toFun)) (μn n))
    (hresb : ∀ n, (∫ u : SmoothPeriodic L, Real.exp (d * periodCharge k L u.val.toFun) ∂μn n) ≤ T)
    (m : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ) :
    Tendsto (fun n => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂(μn n).tilted (fun u => -polyCharge P L u))
      atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ.tilted (fun u => -polyCharge P L u))) := by
  set M := max m k with hMdef
  have hM1 : 1 ≤ M := le_trans hk0 (le_max_right _ _)
  have hPM : ∀ j ∈ P.support, j ≤ M := fun j hj => le_trans (hkP j hj).le (le_max_right _ _)
  letI : MeasurableSpace (PeriodicSobolev L M) := borel _
  haveI : BorelSpace (PeriodicSobolev L M) := ⟨rfl⟩
  have he := NlsGge.Signed.Periodic.ReferenceIndependence.measurable_physicalSobolevEmbedding L hL M
  let F : PeriodicSobolev L M → ℝ := fun x => -polyChargeSobolev P L hL M hM1 hPM x
  have hF : Continuous F := (continuous_polyChargeSobolev P L hL M hM1 hPM).neg
  have hFe : (fun u => F (physicalSobolevEmbedding L hL M u)) = fun u => -polyCharge P L u :=
    funext fun u => by simp only [F, polyChargeSobolev_smooth]
  let G' : SmoothPeriodic L → ℝ := fun u => d * periodCharge k L u.val.toFun + C * L
  have hG'eq : ∀ u, Real.exp (G' u) = Real.exp (C * L) * Real.exp (d * periodCharge k L u.val.toFun) :=
    fun u => by simp only [G']; rw [Real.exp_add, mul_comm]
  have hGn : ∀ n, Integrable (fun u => Real.exp (G' u)) (μn n) := fun n => by
    simp_rw [hG'eq]; exact (hres n).const_mul _
  have hGb : ∀ n, (∫ u, Real.exp (G' u) ∂μn n) ≤ Real.exp (C * L) * T := fun n => by
    simp_rw [hG'eq]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hresb n) (Real.exp_nonneg _)
  have hdom : ∀ u, 2 * |F (physicalSobolevEmbedding L hL M u)| ≤ G' u := fun u => by
    have := congrFun hFe u; rw [this, abs_neg]; exact hCb u
  have h := tendsto_tilted_bcf μn μ (physicalSobolevEmbedding L hL M) he (hweak M) F hF G' hGn
    (Real.exp (C * L) * T) (mul_nonneg (Real.exp_nonneg _) hT) hGb hdom (test_lift L (le_max_left m k) H)
  rw [hFe] at h
  simpa only [test_lift_apply] using h

/-- **FP-05 tilt limits, conditional on FP-11**: the reference laws of FP-11, their tilts by `e^{-G_P}`, exponential
integrability of `G_P` at the limit, and convergence of the tilted Fourier and finite-gap laws to the tilted limit
against every bounded continuous test of every Sobolev order. -/
theorem tilt_limits_of_FP11 (hFP11 : FP11Statement) (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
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
      (∀ q : ℝ, 0 ≤ q → Integrable (fun u => Real.exp (q * |polyCharge P L u|)) μ) ∧
      (∀ (m : ℕ) (H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ),
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u)
            ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)).tilted (fun u => -polyCharge P L u))
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ.tilted (fun u => -polyCharge P L u))) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u)
              ∂(FiniteGap.finiteGapLaw σ L hL (Λs j) (hEG (Λs j)) (hPG (Λs j)) (hFG (Λs j))).tilted
                (fun u => -polyCharge P L u))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ.tilted (fun u => -polyCharge P L u)))) := by
  set k := P.support.sup id + 1 with hkdef
  have hk0 : 0 < k := Nat.succ_pos _
  have hkP : ∀ j ∈ P.support, j < k := fun j hj =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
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
  have hFb : ∀ N, Integrable (fun u : SmoothPeriodic L => Real.exp (d * periodCharge k L u.val.toFun))
      (fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)) ∧
      (∫ u, Real.exp (d * periodCharge k L u.val.toFun) ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)))
        ≤ (A + Bg + Cμ).toReal := fun N =>
    NlsGge.InfiniteVolume.Moments.ReferenceReserves.integrable_of_lintegral_bound _ _ hQm (fun _ => Real.exp_nonneg _) _ hTfin
      ((le_iSup (fun N => ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
        ∂(fourierLaw σ L hL N (hEF N) (hPF N) (hFF N))) N).trans
        ((le_add_right le_rfl).trans (le_add_right le_rfl)))
  have hGb : ∀ Λ, Integrable (fun u : SmoothPeriodic L => Real.exp (d * periodCharge k L u.val.toFun))
      (FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)) ∧
      (∫ u, Real.exp (d * periodCharge k L u.val.toFun) ∂(FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)))
        ≤ (A + Bg + Cμ).toReal := fun Λ =>
    NlsGge.InfiniteVolume.Moments.ReferenceReserves.integrable_of_lintegral_bound _ _ hQm (fun _ => Real.exp_nonneg _) _ hTfin
      ((le_iSup (fun Λ => ∫⁻ u, ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
        ∂(FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ))) Λ).trans
        ((le_add_left le_rfl).trans (le_add_right le_rfl)))
  have hμb := NlsGge.InfiniteVolume.Moments.ReferenceReserves.integrable_of_lintegral_bound μ _ hQm (fun _ => Real.exp_nonneg _) _ hTfin (le_add_left le_rfl)
  obtain ⟨C, hC, hCb⟩ := polyCharge_abs_le P 2 d zero_le_two hdpos k hk0 hkP
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, fun q hq => ?_, fun m H => ⟨?_, fun Λs hmono hexh => ?_⟩⟩
  · obtain ⟨Cq, -, hCq⟩ := polyCharge_abs_le P q d hq hdpos k hk0 hkP
    refine (hμb.1.const_mul (Real.exp (Cq * L))).mono'
      (Real.measurable_exp.comp ((measurable_polyCharge P L).abs.const_mul q)).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [hCq L hL u])
  · haveI := hμ
    haveI : ∀ N, IsProbabilityMeasure (fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)) := hνF
    exact tendsto_polyTilt hL P k hk0 hkP d C hC (hCb L hL) _ μ (fun M H' => (hconv M H').1)
      _ ENNReal.toReal_nonneg (fun N => (hFb N).1) (fun N => (hFb N).2) m H
  · haveI := hμ
    haveI : ∀ j, IsProbabilityMeasure
        (FiniteGap.finiteGapLaw σ L hL (Λs j) (hEG (Λs j)) (hPG (Λs j)) (hFG (Λs j))) := fun j => hνG _
    exact tendsto_polyTilt hL P k hk0 hkP d C hC (hCb L hL) _ μ (fun M H' => (hconv M H').2 Λs hmono hexh)
      _ ENNReal.toReal_nonneg (fun j => (hGb _).1) (fun j => (hGb _).2) m H

end

end NlsGge.Signed.Periodic.FiniteTiltsFP05
