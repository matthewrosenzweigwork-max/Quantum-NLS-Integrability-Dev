import NlsGge.Hierarchy.A01Spectral38
import NlsGge.Spectral.ActualFirstMomentE02_38
import NlsGge.Birkhoff.S01Translation38
import NlsGge.Birkhoff.S01Equivariance38c
import NlsGge.ThirdConsultation.PDE.BirkhoffTop
import NlsGge.ThirdConsultation.G1.Round5
import NlsGge.Atomic.G1.G1062

/-!
# IN-MOMENTUM-TRACE: unit-period helper lemmas (NOT the IN-MOMENTUM-TRACE theorem)

CP7 hard-chain helper file, round 27.  For the SAME concrete `physicalBirkhoff` (`= actualBirkhoffTop38.Φ`
by `actualBirkhoffTop38_Phi`):

* `unit_odd_trace`: smooth unit-period odd trace `(2/π)∫(2λ)v = -Im∫₀¹ ū u_x`, finite first moment
  (`actualFirstMoment_eq_neg_momentum_E02_38`, the trace at the second Hamiltonian).
* `physicalBirkhoff_translate`: `Φ(u(·+t))_n = e^{-2πint} Φ(u)_n` on ALL of `L²` (hence on `H¹`)
  (`fourierSeq38_translate38`, `T_rotSeq38_fourier` with the actual analytic/canonical data).
* `momentum_hasSum_H1`: on `H¹`, `Σ 2πn|Φ(u)_n|² = -Im⟪u, u_x⟫` absolutely (`momSeq38_T`, Parseval,
  `weakDerivative_coeff`), and the smooth form with `momentumE02_38`.
No new hypotheses.
-/

set_option autoImplicit false

open MeasureTheory NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Birkhoff
open NlsGge.HierarchyRiccati.Core NlsGge.Sobolev38
open scoped ContDiff

namespace NlsGge.Signed.Retained.MomentumTraceUnit

/-- Smooth unit-period odd trace (second Hamiltonian): finite first moment and
`(2/π)∫(2λ) v_u = -Im ∫₀¹ ū u_x`. -/
theorem unit_odd_trace (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) :
    Integrable (fun lam : ℝ => (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam) ∧
    (2 / Real.pi) * ∫ lam : ℝ, (2 * lam) * actualGapHeightE02_38 (smoothL2_38 U hU hper) lam =
      -momentumE02_38 U :=
  actualFirstMoment_eq_neg_momentum_E02_38 _ (smoothL2_38_sobolev U hU hper) U hU hper
    (smoothL2_38_cover_ae U hU hper)

/-- `physicalBirkhoff = T ∘ 𝓕` for the actual Birkhoff realization. -/
theorem physicalBirkhoff_eq_T (u : PhysicalL2) :
    (physicalBirkhoff u : ℤ → ℂ) =
      NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.T (fourierSeq38 u) := by
  funext n
  exact (NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38_Phi u n).symm

/-- Translation covariance on `L²`: `Φ(u(·+t))_n = e^{-2πint} Φ(u)_n`. -/
theorem physicalBirkhoff_translate (u : PhysicalL2) (t : ℝ) (n : ℤ) :
    physicalBirkhoff (translateL2_38 t u) n =
      Complex.exp (-(2 * Real.pi * (n : ℝ) * t : ℝ) * Complex.I) * physicalBirkhoff u n := by
  have h := NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.T_rotSeq38_fourier
    (NlsGge.ThirdConsultation.PDE.actualBirkhoffAnalytic38.mono (Set.subset_univ _))
    NlsGge.ThirdConsultation.PDE.actualBirkhoffCanonical38 u (-(2 * Real.pi * t))
  rw [← fourierSeq38_translate38] at h
  have hn := congrFun h n
  rw [congrFun (physicalBirkhoff_eq_T (translateL2_38 t u)) n, hn, rotSeq38_apply]
  rw [congrFun (physicalBirkhoff_eq_T u) n]
  unfold rotPhase38
  congr 2
  push_cast
  ring

/-- `Φ(u) ∈ h¹` for `u ∈ H¹`. -/
theorem physicalBirkhoff_mem_one (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u)) :
    (physicalBirkhoff u : ℤ → ℂ) ∈ seqSobolev38 ((1 : ℕ) : ℝ) := by
  rw [physicalBirkhoff_eq_T]
  refine NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.mapsTo_T 1 _ ?_
  rw [fourierSeq38_mem_iff]
  simpa using hu

/-- Momentum is preserved by `Φ` on `H¹`: `momSeq(Φ u) = momSeq(𝓕 u)`. -/
theorem momSeq_physicalBirkhoff (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u)) :
    momSeq38 (physicalBirkhoff u : ℤ → ℂ) = momSeq38 (fourierSeq38 u) := by
  rw [physicalBirkhoff_eq_T]
  refine NlsGge.ThirdConsultation.PDE.actualBirkhoffTop38.momSeq38_T _ ?_
  rw [fourierSeq38_mem_iff]
  simpa using hu

/-- Parseval for the momentum: `Im⟪u, u_x⟫ = -2π Σ n |(𝓕u)_n|²` on `H¹`. -/
theorem im_inner_weakDerivative (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u)) :
    HasSum (fun n : ℤ => -(2 * Real.pi) * ((n : ℝ) * ‖fourierSeq38 u n‖ ^ 2))
      (inner ℂ u (weakDerivative u)).im := by
  have hmem : fourierSeq38 u ∈ seqSobolev38 ((1 : ℕ) : ℝ) := by
    rw [fourierSeq38_mem_iff]; simpa using hu
  have hdom := weakDerivative_domain_of_H1 u (by
    unfold physicalSobolev
    have := (mem_seqSobolev38_iff _ _).1 hmem
    simpa [fourierSeq38] using this)
  have hI : inner ℂ u (weakDerivative u) =
      inner ℂ (reflectedFourierL2 u) (reflectedFourierL2 (weakDerivative u)) :=
    (LinearIsometryEquiv.inner_map_map reflectedFourierL2 u (weakDerivative u)).symm
  have hS := lp.hasSum_inner (𝕜 := ℂ) (reflectedFourierL2 u) (reflectedFourierL2 (weakDerivative u))
  rw [← hI] at hS
  have hS' := Complex.hasSum_im hS
  refine hS'.congr_fun ?_
  intro n
  rw [weakDerivative_coeff u hdom n]
  show (-(2 * Real.pi) * ((n : ℝ) * ‖fourierSeq38 u n‖ ^ 2)) =
    (inner ℂ (reflectedFourierL2 u n)
      ((-2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)) * reflectedFourierL2 u n)).im
  have e : fourierSeq38 u n = reflectedFourierL2 u n := rfl
  rw [e]
  generalize reflectedFourierL2 u n = a
  rw [RCLike.inner_apply, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- `H¹` action-sum form of the momentum: `Σ 2πn|Φ(u)_n|² = -Im⟪u, u_x⟫`, absolutely summable. -/
theorem momentum_hasSum_H1 (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u)) :
    Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2) ∧
    HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2)
      (-(inner ℂ u (weakDerivative u)).im) := by
  have hΦ := summable_mom_sq38 (physicalBirkhoff_mem_one u hu)
  have hF := summable_mom_sq38 (x := fourierSeq38 u) (by rw [fourierSeq38_mem_iff]; simpa using hu)
  have hA : HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2)
      (2 * Real.pi * momSeq38 (physicalBirkhoff u : ℤ → ℂ)) := by
    have := hΦ.hasSum.mul_left (2 * Real.pi)
    simpa only [mul_assoc, momSeq38] using this
  refine ⟨hA.summable, ?_⟩
  have hB := (im_inner_weakDerivative u hu).neg
  have e : -(inner ℂ u (weakDerivative u)).im = 2 * Real.pi * momSeq38 (fourierSeq38 u) := by
    rw [← hB.tsum_eq]
    unfold momSeq38
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by ring
  rw [e, ← momSeq_physicalBirkhoff u hu]
  exact hA

/-- Smooth form: `Σ 2πn|Φ(u)_n|² = -Im ∫₀¹ ū u_x`. -/
theorem momentum_hasSum_smooth (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U 1) :
    Summable (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2) ∧
    HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff (smoothL2_38 U hU hper) n‖ ^ 2)
      (-momentumE02_38 U) := by
  set u := smoothL2_38 U hU hper
  have hu : SobolevSquareSummable 1 (physicalFourier u) := smoothL2_38_sobolev U hU hper
  have hΦ := summable_mom_sq38 (physicalBirkhoff_mem_one u hu)
  have hA : HasSum (fun n : ℤ => 2 * Real.pi * (n : ℝ) * ‖physicalBirkhoff u n‖ ^ 2)
      (2 * Real.pi * momSeq38 (physicalBirkhoff u : ℤ → ℂ)) := by
    have := hΦ.hasSum.mul_left (2 * Real.pi)
    simpa only [mul_assoc, momSeq38] using this
  refine ⟨hA.summable, ?_⟩
  rw [momentumE02_eq_momentumFourier38 U hU hper, momentumFourier38_eq_neg_canonical,
    ← momSeq_physicalBirkhoff u hu]
  convert hA using 1
  ring

end NlsGge.Signed.Retained.MomentumTraceUnit
