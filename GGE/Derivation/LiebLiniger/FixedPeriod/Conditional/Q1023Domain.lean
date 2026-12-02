/-
LLFP-Q1-023, step 1 (support-only, no ledger credit): the inherited `H^1` domain of the frozen quasimomentum
Cauchy representation (F0-011) for the torus field `u_E`.

F0-011 (`periodQuasimomentumCauchyAndLabels_whole`) states the Cauchy formula under the explicit domain hypothesis
`SobolevSquareSummable 1 (physicalFourier (S_L u))`.  The node Q1-023 is stated for `u_E in K_E` with admissible `E`
(source l.979-983, local context "an admissible nonnegative action sequence").  This module PROVES that domain
hypothesis from

* admissibility of `E` (`E in admissibleActionSet c L`, the source's own `sum_m W(2 pi m/L) E_m/<m>^(3/2) < oo`), and
* the Sobolev field `sobolev` (BK5, `mapsTo_inv` at level `m = 1`) of the shared contract `LLFPExtBirkhoffContract`
  (only the structure `LLFPBirkhoffSobolev`, not the whole contract is assumed here).

No new hypothesis and no new contract field are introduced.
-/
import LiebLiniger.FixedPeriod.Conditional.F0012Conditional
import LiebLiniger.FixedPeriod.Spectral.RemainderBounds
import NlsGge.Birkhoff.BirkhoffAPI38

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.Spectral NlsGge

section Domain

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- On the image of `Phi` the sequence-level inverse is the reflected Fourier transform of the preimage. -/
theorem LLFPCond_aux_Q1023_seqInv_apply (q : PhysicalL2) :
    LLFPBirkhoffSeqInv Φ (Φ q : ℤ → ℂ) = (reflectedFourierL2 q : ℤ → ℂ) := by
  unfold LLFPBirkhoffSeqInv
  have hm : Memℓp (Φ q : ℤ → ℂ) 2 := (Φ q).2
  rw [dif_pos hm]
  have h : (⟨(Φ q : ℤ → ℂ), hm⟩ : LLFPBirkhoffCoordinates) = Φ q := rfl
  rw [h, Equiv.symm_apply_apply]

theorem LLFPCond_aux_Q1023_japaneseBracket_neg (n : ℤ) : japaneseBracket (-n) = japaneseBracket n := by
  simp only [japaneseBracket, Int.cast_neg, neg_sq]

/-- Pure Sobolev transport (BK5, level 1): if the Birkhoff coordinates of `q` are in `h^1`, then `q in H^1`. -/
theorem LLFPQ1023_h1_of_coordinates (hS : LLFPBirkhoffSobolev Φ) (q : PhysicalL2)
    (hsum : SobolevSquareSummable 1 (Φ q : ℤ → ℂ)) :
    SobolevSquareSummable 1 (physicalFourier q) := by
  have hx : (Φ q : ℤ → ℂ) ∈ seqSobolev38 ((1 : ℕ) : ℝ) := by
    rw [Nat.cast_one]
    exact (mem_seqSobolev38_iff 1 _).2 hsum
  have hinv := hS.mapsTo_inv 1 le_rfl _ hx
  rw [LLFPCond_aux_Q1023_seqInv_apply Φ q, Nat.cast_one, mem_seqSobolev38_iff] at hinv
  unfold SobolevSquareSummable at hinv ⊢
  rw [← (Equiv.neg ℤ).summable_iff]
  refine hinv.congr (fun n => ?_)
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [reflectedFourierL2_apply, reflectedFourier, norm_neg, LLFPCond_aux_Q1023_japaneseBracket_neg]

end Domain

section Admissible

variable (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- Admissible action labels give an `h^1` sequence of period-one Birkhoff coordinates of `S_L u`. -/
theorem LLFPCond_aux_Q1023_coordinates_summable {c : ℕ → ℝ} (b : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L) (E : ℤ → ℝ) (hEadm : E ∈ admissibleActionSet c L)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m) :
    SobolevSquareSummable 1 (Φ (periodPhysicalRescalingCLM L u) : ℤ → ℂ) := by
  have hL : 0 < L := Fact.out
  obtain ⟨hs1, hs2⟩ := admissibleActionSet_mass_energy_summable b L hL E hEadm
  -- ‖Φ(S u) n‖² = L * E(-n)
  have hcoord : ∀ n : ℤ, ‖(Φ (periodPhysicalRescalingCLM L u) : ℤ → ℂ) n‖ ^ 2 = L * E (-n) := by
    intro n
    have h1 := hE (-n)
    rw [neg_neg] at h1
    have h2 : (LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n =
        (LLFPCond_aux_F6_c L : ℂ) * (Φ (periodPhysicalRescalingCLM L u) : ℤ → ℂ) n := rfl
    rw [h2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h1
    have h3 := LLFPCond_aux_F6_c_sq_mul L
    have h4 : ‖(Φ (periodPhysicalRescalingCLM L u) : ℤ → ℂ) n‖ ^ 2 =
        (L * LLFPCond_aux_F6_c L ^ 2) * ‖(Φ (periodPhysicalRescalingCLM L u) : ℤ → ℂ) n‖ ^ 2 := by
      rw [h3, one_mul]
    rw [h4, mul_assoc, h1]
  have hsq : ∀ n : ℤ, Real.rpow (japaneseBracket n) (2 * 1) = 1 + (n : ℝ) ^ 2 := by
    intro n
    show (japaneseBracket n) ^ (2 * 1 : ℝ) = 1 + (n : ℝ) ^ 2
    rw [mul_one, Real.rpow_two]
    exact Real.sq_sqrt (by positivity)
  have hE' : Summable (fun m : ℤ => (1 + (m : ℝ) ^ 2) * (L * E m)) := by
    have h5 : Summable (fun m : ℤ => (L / (2 * Real.pi)) ^ 2 * ((2 * Real.pi * (m : ℝ) / L) ^ 2 * E m)) :=
      hs2.mul_left _
    have h6 := (hs1.mul_left L).add (h5.mul_left L)
    refine h6.congr (fun m => ?_)
    have hpi := Real.pi_pos
    field_simp <;> ring
  unfold SobolevSquareSummable
  have hE'' := (Equiv.neg ℤ).summable_iff.2 hE'
  refine hE''.congr (fun n => ?_)
  show (1 + ((-n : ℤ) : ℝ) ^ 2) * (L * E (-n)) = _
  rw [hsq, hcoord n]
  push_cast
  ring

/-- **The `H^1` domain of F0-011 for `u_E`**: `S_L u in H^1` for every admissible `E` with
`|Phi_L(u)_{-m}|^2 = E_m`, from BK5 only. -/
theorem LLFPQ1023_domain_H1 (hS : LLFPBirkhoffSobolev Φ) {c : ℕ → ℝ} (b : CoefficientBounds c)
    (u : LLFPPeriodPhysicalL2 L) (E : ℤ → ℝ) (hEadm : E ∈ admissibleActionSet c L)
    (hE : ∀ m : ℤ, ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) (-m)‖ ^ 2 = E m) :
    SobolevSquareSummable 1 (physicalFourier (periodRescaledPhysicalPotential L u)) := by
  rw [← periodPhysicalRescalingCLM_apply L u]
  exact LLFPQ1023_h1_of_coordinates Φ hS _ (LLFPCond_aux_Q1023_coordinates_summable L Φ b u E hEadm hE)

end Admissible

end LiebLiniger.FixedPeriod.Conditional
