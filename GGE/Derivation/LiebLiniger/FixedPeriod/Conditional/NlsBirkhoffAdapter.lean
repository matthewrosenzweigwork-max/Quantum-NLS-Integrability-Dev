/- Supporting concrete adapter; independent semantic acceptance is pending.
See NlsBirkhoffAdapter.NOTES.md and its exact compiler receipts. -/
import LiebLiniger.FixedPeriod.Conditional.NlsBirkhoffAdapterPoisson
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization
import NlsGge.Atomic.G6.G6002

/-! The accepted NLS map, packaged for the LLFP unit-period contract.
Provider source pin: `5f82a1b1c`. No new mathematical premise is added. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.SpectralFoundations
open NlsGge.ThirdConsultation.PDE NlsGge.GKDefinitionDesign
open LiebLiniger.FixedPeriod.Quantum
open scoped ENNReal ComplexConjugate

private theorem nls_actual_forward (u : PhysicalL2) :
    seqToLp38 (actualBirkhoffInput38.Φ u) (actualBirkhoffInput38.Φ_mem_zero u) =
      physicalBirkhoff u := by
  apply lp.ext
  funext n
  exact actualBirkhoffTop38_Phi u n

/-- The single accepted NLS map on its actual Hilbert carriers. The forward
map comes from `actualBirkhoffInput38`; the inverse is its earned literal inverse. -/
def Phi_actual : PhysicalL2 ≃ LLFPBirkhoffCoordinates where
  toFun u := seqToLp38 (actualBirkhoffInput38.Φ u) (actualBirkhoffInput38.Φ_mem_zero u)
  invFun := physicalInverseBirkhoff
  left_inv u := by
    dsimp only
    rw [nls_actual_forward]
    exact G6013.2.2.2.2.1 u
  right_inv z := by
    dsimp only
    rw [nls_actual_forward]
    exact G6013.2.2.2.2.2 z

/-- Packaging changes no coordinate, phase, scale or index. -/
theorem Phi_actual_apply (u : PhysicalL2) : Phi_actual u = physicalBirkhoff u :=
  nls_actual_forward u

/-- The inverse is the accepted physical inverse on all of `ell²`. -/
theorem Phi_actual_symm_apply (z : LLFPBirkhoffCoordinates) :
    Phi_actual.symm z = physicalInverseBirkhoff z := rfl

/-- BK1, forward analyticity on physical `L²`. -/
theorem Phi_actual_analytic : AnalyticOnNhd ℝ (⇑Phi_actual) Set.univ := by
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  rw [he]
  exact G6014.2.2.1

/-- BK1, inverse analyticity on the sequence Hilbert carrier. -/
theorem Phi_actual_analytic_symm : AnalyticOnNhd ℝ (⇑Phi_actual.symm) Set.univ :=
  G6014.2.2.2.1

/-- BK2, mass with no factor of two and no regularity premise. -/
theorem Phi_actual_mass (u : PhysicalL2) : ‖Phi_actual u‖ = ‖u‖ := by
  rw [Phi_actual_apply]
  exact (G6014.2.2.2.2.2.2.1 u).2.2

/-- BK4, the retained minus-reflected Fourier derivative. -/
theorem Phi_actual_fderiv_zero (h : PhysicalL2) :
    fderiv ℝ (⇑Phi_actual) 0 h = reflectedFourierL2 h := by
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  rw [he, G6014.2.2.2.2.2.2.2]
  rfl

/-- The retained reflection and minus sign, evaluated at each Fourier label. -/
theorem Phi_actual_fderiv_zero_coord (h : PhysicalL2) (n : ℤ) :
    (fderiv ℝ (⇑Phi_actual) 0 h) n = -physicalFourier h (-n) := by
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  rw [he]
  exact G6028.2.2.2.2 h n

/-- Both sequence maps have the same zero junk values off `ell²`. -/
theorem Phi_actual_seq : LLFPBirkhoffSeq Phi_actual = actualBirkhoffInput38.T := by
  classical
  funext x
  change LLFPBirkhoffSeq Phi_actual x = actualT38 x
  by_cases hx : Memℓp x 2
  · unfold LLFPBirkhoffSeq actualT38
    rw [dite_eq_left hx, dite_eq_left ((mem_seqSobolev38_zero_iff x).2 hx), Phi_actual_apply]
    rfl
  · unfold LLFPBirkhoffSeq actualT38
    rw [dite_eq_right hx, dite_eq_right (fun h => hx ((mem_seqSobolev38_zero_iff x).1 h))]

/-- Inverse sequence packaging, including its totalized junk values. -/
theorem Phi_actual_seqInv : LLFPBirkhoffSeqInv Phi_actual = actualBirkhoffInput38.Tinv := by
  classical
  funext z
  change LLFPBirkhoffSeqInv Phi_actual z = actualTinv38 z
  by_cases hz : Memℓp z 2
  · unfold LLFPBirkhoffSeqInv actualTinv38
    rw [dite_eq_left hz, dite_eq_left ((mem_seqSobolev38_zero_iff z).2 hz)]
    rfl
  · unfold LLFPBirkhoffSeqInv actualTinv38
    rw [dite_eq_right hz, dite_eq_right (fun h => hz ((mem_seqSobolev38_zero_iff z).1 h))]

/-- BK5, integer Sobolev restrictions of this same physical map. -/
theorem Phi_actual_sobolev : LLFPBirkhoffSobolev Phi_actual where
  mapsTo m _ x hx := by
    rw [Phi_actual_seq]
    exact actualBirkhoffInput38.mapsTo_T m x hx
  mapsTo_inv m _ z hz := by
    rw [Phi_actual_seqInv]
    exact actualBirkhoffInput38.mapsTo_Tinv m z hz
  analytic m hm := by
    apply AnalyticOnNhd.congr isOpen_univ (actualBirkhoffInput38.analytic_T m)
    intro x _
    apply Subtype.ext
    exact (congrFun Phi_actual_seq (carrierCoe38 (m : ℝ) x)).symm

  analytic_inv m hm := by
    apply AnalyticOnNhd.congr isOpen_univ (actualBirkhoffInput38.analytic_Tinv m)
    intro x _
    apply Subtype.ext
    exact (congrFun Phi_actual_seqInv (carrierCoe38 (m : ℝ) x)).symm

/-- BK6, the actual `(2/pi)` gap action at the same spectral label. -/
theorem Phi_actual_action (u : PhysicalL2) (n : ℤ) :
    ‖(Phi_actual u : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 u n :=
  actualBirkhoffInput38.action_L2 u n

/-- Native real sequence inner products agree with the complex realification
used in the LLFP Poisson bridge. -/
theorem nls_sequence_inner_real (v w : LLFPBirkhoffCoordinates) :
    inner ℝ v w = (inner ℂ v w).re := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) v w).symm

open scoped ClosedSubmodule in
/-- Exact NLS symplectic form in the realification convention consumed by
`NlsAdapter.coordinate_brackets`; no phase, scale, or index change. -/
theorem Phi_actual_symplectic (u h k : PhysicalL2) :
    inner ℝ (Complex.I • fderiv ℝ (⇑Phi_actual) u h)
      (fderiv ℝ (⇑Phi_actual) u k) = inner ℝ (Complex.I • h) k := by
  change (inner ℂ (Complex.I • fderiv ℝ (⇑Phi_actual) u h)
    (fderiv ℝ (⇑Phi_actual) u k)).re = _
  rw [← nls_sequence_inner_real]
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  rw [he]
  exact G6028.2.2.1 u h k

/-- BK3a, the LLFP physical bracket with the exact sign `-i`. -/
theorem Phi_actual_bracket_conj (u : PhysicalL2) (j k : ℤ) :
    q4001CanonicalRealPoisson spatialMeasure (fun v : PhysicalL2 => (Phi_actual v) j)
        (fun v : PhysicalL2 => conj ((Phi_actual v) k)) u =
      if j = k then -Complex.I else 0 := by
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  obtain ⟨e, heD⟩ := (G6002 u).1
  have hsurj : Function.Surjective (fderiv ℝ (⇑Phi_actual) u) := by
    rw [he, ← heD]
    exact e.surjective
  exact (NlsAdapter.coordinate_brackets (⇑Phi_actual) u
    (Phi_actual_analytic u (Set.mem_univ u)).differentiableAt hsurj (Phi_actual_symplectic u) j k).1

/-- BK3b, all un-conjugated coordinate brackets vanish. -/
theorem Phi_actual_bracket_zz (u : PhysicalL2) (j k : ℤ) :
    q4001CanonicalRealPoisson spatialMeasure (fun v : PhysicalL2 => (Phi_actual v) j)
        (fun v : PhysicalL2 => (Phi_actual v) k) u = 0 := by
  have he : (⇑Phi_actual : PhysicalL2 → LLFPBirkhoffCoordinates) = physicalBirkhoff :=
    funext Phi_actual_apply
  obtain ⟨e, heD⟩ := (G6002 u).1
  have hsurj : Function.Surjective (fderiv ℝ (⇑Phi_actual) u) := by
    rw [he, ← heD]
    exact e.surjective
  exact (NlsAdapter.coordinate_brackets (⇑Phi_actual) u
    (Phi_actual_analytic u (Set.mem_univ u)).differentiableAt hsurj (Phi_actual_symplectic u) j k).2

/-- All fields of the existing LLFP contract, for one concrete accepted map.
This supporting theorem does not update any campaign node or acceptance ledger. -/
theorem llfp_extBirkhoffContract_of_actual : LLFPExtBirkhoffContract Phi_actual where
  toCanonicalMap :=
    { analytic := Phi_actual_analytic
      analytic_symm := Phi_actual_analytic_symm
      mass := Phi_actual_mass
      bracket_conj := Phi_actual_bracket_conj
      bracket_zz := Phi_actual_bracket_zz
      fderiv_zero := Phi_actual_fderiv_zero }
  sobolev := Phi_actual_sobolev
  action := Phi_actual_action

/-- The existing F0-006 period transport accepts this map unchanged. -/
theorem Phi_actual_period_normalization (L : ℝ) [Fact (0 < L)] :
    LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Phi_actual) :=
  LLFPF0006Conditional_normalization L Phi_actual llfp_extBirkhoffContract_of_actual

/-- The external contract has an actual witness; downstream acceptance remains
subject to the campaign's independent review and discharge protocol. -/
theorem llfp_extBirkhoffContract_nonempty :
    ∃ Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates, LLFPExtBirkhoffContract Φ :=
  ⟨Phi_actual, llfp_extBirkhoffContract_of_actual⟩

end LiebLiniger.FixedPeriod.Conditional
