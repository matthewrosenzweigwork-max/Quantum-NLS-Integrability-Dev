import NlsGge.Signed.Retained.BirkhoffIdentification
import NlsGge.Atomic.G6.G6028
import NlsGge.Atomic.G6.G6035
import NlsGge.Atomic.KST.KST065
import NlsGge.GK38.ActionReal
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.ThirdConsultation.G6.Round5

/-!
# IN-BIRKHOFF transport clauses (helper lemmas; NOT the IN-BIRKHOFF theorem)

CP7 hard-chain helper file, round 23.  Each lemma is a clause of the (not yet approved) probe

`NlsGge.GKDefinitionDesign.physicalBirkhoff` (= `D.Phi` for every `PhysicalLocalFamily D`, see
`NlsGge.Signed.Retained.physicalBirkhoff_eq_Phi`), its inverse `physicalInverseBirkhoff` and the
Sobolev restrictions `birkhoffSobolev m` / `inverseBirkhoffSobolev m`.  No new hypotheses.

* B0 (`L²` bijection): `G6013`.
* B1 (every `m : ℕ`): `m = 0` from the level-zero analyticity lemmas of `BirkhoffIdentification` and
  `birkhoffSobolev_inverse_compatible_all 0`; `m ≥ 1` from `G6027`.
* B2 (canonical): `G6028` (real form `⟪i dΦ h, dΦ k⟫_ℝ = ⟪i h, k⟫_ℝ`), rewritten to `Im ⟪·,·⟫_ℂ`.
* B3 (`d₀Φ` = reflected signed Fourier): `G6028`.
* B4 (`Q₂ ∘ Φ⁻¹` depends only on `|z_n|`): `G6035` (`coordinateActionsPositive` depends on `|z_n|`).
* B5 (mass) and B6 (action): `G6028`.
* B7 (finite support ⇒ smooth finite-gap preimage): `birkhoffSobolev_inverse_compatible_all k`
  (all `k`), `KST065S.smooth_of_mem`, `action_zero_iff_closed38`, B6.
-/

set_option autoImplicit false

open NlsGge.Pilot NlsGge.Birkhoff NlsGge.GKDefinitionDesign NlsGge.ThirdConsultation
open NlsGge.Atomic.Common NlsGge.Sobolev38 NlsGge.SpectralFoundations NlsGge.GK38

namespace NlsGge.Signed.Retained.BirkhoffClauses

/-- B0: `Φ⁻¹` is a two-sided inverse of `Φ` on `L²` (order `m = 0`). -/
theorem clauseB0 :
    Function.LeftInverse physicalInverseBirkhoff physicalBirkhoff ∧
      Function.RightInverse physicalInverseBirkhoff physicalBirkhoff :=
  ⟨G6013.2.2.2.2.1, G6013.2.2.2.2.2⟩

/-- B1 at `m = 0`. -/
theorem clauseB1_zero :
    AnalyticOnNhd ℝ (birkhoffSobolev 0) Set.univ ∧
      AnalyticOnNhd ℝ (inverseBirkhoffSobolev 0) Set.univ ∧
      Function.LeftInverse (inverseBirkhoffSobolev 0) (birkhoffSobolev 0) ∧
      Function.RightInverse (inverseBirkhoffSobolev 0) (birkhoffSobolev 0) ∧
      (∀ u : PhysicalSobolev38 ((0 : ℕ) : ℝ),
        sequenceSobolevEmbed 0 (birkhoffSobolev 0 u) =
          physicalBirkhoff (physicalSobolevEmbed 0 u)) ∧
      (∀ z : SobolevCarrier38 ((0 : ℕ) : ℝ),
        physicalSobolevEmbed 0 (inverseBirkhoffSobolev 0 z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed 0 z)) := by
  obtain ⟨hl, hr, hf, hi⟩ := birkhoffSobolev_inverse_compatible_all 0
  exact ⟨birkhoffSobolev_zero_analytic, inverseBirkhoffSobolev_zero_analytic, hl, hr,
    fun u => (hf u).2, fun z => (hi z).2⟩

/-- B1 for every order `m : ℕ`. -/
theorem clauseB1 (m : ℕ) :
    AnalyticOnNhd ℝ (birkhoffSobolev m) Set.univ ∧
      AnalyticOnNhd ℝ (inverseBirkhoffSobolev m) Set.univ ∧
      Function.LeftInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      Function.RightInverse (inverseBirkhoffSobolev m) (birkhoffSobolev m) ∧
      (∀ u : PhysicalSobolev38 (m : ℝ),
        sequenceSobolevEmbed m (birkhoffSobolev m u) =
          physicalBirkhoff (physicalSobolevEmbed m u)) ∧
      (∀ z : SobolevCarrier38 (m : ℝ),
        physicalSobolevEmbed m (inverseBirkhoffSobolev m z) =
          physicalInverseBirkhoff (sequenceSobolevEmbed m z)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact clauseB1_zero
  · obtain ⟨ha, hai, hl, hr, hf, hi⟩ := G6027 m hm
    exact ⟨ha, hai, hl, hr, fun u => (hf u).2, fun z => (hi z).2⟩

/-- `⟪i a, b⟫_ℝ = Im ⟪a, b⟫_ℂ` on `ℓ²(ℤ)`. -/
theorem real_inner_I_smul_eq_im_lp (a b : lp (fun _ : ℤ => ℂ) 2) :
    inner ℝ ((Complex.I : ℂ) • a) b = (inner ℂ a b).im := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ),
    inner_smul_left]
  simp [Complex.mul_re]

/-- `⟪i a, b⟫_ℝ = Im ⟪a, b⟫_ℂ` on `L²(ℝ/ℤ)`. -/
theorem real_inner_I_smul_eq_im_L2 (a b : PhysicalL2) :
    inner ℝ ((Complex.I : ℂ) • a) b = (inner ℂ a b).im := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two (𝕜 := ℂ),
    inner_smul_left]
  simp [Complex.mul_re]

/-- B2: the real derivative of `Φ` preserves `ω(ξ, η) = Im ⟪ξ, η⟫`. -/
theorem clauseB2 (u ξ η : PhysicalL2) :
    (inner ℂ (fderiv ℝ physicalBirkhoff u ξ) (fderiv ℝ physicalBirkhoff u η)).im =
      (inner ℂ ξ η).im := by
  have h := G6028.2.2.1 u ξ η
  rw [real_inner_I_smul_eq_im_lp, real_inner_I_smul_eq_im_L2] at h
  exact h

/-- B3: `(d₀Φ ξ)_n = -ξ̂(-n)`. -/
theorem clauseB3 (ξ : PhysicalL2) (n : ℤ) :
    fderiv ℝ physicalBirkhoff 0 ξ n = -physicalFourier (ξ : PhysicalCircle → ℂ) (-n) :=
  G6028.2.2.2.2 ξ n

/-- B4: `Q₂ ∘ Φ⁻¹` on `h¹` depends only on `(|z_n|)_n`. -/
theorem clauseB4 (z z' : SobolevCarrier38 ((1 : ℕ) : ℝ))
    (h : ∀ n : ℤ, ‖sequenceSobolevEmbed 1 z n‖ = ‖sequenceSobolevEmbed 1 z' n‖) :
    nlsHamiltonian (inverseBirkhoffSobolev 1 z) = nlsHamiltonian (inverseBirkhoffSobolev 1 z') := by
  have hc : ∀ n : ℤ, ‖carrierCoe38 ((1 : ℕ) : ℝ) z n‖ = ‖carrierCoe38 ((1 : ℕ) : ℝ) z' n‖ := by
    intro n
    have h1 := congrFun (sequenceSobolevEmbed_coe 1 z) n
    have h2 := congrFun (sequenceSobolevEmbed_coe 1 z') n
    rw [← h1, ← h2]
    exact h n
  have hA : coordinateActionsPositive z = coordinateActionsPositive z' := by
    apply Subtype.ext
    apply lp.ext
    funext n
    show actionWeight n * ‖carrierCoe38 ((1 : ℕ) : ℝ) z n‖ ^ 2 =
      actionWeight n * ‖carrierCoe38 ((1 : ℕ) : ℝ) z' n‖ ^ 2
    rw [hc n]
  have e1 := G6035.2.1 z
  have e2 := G6035.2.1 z'
  unfold transformedNLSHamiltonian at e1 e2
  rw [e1, e2, hA]

/-- B5: mass `‖u‖² = ∑ |Φ(u)_n|²`. -/
theorem clauseB5 (u : PhysicalL2) :
    HasSum (fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2) (‖u‖ ^ 2) := by
  have he : (fun n : ℤ => actualGapActionAllE02_38 u n) =
      fun n : ℤ => ‖physicalBirkhoff u n‖ ^ 2 :=
    funext fun n => (G6028.1 u n).2.2
  rw [← he]
  exact G6028.2.1 u

/-- B6: action normalization `I_n(u) = |Φ(u)_n|²`. -/
theorem clauseB6 (u : PhysicalL2) (n : ℤ) :
    ‖physicalBirkhoff u n‖ ^ 2 = actualGapActionAllE02_38 u n :=
  (G6028.1 u n).2.2.symm

/-- A finitely supported sequence lies in every `h^k`. -/
theorem mem_seqSobolev38_of_finite_support (z : ℤ → ℂ) (hz : (Function.support z).Finite)
    (r : ℝ) : z ∈ seqSobolev38 r := by
  rw [mem_seqSobolev38_iff]
  apply summable_of_hasFiniteSupport
  refine hz.subset ?_
  intro n hn
  simp only [Function.mem_support] at hn ⊢
  intro h0
  apply hn
  rw [h0]
  simp

/-- B7: a finitely supported sequence has a smooth finite-gap inverse image. -/
theorem clauseB7 (z : lp (fun _ : ℤ => ℂ) 2) (hz : (Function.support (z : ℤ → ℂ)).Finite) :
    KO.SmoothPhysical (physicalInverseBirkhoff z) ∧ finiteGap (physicalInverseBirkhoff z) := by
  constructor
  · apply NlsGge.ThirdConsultation.KST.KST065S.smooth_of_mem
    intro k
    have hk := mem_seqSobolev38_of_finite_support (z : ℤ → ℂ) hz (k : ℝ)
    have hemb : sequenceSobolevEmbed k (carrierMk38 (k : ℝ) (z : ℤ → ℂ) hk) = z := by
      apply lp.ext
      funext n
      have h1 := congrFun (sequenceSobolevEmbed_coe k (carrierMk38 (k : ℝ) (z : ℤ → ℂ) hk)) n
      rw [h1, carrierCoe38_mk]
    have h := ((birkhoffSobolev_inverse_compatible_all k).2.2.2
      (carrierMk38 (k : ℝ) (z : ℤ → ℂ) hk)).1
    rw [hemb] at h
    exact h
  · unfold finiteGap
    refine hz.subset ?_
    intro n hn
    simp only [Set.mem_ofPred_eq] at hn
    simp only [Function.mem_support]
    intro h0
    apply hn
    apply (action_zero_iff_closed38 (physicalInverseBirkhoff z) n).1
    rw [← clauseB6, clauseB0.2 z, h0]
    simp

end NlsGge.Signed.Retained.BirkhoffClauses
