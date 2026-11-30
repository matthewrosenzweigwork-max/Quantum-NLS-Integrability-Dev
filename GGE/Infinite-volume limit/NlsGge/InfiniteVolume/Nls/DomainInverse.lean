import NlsGge.InfiniteVolume.Nls.Domain
import NlsGge.InfiniteVolume.Nls.BorelClass
import NlsGge.InfiniteVolume.Probability.BorelInverse

/-!
# NS-03 deterministic part (supporting lemma for NS-13)

Everything in thm:NS-03 except the canonical-law mass-one clause: Borel domain, Borel bijection
`e₀ : 𝒫 → 𝒟` with Borel inverse (trace σ-algebras), pointwise inverse identities.  Source proof:
Lusin–Souslin (PB-10) for the continuous restricted `e₀` (NS-06) on the Borel class with
injective evaluation (NS-07).  The mass-one clause is NOT covered (blocked, canonical law).
-/

noncomputable section
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

theorem borel_domain_and_trajectory_inverse_noMass
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a) (ha₁ : a < p - 1) :
    MeasurableSet (canonicalDomain p a b) ∧
    Set.InjOn (evaluate 0) (borelPathClass p a b) ∧
    Measurable (fun u : borelPathClass p a b =>
      (⟨evaluate 0 u.1, u.1, u.2, rfl⟩ : canonicalDomain p a b)) ∧
    Measurable (fun v : canonicalDomain p a b => trajectory p a b v.1) ∧
    (∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v) ∧
    (∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u) := by
  obtain ⟨hmeas, -, -, -, hinj⟩ :=
    measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha₀ ha₁
  have hinj0 := hinj 0
  have hcont : Continuous (evaluate 0) :=
    continuous_evaluate.comp (continuous_const.prodMk continuous_id)
  haveI : PolishSpace SmoothNlsPath := SmoothNlsPath.polishSpace_smoothNlsPath
  haveI : PolishSpace SmoothLocal := SmoothField.polishSpace_smoothLocal
  obtain ⟨hD, g, hg, hg1, hg2⟩ := (Probability.borel_image_and_inverse_of_injOn.1)
    SmoothNlsPath SmoothLocal (borelPathClass p a b) hmeas (evaluate 0) hcont hinj0
  have h5 : ∀ v ∈ canonicalDomain p a b,
      trajectory p a b v ∈ borelPathClass p a b ∧ evaluate 0 (trajectory p a b v) = v := by
    intro v hv
    unfold trajectory
    rw [dif_pos hv]
    exact Classical.choose_spec hv
  have h6 : ∀ u ∈ borelPathClass p a b, trajectory p a b (evaluate 0 u) = u := fun u hu =>
    hinj0 (h5 _ ⟨u, hu, rfl⟩).1 hu (h5 _ ⟨u, hu, rfl⟩).2
  refine ⟨hD, hinj0, ?_, ?_, h5, h6⟩
  · exact (hcont.measurable.comp measurable_subtype_coe).subtype_mk
  · have : (fun v : canonicalDomain p a b => trajectory p a b v.1) = fun v => (g v).1 := by
      funext v
      have hv := h5 v.1 v.2
      exact hinj0 hv.1 (g v).2 (hv.2.trans (hg2 v).symm)
    rw [this]
    exact measurable_subtype_coe.comp hg

/-- Unique preimage: on the domain, `trajectory v` is the only class member with time-zero field `v`. -/
theorem trajectory_eq_of_mem (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a)
    (ha₁ : a < p - 1) (u : SmoothNlsPath) (hu : u ∈ borelPathClass p a b) (v : SmoothLocal)
    (hv : evaluate 0 u = v) : trajectory p a b v = u := by
  obtain ⟨-, -, -, -, -, h6⟩ := borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  rw [← hv]
  exact h6 u hu

/-- Off the domain `trajectory` is the zero path (definitional). -/
theorem trajectory_of_not_mem (p a b : ℝ) (v : SmoothLocal)
    (hv : v ∉ canonicalDomain p a b) : trajectory p a b v = zeroNlsPath := by
  unfold trajectory
  rw [dif_neg hv]

theorem measurable_trajectory (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha₀ : p / 2 < a)
    (ha₁ : a < p - 1) : Measurable (trajectory p a b) := by
  obtain ⟨hD, -, -, hT, -⟩ := borel_domain_and_trajectory_inverse_noMass p a b hp hb ha₀ ha₁
  refine measurable_of_restrict_of_restrict_compl hD hT ?_
  have : (canonicalDomain p a b)ᶜ.domRestrict (trajectory p a b) =
      fun _ => zeroNlsPath := by
    funext v
    have hv : (v : SmoothLocal) ∉ canonicalDomain p a b := v.2
    show trajectory p a b v.1 = zeroNlsPath
    unfold trajectory
    rw [dif_neg hv]
  rw [this]
  exact measurable_const

end NlsGge.InfiniteVolume.Nls
