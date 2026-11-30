import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
Generic finite insertion of compact Gevrey cutoffs between two prescribed endpoints.
This is the geometric step in the harmonic-lifting paragraph of `proof:ST-07`;
it makes no harmonicity, commutator, or localization estimate an assumption.
-/

set_option autoImplicit false
open scoped Topology
open Filter Set NlsGge.InfiniteVolume.Analysis
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization

/-- Insert one cutoff without changing either endpoint or its positive padding. -/
theorem insert_gevrey_cutoff {σ : ℝ} (hσ : 1 < σ) {χ ζ : ℝ → ℝ}
    (hχ : HasCompactSupport χ) {U : Set ℝ} (hU : IsOpen U)
    (hχU : tsupport χ ⊆ U)
    (hpad : ∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1) :
    ∃ η : ℝ → ℝ, IsGevrey σ η ∧ HasCompactSupport η ∧ tsupport η ⊆ U ∧
      (∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, η x = 1) ∧
      (∃ V ∈ 𝓝ˢ (tsupport η), ∀ x ∈ V, ζ x = 1) := by
  obtain ⟨V, hV, heq⟩ := hpad
  obtain ⟨O, hO, hχO, hOV⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨K, hK, hχK, hKO⟩ := exists_compact_between hχ (hO.inter hU)
    (subset_inter hχO hχU)
  obtain ⟨f, hf⟩ := exists_flat σ hσ
  obtain ⟨η, hηsmooth, hηcompact, hηsupp, _, hηone, hηbound⟩ :=
    hf.exists_cutoff hσ.le hK (hO.inter hU) hKO
  refine ⟨η, ⟨hηsmooth, hηbound⟩, hηcompact,
    hηsupp.trans inter_subset_right, ?_, ?_⟩
  · exact ⟨interior K, isOpen_interior.mem_nhdsSet.mpr hχK,
      fun x hx => hηone x (interior_subset hx)⟩
  · exact ⟨O, hO.mem_nhdsSet.mpr (hηsupp.trans inter_subset_left),
      fun x hx => heq x (hOV hx)⟩

/-- A prescribed padded pair admits a chain of any positive finite length.
The input and output cutoffs are literally the same functions at the endpoints. -/
theorem finite_gevrey_cutoff_chain {σ : ℝ} (hσ : 1 < σ)
    {U : Set ℝ} (hU : IsOpen U) (n : ℕ) {χ ζ : ℝ → ℝ}
    (hχG : IsGevrey σ χ) (hχ : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hζG : IsGevrey σ ζ) (hζ : HasCompactSupport ζ) (hζU : tsupport ζ ⊆ U)
    (hpad : ∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1) :
    ∃ κ : ℕ → ℝ → ℝ, κ 0 = χ ∧ κ (n + 1) = ζ ∧
      (∀ i ≤ n + 1, IsGevrey σ (κ i) ∧ HasCompactSupport (κ i) ∧ tsupport (κ i) ⊆ U) ∧
      ∀ i < n + 1, ∃ V ∈ 𝓝ˢ (tsupport (κ i)), ∀ x ∈ V, κ (i + 1) x = 1 := by
  induction n generalizing χ with
  | zero =>
    refine ⟨fun i => if i = 0 then χ else ζ, by simp, by simp, ?_, ?_⟩
    · intro i hi
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · simpa using And.intro hχG (And.intro hχ hχU)
      · simpa using And.intro hζG (And.intro hζ hζU)
    · intro i hi
      have : i = 0 := by omega
      simpa [this] using hpad
  | succ n ih =>
    obtain ⟨η, hηG, hη, hηU, hχη, hηζ⟩ := insert_gevrey_cutoff hσ hχ hU hχU hpad
    obtain ⟨κ, hκ0, hκlast, hκG, hκpad⟩ := ih hηG hη hηU hηζ
    refine ⟨fun i => match i with | 0 => χ | j + 1 => κ j, rfl, ?_, ?_, ?_⟩
    · exact hκlast
    · intro i hi
      cases i with
      | zero => exact ⟨hχG, hχ, hχU⟩
      | succ i => exact hκG i (by omega)
    · intro i hi
      cases i with
      | zero => simpa [hκ0] using hχη
      | succ i => exact hκpad i (by omega)

end NlsGge.Thermodynamic.GaussianLocalization
