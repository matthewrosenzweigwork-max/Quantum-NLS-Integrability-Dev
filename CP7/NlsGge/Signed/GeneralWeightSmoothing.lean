import NlsGge.Signed.GeneralWeightSmoothingBase
import NlsGge.Birkhoff.W04WeightedSmoothing38c

/-! # General-weight orbit smoothing, part 2 (M2 of IN-WEIGHTED-BIRKHOFF)

Generalization of `W04WeightedSmoothing38c` (core orbit argument, inclusions, `K = T - Id`,
`T`, `T⁻¹` preserve `E_s`, analytic homeomorphism) to `R : RateData`, for ANY `B : BirkhoffInput38`,
`O : OneSmoothingInput38 B`; instantiate at `actualBirkhoffInput38`, `actualOneSmoothingInput38`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace NlsGge.Birkhoff

open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Composition MeasureTheory AddCircle
open scoped Real

section Core

/-- **Abstract orbit argument (W04.02-W04.05).**  Let `F` map `h^ρ → h^ρ'` real analytically and
commute with the rotations `S_θ` on `h^ρ`.  Then `F` maps `E_σ` into `E_τ` for
`τ = σ + ρ - ρ'`, and `F : E_σ → E_τ` is real analytic.  Moreover for every `y ∈ E_σ`, with
`w = √a_n ⟨n⟩^{-(σ+ρ)}` and `ι y` the weighted orbit vector, the orbit `θ ↦ F (S_θ x)` lies in
`A_w(h^ρ')` and has `A_w`-norm `‖F x‖_{E_τ}`. -/
theorem weighted_smoothing_coreG38 (R : RateData) (ρ ρ' σ τ : ℝ)
    (hτ : τ = σ + ρ - ρ') (F : (ℤ → ℂ) → (ℤ → ℂ))
    (hmem : ∀ x ∈ seqSobolev38 ρ, F x ∈ seqSobolev38 ρ')
    (han : AnalyticOnNhd ℝ (carrierMap38 ρ ρ' F hmem) Set.univ)
    (hequi : ∀ x ∈ seqSobolev38 ρ, ∀ θ : ℝ, F (rotSeq38 θ x) = rotSeq38 θ (F x)) :
    ∃ hF : ∀ x ∈ seqEG38 R σ, F x ∈ seqEG38 R τ,
      AnalyticOnNhd ℝ (eMapG38 R σ τ F hF) Set.univ ∧
      ∀ y : ECarrierG38 R σ,
        MemAw (orbitWeightG38 R (σ + ρ - 1))
          (hMap38 ρ ρ' F hmem ∘ synth (orbitWeightG38 R (σ + ρ - 1))
            (orbitCLMG38 R (σ + ρ - 1) ρ σ (by ring) y)) ∧
        awNorm (orbitWeightG38 R (σ + ρ - 1))
          (hMap38 ρ ρ' F hmem ∘ synth (orbitWeightG38 R (σ + ρ - 1))
            (orbitCLMG38 R (σ + ρ - 1) ρ σ (by ring) y)) = ‖eMapG38 R σ τ F hF y‖ := by
  set s : ℝ := σ + ρ - 1 with hs
  have hσ : s + 1 - ρ = σ := by rw [hs]; ring
  have hτ' : s + 1 - ρ' = τ := by rw [hs, hτ]; ring
  have hw := orbitWeightG38_admissible R s
  have hFh := analytic_hMap38 ρ ρ' F hmem han
  obtain ⟨-, hcomp, hsynth⟩ := composition_analytic hw (isOpen_univ) hFh
  have hrange : ∀ g : Model (HC38 ρ), g ∈ rangeSet (orbitWeightG38 R s) (Set.univ : Set (HC38 ρ)) :=
    fun g θ => Set.mem_univ _
  -- the composite map
  set K : ECarrierG38 R σ → ECarrierG38 R τ := fun y =>
    modeCLMG38 R s ρ' τ hτ' (compMap hw (hMap38 ρ ρ' F hmem) (orbitCLMG38 R s ρ σ hσ y)) with hK
  have hKan : AnalyticOnNhd ℝ K Set.univ := by
    have h1 : AnalyticOnNhd ℝ (orbitCLMG38 R s ρ σ hσ) Set.univ :=
      (orbitCLMG38 R s ρ σ hσ).analyticOnNhd _
    have h2 : AnalyticOnNhd ℝ (modeCLMG38 R s ρ' τ hτ') Set.univ :=
      (modeCLMG38 R s ρ' τ hτ').analyticOnNhd _
    have h3 := hcomp.comp h1 (fun y _ => hrange _)
    exact h2.comp h3 (fun _ _ => Set.mem_univ _)
  -- key identity on each orbit
  have key : ∀ y : ECarrierG38 R σ,
      (∀ t : ℝ, synth (orbitWeightG38 R s)
        (compMap hw (hMap38 ρ ρ' F hmem) (orbitCLMG38 R s ρ σ hσ y)) ((t : ℝ) : AddCircle (1 : ℝ)) =
        hMk38 ρ' (rotSeq38 (2 * π * t) (F (eCoeG38 R σ y)))
          (rotSeq38_mem ρ' _ (hmem _ (seqE38_subset_seqSobolevG38 R σ ρ (eCoeG38_mem R σ y))))) := by
    intro y t
    have hx := eCoeG38_mem R σ y
    have hxρ := seqE38_subset_seqSobolevG38 R σ ρ hx
    obtain ⟨-, hs2⟩ := hsynth _ (hrange (orbitCLMG38 R s ρ σ hσ y))
    have h1 := congrFun hs2 ((t : ℝ) : AddCircle (1 : ℝ))
    simp only [Function.comp_apply] at h1
    rw [h1, orbitCLMG38_apply, synth_orbitMkG38 R s ρ σ hσ _ hx t]
    refine hExt38 ρ' fun m => ?_
    change F (rotSeq38 (2 * π * t) (eCoeG38 R σ y)) m = rotSeq38 (2 * π * t) (F (eCoeG38 R σ y)) m
    rw [hequi _ hxρ]
  have hcoe : ∀ y : ECarrierG38 R σ, eCoeG38 R τ (K y) = F (eCoeG38 R σ y) := fun y =>
    eCoe_modeCLM_of_orbit_synthG38 R s ρ' τ hτ' _ _
      (hmem _ (seqE38_subset_seqSobolevG38 R σ ρ (eCoeG38_mem R σ y))) (key y)
  have hF : ∀ x ∈ seqEG38 R σ, F x ∈ seqEG38 R τ := by
    intro x hx
    have := eCoeG38_mem R τ (K (eMkG38 R σ x hx))
    rwa [hcoe, eCoeG38_mk] at this
  have hKeq : eMapG38 R σ τ F hF = K := by
    funext y
    refine eExtG38 R τ ?_
    rw [eCoe38_eMapG38, hcoe]
  refine ⟨hF, ?_, fun y => ?_⟩
  · rw [hKeq]; exact hKan
  · obtain ⟨hmemAw, -⟩ := hsynth _ (hrange (orbitCLMG38 R s ρ σ hσ y))
    refine ⟨hmemAw, ?_⟩
    rw [hKeq]
    have hsyn := hsynth _ (hrange (orbitCLMG38 R s ρ σ hσ y))
    rw [← hsyn.2, awNorm_synth hw]
    exact norm_eq_of_orbit_synthG38 R s ρ' τ hτ' _ _
      (hmem _ (seqE38_subset_seqSobolevG38 R σ ρ (eCoeG38_mem R σ y))) (key y)

end Core

section Incl

variable (R : RateData)

theorem fullModeWeight_antiG38 {s s' : ℝ} (h : s ≤ s') (n : ℤ) :
    rateWeight R s' n ≤ rateWeight R s n := by
  unfold rateWeight
  refine mul_le_mul_of_nonneg_left ?_ (R.pos n).le
  exact Real.rpow_le_rpow_of_exponent_le (japaneseBracket_one_le n) (by linarith)

theorem seqEG38_mono {s s' : ℝ} (h : s ≤ s') {x : ℤ → ℂ} (hx : x ∈ seqEG38 R s) :
    x ∈ seqEG38 R s' := by
  rw [mem_seqEG38_iff] at hx ⊢
  exact Summable.of_nonneg_of_le (fun n => mul_nonneg (rateWeight_pos R s' n).le (sq_nonneg _))
    (fun n => mul_le_mul_of_nonneg_right (fullModeWeight_antiG38 R h n) (sq_nonneg _)) hx

/-- The inclusion `E_s ↪ E_{s'}` is a contraction. -/
theorem norm_eIncl_leG38 {s s' : ℝ} (h : s ≤ s') (y : ECarrierG38 R s) :
    ‖eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx) y‖ ≤ ‖y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_eCarrierG38, norm_sq_eCarrierG38]
  have e : ∀ n, eCoeG38 R s' (eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx) y) n = eCoeG38 R s y n := fun n => by
    rw [eCoe38_eMapG38]; rfl
  simp only [e]
  have hy : Summable fun n : ℤ => rateWeight R s n * ‖eCoeG38 R s y n‖ ^ 2 :=
    (mem_seqEG38_iff R s _).1 (eCoeG38_mem R s y)
  have hy' : Summable fun n : ℤ => rateWeight R s' n * ‖eCoeG38 R s y n‖ ^ 2 :=
    (mem_seqEG38_iff R s' _).1 (seqEG38_mono R h (eCoeG38_mem R s y))
  refine Summable.tsum_le_tsum (fun n => ?_) hy' hy
  exact mul_le_mul_of_nonneg_right (fullModeWeight_antiG38 R h n) (sq_nonneg _)

/-- The inclusion `E_s ↪ E_{s'}` for `s ≤ s'`, a real-linear contraction. -/
def eInclCLMG38 {s s' : ℝ} (h : s ≤ s') : ECarrierG38 R s →L[ℝ] ECarrierG38 R s' :=
  LinearMap.mkContinuous
    { toFun := eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx)
      map_add' := fun y z => eExtG38 R s' (funext fun n => by
        rw [eCoe38_eMapG38, eAdd_applyG38 R s', eCoe38_eMapG38, eCoe38_eMapG38]
        exact eAdd_applyG38 R s y z n)
      map_smul' := fun a y => eExtG38 R s' (funext fun n => by
        show eCoeG38 R s' (eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx) (a • y)) n =
          eCoeG38 R s' (a • eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx) y) n
        rw [eCoe38_eMapG38, eSmul_applyG38 R s', eCoe38_eMapG38]
        exact eSmul_applyG38 R s a y n) }
    1 (fun y => by
      rw [one_mul]
      exact norm_eIncl_leG38 R h y)

theorem eCoe38_eInclCLMG38 {s s' : ℝ} (h : s ≤ s') (y : ECarrierG38 R s) :
    eCoeG38 R s' (eInclCLMG38 R h y) = eCoeG38 R s y := by
  funext n
  show eCoeG38 R s' (eMapG38 R s s' id (fun _ hx => seqEG38_mono R h hx) y) n = _
  rw [eCoe38_eMapG38]; rfl


end Incl

namespace BirkhoffInput38

/-- **W04.04 (existence form).** `K = T - Id : E_s → E_{s-1}` is well defined and real analytic. -/
theorem weighted_K_existsG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    ∃ hF : ∀ x ∈ seqEG38 R s, B.T x - x ∈ seqEG38 R (s - 1),
      AnalyticOnNhd ℝ (eMapG38 R s (s - 1) (fun y => B.T y - y) hF) Set.univ := by
  obtain ⟨hF, han, -⟩ := weighted_smoothing_coreG38 R ((1 : ℕ) : ℝ) ((1 + 1 : ℕ) : ℝ) s (s - 1)
    (by push_cast; ring) (fun y => B.T y - y) (O.smooth_T 1 le_rfl) (O.analytic_smooth_T 1 le_rfl)
    (B.K_equivariant38)
  exact ⟨hF, han⟩

/-- **W04.06 (existence form).** `T⁻¹ - Id : E_s → E_{s-1}` is well defined and real analytic. -/
theorem weighted_Kinv_existsG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    ∃ hF : ∀ x ∈ seqEG38 R s, B.Tinv x - x ∈ seqEG38 R (s - 1),
      AnalyticOnNhd ℝ (eMapG38 R s (s - 1) (fun y => B.Tinv y - y) hF) Set.univ := by
  obtain ⟨hF, han, -⟩ := weighted_smoothing_coreG38 R ((1 : ℕ) : ℝ) ((1 + 1 : ℕ) : ℝ) s (s - 1)
    (by push_cast; ring) (fun y => B.Tinv y - y) (O.smooth_Tinv 1 le_rfl)
    (O.analytic_smooth_Tinv 1 le_rfl) (B.Kinv_equivariant38)
  exact ⟨hF, han⟩

/-- **W04 (i), membership.** `K x = T x - x ∈ E_{s-1}` for `x ∈ E_s`, every real `s`. -/
theorem K_mem_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    ∀ x ∈ seqEG38 R s, B.T x - x ∈ seqEG38 R (s - 1) :=
  (B.weighted_K_existsG38 O R s).choose

/-- **W04 (i), analyticity.** `K : E_s → E_{s-1}` is real analytic (on all of `E_s`), every real `s`. -/
theorem analytic_K_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (eMapG38 R s (s - 1) (fun y => B.T y - y) (B.K_mem_EG38 O R s)) Set.univ :=
  (B.weighted_K_existsG38 O R s).choose_spec

/-- **W04 (ii), membership.** `T⁻¹ x - x ∈ E_{s-1}` for `x ∈ E_s`, every real `s`. -/
theorem Kinv_mem_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    ∀ x ∈ seqEG38 R s, B.Tinv x - x ∈ seqEG38 R (s - 1) :=
  (B.weighted_Kinv_existsG38 O R s).choose

/-- **W04 (ii), analyticity.** `T⁻¹ - Id : E_s → E_{s-1}` is real analytic, every real `s`. -/
theorem analytic_Kinv_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (eMapG38 R s (s - 1) (fun y => B.Tinv y - y) (B.Kinv_mem_EG38 O R s))
      Set.univ :=
  (B.weighted_Kinv_existsG38 O R s).choose_spec

/-! ### `T` and `T⁻¹` preserve `E_s`; `T` is a global analytic diffeomorphism of `E_s` -/

theorem T_mem_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) : ∀ x ∈ seqEG38 R s, B.T x ∈ seqEG38 R s := by
  intro x hx
  have h1 := seqEG38_mono R (by linarith : s - 1 ≤ s) (B.K_mem_EG38 O R s x hx)
  have h2 : x + (B.T x - x) ∈ weightedSubmodule (rateWeight R s) :=
    Submodule.add_mem _ hx h1
  rwa [add_sub_cancel] at h2

theorem Tinv_mem_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) : ∀ x ∈ seqEG38 R s, B.Tinv x ∈ seqEG38 R s := by
  intro x hx
  have h1 := seqEG38_mono R (by linarith : s - 1 ≤ s) (B.Kinv_mem_EG38 O R s x hx)
  have h2 : x + (B.Tinv x - x) ∈ weightedSubmodule (rateWeight R s) :=
    Submodule.add_mem _ hx h1
  rwa [add_sub_cancel] at h2

theorem eMap_T_eqG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    eMapG38 R s s B.T (B.T_mem_EG38 O R s) = fun y =>
      y + eInclCLMG38 R (by linarith : s - 1 ≤ s)
        (eMapG38 R s (s - 1) (fun z => B.T z - z) (B.K_mem_EG38 O R s) y) := by
  funext y
  refine eExtG38 R s (funext fun n => ?_)
  rw [eCoe38_eMapG38, eAdd_applyG38, eCoe38_eInclCLMG38, eCoe38_eMapG38]
  simp only [Pi.sub_apply]
  ring

theorem eMap_Tinv_eqG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    eMapG38 R s s B.Tinv (B.Tinv_mem_EG38 O R s) = fun y =>
      y + eInclCLMG38 R (by linarith : s - 1 ≤ s)
        (eMapG38 R s (s - 1) (fun z => B.Tinv z - z) (B.Kinv_mem_EG38 O R s) y) := by
  funext y
  refine eExtG38 R s (funext fun n => ?_)
  rw [eCoe38_eMapG38, eAdd_applyG38, eCoe38_eInclCLMG38, eCoe38_eMapG38]
  simp only [Pi.sub_apply]
  ring

/-- `T : E_s → E_s` is real analytic. -/
theorem analytic_T_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (eMapG38 R s s B.T (B.T_mem_EG38 O R s)) Set.univ := by
  rw [B.eMap_T_eqG38 O R s]
  exact analyticOnNhd_id.add (((eInclCLMG38 R (by linarith : s - 1 ≤ s)).analyticOnNhd _).comp
    (B.analytic_K_EG38 O R s) (fun _ _ => Set.mem_univ _))

/-- `T⁻¹ : E_s → E_s` is real analytic. -/
theorem analytic_Tinv_EG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (eMapG38 R s s B.Tinv (B.Tinv_mem_EG38 O R s)) Set.univ := by
  rw [B.eMap_Tinv_eqG38 O R s]
  exact analyticOnNhd_id.add (((eInclCLMG38 R (by linarith : s - 1 ≤ s)).analyticOnNhd _).comp
    (B.analytic_Kinv_EG38 O R s) (fun _ _ => Set.mem_univ _))

/-- **W04.06.** The restrictions of `T` and `T⁻¹` to `E_s` are mutually inverse (already true on
`h⁰ ⊇ E_s`). -/
theorem Tinv_T_EG38 (B : BirkhoffInput38) (R : RateData) (s : ℝ)
    {x : ℤ → ℂ} (hx : x ∈ seqEG38 R s) : B.Tinv (B.T x) = x :=
  B.left_inv x (seqE38_subset_seqSobolevG38 R s 0 hx)

theorem T_Tinv_EG38 (B : BirkhoffInput38) (R : RateData) (s : ℝ)
    {x : ℤ → ℂ} (hx : x ∈ seqEG38 R s) : B.T (B.Tinv x) = x :=
  B.right_inv x (seqE38_subset_seqSobolevG38 R s 0 hx)

/-- **W04 (iii).** `T` is a global analytic diffeomorphism of `E_s` onto itself, for every real
`s`: a homeomorphism of `ECarrierG38 R s` extending `T` on sequences (`weightedHomeoEG38_apply`),
which is real analytic together with its inverse (`analytic_weightedHomeoEG38`,
`analytic_weightedHomeoEG38_symm`). -/
def weightedHomeoEG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) : ECarrierG38 R s ≃ₜ ECarrierG38 R s where
  toFun := eMapG38 R s s B.T (B.T_mem_EG38 O R s)
  invFun := eMapG38 R s s B.Tinv (B.Tinv_mem_EG38 O R s)
  left_inv := fun y => eExtG38 R s (by
    rw [eCoe38_eMapG38, eCoe38_eMapG38]
    exact B.Tinv_T_EG38 R s (eCoeG38_mem R s y))
  right_inv := fun y => eExtG38 R s (by
    rw [eCoe38_eMapG38, eCoe38_eMapG38]
    exact B.T_Tinv_EG38 R s (eCoeG38_mem R s y))
  continuous_toFun := (B.analytic_T_EG38 O R s).continuous
  continuous_invFun := (B.analytic_Tinv_EG38 O R s).continuous

theorem weightedHomeoEG38_apply (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) (y : ECarrierG38 R s) :
    eCoeG38 R s (B.weightedHomeoEG38 O R s y) = B.T (eCoeG38 R s y) := by
  show eCoeG38 R s (eMapG38 R s s B.T (B.T_mem_EG38 O R s) y) = _
  rw [eCoe38_eMapG38]

theorem weightedHomeoEG38_symm_apply (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) (y : ECarrierG38 R s) :
    eCoeG38 R s ((B.weightedHomeoEG38 O R s).symm y) = B.Tinv (eCoeG38 R s y) := by
  show eCoeG38 R s (eMapG38 R s s B.Tinv (B.Tinv_mem_EG38 O R s) y) = _
  rw [eCoe38_eMapG38]

theorem analytic_weightedHomeoEG38 (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (B.weightedHomeoEG38 O R s) Set.univ :=
  B.analytic_T_EG38 O R s

theorem analytic_weightedHomeoEG38_symm (B : BirkhoffInput38) (O : OneSmoothingInput38 B)
    (R : RateData) (s : ℝ) :
    AnalyticOnNhd ℝ (B.weightedHomeoEG38 O R s).symm Set.univ :=
  B.analytic_Tinv_EG38 O R s


end BirkhoffInput38

end NlsGge.Birkhoff
