import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_STONEYosida

/-! LLFP-EXT-STONE, part 7: the exponential `spectralExp G t = exp(i t G)` of a self-adjoint
operator `G`, defined as the strong limit of the bounded unitaries `exp(i t B_n)`,
`B_n = (λ_n²/2)((G - iλ_n)⁻¹ + (G + iλ_n)⁻¹) = λ_n² G (G² + λ_n²)⁻¹` (`λ_n = n + 1`).

For a spectral measure `E_G` this is `∫ e^{itλ} dE_G(λ)` (dominated convergence,
`e^{it λ n'²/(λ²+n'²)} → e^{itλ}`); Mathlib has no unbounded spectral theorem, so the limit is
taken as the definition and its existence is PROVED here (Cauchy estimate on `Dom G`
extended by density) from the bounded estimate `|e^{iθ} - 1| ≤ |θ|`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace LinearPMap
open Complex Filter Topology
namespace LiebLiniger.FixedPeriod.EXT.Stone
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local instance instNormedAlgebraRat' : NormedAlgebra ℚ (H →L[ℂ] H) :=
  NormedAlgebra.restrictScalars ℚ ℂ _

theorem expI_add_of_commute {C D : H →L[ℂ] H} (h : Commute C D) (t : ℝ) :
    expI (C + D) t = expI C t * expI D t := by
  unfold expI
  rw [smul_add, smul_add]
  exact NormedSpace.exp_add_of_commute (((h.smul_left I).smul_left t).smul_right I |>.smul_right t)

theorem cauchySeq_of_dense {A : ℕ → H →L[ℂ] H} (hA : ∀ n x, ‖A n x‖ ≤ ‖x‖) {D : Set H}
    (hD : Dense D) (hc : ∀ ψ ∈ D, CauchySeq fun n => A n ψ) (φ : H) :
    CauchySeq fun n => A n φ := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨ψ, hψ, hdist⟩ := hD.exists_dist_lt φ (show 0 < ε / 3 by positivity)
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.1 (hc ψ hψ)) (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  rw [dist_eq_norm] at h1 hdist ⊢
  have e : A m φ - A n φ = A m (φ - ψ) + (A m ψ - A n ψ) + A n (ψ - φ) := by
    rw [map_sub, map_sub]; abel
  rw [e]
  have h2 := hA m (φ - ψ)
  have h3 := hA n (ψ - φ)
  rw [norm_sub_rev ψ φ] at h3
  calc ‖A m (φ - ψ) + (A m ψ - A n ψ) + A n (ψ - φ)‖
      ≤ ‖A m (φ - ψ) + (A m ψ - A n ψ)‖ + ‖A n (ψ - φ)‖ := norm_add_le _ _
    _ ≤ ‖A m (φ - ψ)‖ + ‖A m ψ - A n ψ‖ + ‖A n (ψ - φ)‖ := by gcongr; exact norm_add_le _ _
    _ < ε := by linarith

variable {G : H →ₗ.[ℂ] H} (hG : IsSelfAdjoint G)

/-- The `n`-th bounded approximation `exp(i t B_{n+1})` of `exp(i t G)`. -/
def approxExp (n : ℕ) (t : ℝ) : H →L[ℂ] H := expI (yosida hG ((n : ℝ) + 1)) t

theorem yosida_succ_ne (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity

theorem norm_approxExp_apply (n : ℕ) (t : ℝ) (x : H) : ‖approxExp hG n t x‖ = ‖x‖ :=
  norm_expI_apply (yosida_isSelfAdjoint hG (yosida_succ_ne n)) t x

theorem norm_approxExp_sub_le (m n : ℕ) (t : ℝ) (ψ : H) :
    ‖approxExp hG m t ψ - approxExp hG n t ψ‖ ≤
      |t| * ‖yosida hG ((m : ℝ) + 1) ψ - yosida hG ((n : ℝ) + 1) ψ‖ := by
  set C := yosida hG ((n : ℝ) + 1) with hC
  set D := yosida hG ((m : ℝ) + 1) - C with hD
  have hCsa := yosida_isSelfAdjoint hG (yosida_succ_ne n)
  have hMsa := yosida_isSelfAdjoint hG (yosida_succ_ne m)
  have hDsa : IsSelfAdjoint D := hMsa.sub hCsa
  have hcomm : Commute C D :=
    (yosida_commute hG (yosida_succ_ne n) (yosida_succ_ne m)).sub_right (Commute.refl C)
  have hsum : yosida hG ((m : ℝ) + 1) = C + D := by rw [hD]; abel
  have h1 : approxExp hG m t = expI C t * expI D t := by
    unfold approxExp; rw [hsum, expI_add_of_commute hcomm]
  have h2 : approxExp hG m t ψ - approxExp hG n t ψ = expI C t (expI D t ψ - ψ) := by
    rw [h1]; simp only [ContinuousLinearMap.mul_apply, map_sub, approxExp]; rfl
  rw [h2, norm_expI_apply hCsa]
  have := norm_expI_sub_apply_le hDsa t ψ
  simpa [hD] using this

/-- The strong-limit exists on `Dom G`. -/
theorem cauchySeq_approxExp_dom (t : ℝ) {ψ : H} (hψ : ψ ∈ G.domain) :
    CauchySeq fun n => approxExp hG n t ψ := by
  have hlim : Tendsto (fun n : ℕ => yosida hG ((n : ℝ) + 1) ψ) atTop (nhds (G ⟨ψ, hψ⟩)) :=
    (tendsto_yosida hG hψ).comp
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hc (ε / (|t| + 1)) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  rw [dist_eq_norm] at h1 ⊢
  have h2 := norm_approxExp_sub_le hG m n t ψ
  have h3 : |t| * ‖yosida hG ((m : ℝ) + 1) ψ - yosida hG ((n : ℝ) + 1) ψ‖ < ε := by
    calc _ ≤ (|t| + 1) * ‖yosida hG ((m : ℝ) + 1) ψ - yosida hG ((n : ℝ) + 1) ψ‖ := by
          gcongr; linarith
      _ < (|t| + 1) * (ε / (|t| + 1)) := by gcongr
      _ = ε := by field_simp
  linarith

theorem cauchySeq_approxExp (t : ℝ) (φ : H) : CauchySeq fun n => approxExp hG n t φ :=
  cauchySeq_of_dense (fun n x => (norm_approxExp_apply hG n t x).le) hG.dense_domain
    (fun ψ hψ => cauchySeq_approxExp_dom hG t hψ) φ

/-- The strong limit of `exp(i t B_n)` (a vector for each `φ`; made into an operator below). -/
def spectralLim (t : ℝ) (φ : H) : H := limUnder atTop (fun n => approxExp hG n t φ)

theorem tendsto_spectralLim (t : ℝ) (φ : H) :
    Tendsto (fun n => approxExp hG n t φ) atTop (nhds (spectralLim hG t φ)) :=
  (cauchySeq_approxExp hG t φ).tendsto_limUnder

theorem norm_spectralLim (t : ℝ) (φ : H) : ‖spectralLim hG t φ‖ = ‖φ‖ := by
  have h := (tendsto_spectralLim hG t φ).norm
  simp only [norm_approxExp_apply] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- **`spectralExp G t = exp(i t G)`** for a self-adjoint operator `G`: the strong limit
`lim_n exp(i t B_n)` of the exponentials of its bounded self-adjoint Yosida approximants. -/
def spectralExp (t : ℝ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := spectralLim hG t
      map_add' := fun x y => tendsto_nhds_unique (tendsto_spectralLim hG t (x + y)) (by
        simpa [map_add] using (tendsto_spectralLim hG t x).add (tendsto_spectralLim hG t y))
      map_smul' := fun c x => tendsto_nhds_unique (tendsto_spectralLim hG t (c • x)) (by
        simpa [map_smul] using (tendsto_spectralLim hG t x).const_smul c) }
    1 (fun φ => by simp [norm_spectralLim])

theorem spectralExp_apply (t : ℝ) (φ : H) : spectralExp hG t φ = spectralLim hG t φ := rfl

theorem tendsto_approxExp (t : ℝ) (φ : H) :
    Tendsto (fun n => approxExp hG n t φ) atTop (nhds (spectralExp hG t φ)) :=
  tendsto_spectralLim hG t φ

theorem norm_spectralExp_apply (t : ℝ) (φ : H) : ‖spectralExp hG t φ‖ = ‖φ‖ :=
  norm_spectralLim hG t φ

theorem tendsto_approxExp_apply_of_tendsto (s : ℝ) {a : ℕ → H} {a0 : H}
    (h : Tendsto a atTop (nhds a0)) :
    Tendsto (fun n => approxExp hG n s (a n)) atTop (nhds (spectralExp hG s a0)) := by
  have h1 : Tendsto (fun n => approxExp hG n s (a n - a0)) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_iff_norm_sub_tendsto_zero.1 h)
    rw [norm_approxExp_apply]
  have h2 := h1.add (tendsto_approxExp hG s a0)
  simp only [zero_add] at h2
  refine h2.congr (fun n => ?_)
  simp [map_sub]

theorem spectralExp_zero : spectralExp hG 0 = 1 := by
  ext φ
  refine tendsto_nhds_unique (tendsto_approxExp hG 0 φ) ?_
  simp [approxExp, expI_zero]

theorem spectralExp_add (s t : ℝ) : spectralExp hG (s + t) = spectralExp hG s * spectralExp hG t := by
  ext φ
  refine tendsto_nhds_unique (tendsto_approxExp hG (s + t) φ) ?_
  have := tendsto_approxExp_apply_of_tendsto hG s (tendsto_approxExp hG t φ)
  refine this.congr (fun n => ?_)
  simp [approxExp, expI_add]

theorem spectralExp_inner (t : ℝ) (φ χ : H) :
    ⟪spectralExp hG t φ, χ⟫_ℂ = ⟪φ, spectralExp hG (-t) χ⟫_ℂ := by
  have h1 : Tendsto (fun n => ⟪approxExp hG n t φ, χ⟫_ℂ) atTop
      (nhds ⟪spectralExp hG t φ, χ⟫_ℂ) :=
    (tendsto_approxExp hG t φ).inner tendsto_const_nhds
  have h2 : Tendsto (fun n => ⟪φ, approxExp hG n (-t) χ⟫_ℂ) atTop
      (nhds ⟪φ, spectralExp hG (-t) χ⟫_ℂ) :=
    tendsto_const_nhds.inner (tendsto_approxExp hG (-t) χ)
  refine tendsto_nhds_unique h1 (h2.congr (fun n => ?_))
  have hsa := yosida_isSelfAdjoint hG (yosida_succ_ne n)
  have h := ContinuousLinearMap.adjoint_inner_right (approxExp hG n t) φ χ
  rw [← ContinuousLinearMap.star_eq_adjoint] at h
  have hstar : star (approxExp hG n t) = approxExp hG n (-t) := star_expI hsa t
  rw [hstar] at h
  exact h

theorem star_spectralExp (t : ℝ) : star (spectralExp hG t) = spectralExp hG (-t) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [spectralExp_inner hG (-t) x y, neg_neg]

theorem spectralExp_unitary (t : ℝ) : spectralExp hG t ∈ unitary (H →L[ℂ] H) := by
  rw [Unitary.mem_iff, star_spectralExp, ← spectralExp_add, ← spectralExp_add, neg_add_cancel,
    add_neg_cancel, spectralExp_zero]
  exact ⟨rfl, rfl⟩

/-- The bounded form of the spectral-measure inequality `|e^{itλ} - 1| ≤ |t||λ|`:
`‖(exp(i t G) - 1)ψ‖ ≤ |t| ‖Gψ‖` on `Dom G`. -/
theorem norm_spectralExp_sub_le (t : ℝ) {ψ : H} (hψ : ψ ∈ G.domain) :
    ‖spectralExp hG t ψ - ψ‖ ≤ |t| * ‖G ⟨ψ, hψ⟩‖ := by
  have h1 := ((tendsto_approxExp hG t ψ).sub_const ψ).norm
  refine le_of_tendsto h1 (Filter.Eventually.of_forall fun n => ?_)
  have hsa := yosida_isSelfAdjoint hG (yosida_succ_ne n)
  calc ‖approxExp hG n t ψ - ψ‖ ≤ |t| * ‖yosida hG ((n : ℝ) + 1) ψ‖ :=
        norm_expI_sub_apply_le hsa t ψ
    _ ≤ |t| * ‖G ⟨ψ, hψ⟩‖ := by
        gcongr
        exact norm_yosida_apply_le hG (by positivity) hψ

end LiebLiniger.FixedPeriod.EXT.Stone
