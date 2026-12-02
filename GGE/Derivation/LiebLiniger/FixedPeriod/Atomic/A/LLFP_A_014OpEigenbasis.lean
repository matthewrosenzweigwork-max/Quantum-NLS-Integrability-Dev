import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014OpCompact

/-! Assembly of the compact spectral theorem into an actual Hilbert eigenbasis.
All eigenspaces, including the kernel, are retained. No finite-dimensional or
separability assumption is imposed on the original Hilbert space. -/
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
universe u
namespace LLFP_A_014RelEntropy
open NlsGge.Pilot
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compact self-adjoint spectral theorem with a concrete basis witness. -/
theorem exists_hilbertEigenbasis_of_compact (T : H →L[ℂ] H)
    (hc : IsCompactOperator T) (hs : T.IsSymmetric) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (p : ι → ℂ),
      ∀ i, T (b i) = p i • b i := by
  let V := fun μ : ℂ => Module.End.eigenspace T.toLinearMap μ
  let B := fun μ : ℂ => chosenComplexHilbertBasis (E := V μ)
  let ι := (μ : ℂ) × chosenComplexHilbertBasisIndex (E := V μ)
  let v : ι → H := fun i => (B i.1 i.2 : H)
  have hv : Orthonormal ℂ v :=
    hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
      (fun μ => (B μ).orthonormal)
  have hspan : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    apply le_antisymm _ bot_le
    intro y hy
    have hyV : y ∈ (⨆ μ, V μ)ᗮ := by
      rw [← Submodule.iInf_orthogonal]
      simp only [Submodule.mem_iInf]
      intro μ x hx
      let x' : V μ := ⟨x, hx⟩
      have hzero (j) : inner ℂ y ((B μ j : V μ) : H) = 0 := by
        apply inner_eq_zero_symm.mp
        exact hy (v ⟨μ, j⟩) (Submodule.subset_span ⟨⟨μ, j⟩, rfl⟩)
      have h := (B μ).hasSum_repr x' |>.mapL ((innerSL ℂ y).comp (V μ).subtypeL)
      have hz : HasSum (fun _ : chosenComplexHilbertBasisIndex (E := V μ) => (0 : ℂ))
          (inner ℂ y x) := by
        simpa only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          map_smul, innerSL_apply_apply, hzero, smul_zero] using h
      exact inner_eq_zero_symm.mp (hasSum_zero.unique hz).symm
    rw [T.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hyV
    exact hyV
  let b := HilbertBasis.mkOfOrthogonalEqBot hv hspan
  refine ⟨ι, b, fun i => i.1, ?_⟩
  intro i
  have hb : b i = v i := congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot hv hspan) i
  rw [hb]
  exact Module.End.mem_eigenspace_iff.mp (B i.1 i.2).property

/-- Every density operator has a Hilbert eigenbasis with real populations.
The real population is its actual diagonal coefficient, also on the kernel. -/
theorem density_exists_hilbertEigenbasis (rho : H →L[ℂ] H) (h : IsDensity rho) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (p : ι → ℝ),
      ∀ i, rho (b i) = (p i : ℂ) • b i := by
  obtain ⟨ι, b, q, hq⟩ := exists_hilbertEigenbasis_of_compact rho
    (density_isCompactOperator rho h) h.1.isSymmetric
  refine ⟨ι, b, fun i => (inner ℂ (b i) (rho (b i))).re, ?_⟩
  intro i
  have hd : inner ℂ (b i) (rho (b i)) = q i := by
    rw [hq, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
    simp
  have hr : ((inner ℂ (b i) (rho (b i))).re : ℂ) = inner ℂ (b i) (rho (b i)) :=
    h.1.isSymmetric.coe_re_inner_self_apply (b i)
  calc
    rho (b i) = q i • b i := hq i
    _ = ((inner ℂ (b i) (rho (b i))).re : ℂ) • b i :=
      congrArg (fun z : ℂ => z • b i) (hd.symm.trans hr.symm)

end LLFP_A_014RelEntropy
