import NlsGge.Signed.FourierPartitionBoundSchurTrace

/-! CP7 FP-13 item (2): real coordinates `E_N = (ModeIdx N → ℝ)` of the mode span (real and imaginary parts of the Fourier
coefficients), the coordinate embedding/projection with `coordsE ∘ embE = id`, and the coordinate Schur map
`ψ_N = coordsE ∘ Ψ_S ∘ embE`.  Preparation for the change of variables. -/
set_option autoImplicit false
noncomputable section
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

/-- The basis vector with real (`false`) or imaginary (`true`) unit coefficient at mode `m` (unnormalized). -/
def schurEps (m : ℤ) (b : Bool) : SchurH1 :=
  if b then Complex.I • actualH1ModeVector38 m else actualH1ModeVector38 m

theorem schurH1_finsum_apply {κ : Type*} (s : Finset κ) (f : κ → SchurH1) (k : ℤ) :
    ((∑ j ∈ s, f j : SchurH1) : ℤ → ℂ) k = ∑ j ∈ s, (f j : ℤ → ℂ) k := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a T ha ih => rw [Finset.sum_insert ha, schurH1_add, ih, Finset.sum_insert ha]

theorem schurH1_realsmul_apply (r : ℝ) (x : SchurH1) (k : ℤ) :
    ((r • x : SchurH1) : ℤ → ℂ) k = (r : ℂ) * (x : ℤ → ℂ) k := by
  rw [← Complex.coe_smul]; rfl

theorem schurEps_apply (m : ℤ) (b : Bool) (k : ℤ) :
    ((schurEps m b : SchurH1) : ℤ → ℂ) k = if k = m then (if b then Complex.I else 1) else 0 := by
  unfold schurEps
  cases b
  · simp [actualH1ModeVector38_apply]
  · change Complex.I * (if k = m then 1 else 0) = _
    by_cases h : k = m <;> simp [h]

/-- Embedding of real coordinates into `H¹`. -/
def embE (N : ℕ) : (ModeIdx N → ℝ) →L[ℝ] SchurH1 :=
  ∑ j : ModeIdx N, (ContinuousLinearMap.proj j).smulRight (schurEps j.1.1 j.2)

theorem embE_apply (N : ℕ) (y : ModeIdx N → ℝ) : embE N y = ∑ j : ModeIdx N, y j • schurEps j.1.1 j.2 := by
  simp [embE, ContinuousLinearMap.sum_apply]

/-- Real coordinates of an `H¹` element on the modes `|m| ≤ N`. -/
def coordsE (N : ℕ) : SchurH1 →L[ℝ] (ModeIdx N → ℝ) :=
  ContinuousLinearMap.pi fun i => (schurCompCLM i.2 : ℂ →L[ℝ] ℝ).comp (schurCoordCLM i.1.1)

theorem coordsE_apply (N : ℕ) (x : SchurH1) (i : ModeIdx N) :
    coordsE N x i = schurComp i.2 ((x : ℤ → ℂ) i.1.1) := by
  simp [coordsE, schurCompCLM_apply, schurCoordCLM_apply]

theorem embE_coeff (N : ℕ) (y : ModeIdx N → ℝ) (k : ℤ) :
    ((embE N y : SchurH1) : ℤ → ℂ) k =
      if h : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (y (⟨k, h⟩, false) : ℂ) + Complex.I * (y (⟨k, h⟩, true) : ℂ)
      else 0 := by
  classical
  rw [embE_apply, schurH1_finsum_apply]
  simp_rw [schurH1_realsmul_apply, schurEps_apply]
  rw [Fintype.sum_prod_type]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [dif_pos hk]
    simp only [Fintype.sum_bool]
    rw [Finset.sum_eq_single (⟨k, hk⟩ : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)))]
    · simp; ring
    · intro m _ hm
      have : k ≠ m.1 := fun h => hm (Subtype.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [dif_neg hk]
    refine Finset.sum_eq_zero fun m _ => ?_
    have : k ≠ m.1 := fun h => hk (h ▸ m.2)
    simp [this]

theorem coordsE_embE (N : ℕ) (y : ModeIdx N → ℝ) : coordsE N (embE N y) = y := by
  funext i
  rw [coordsE_apply, embE_coeff, dif_pos i.1.2]
  obtain ⟨⟨k, hk⟩, a⟩ := i
  cases a <;> simp [schurComp]

theorem embE_injective (N : ℕ) : Function.Injective (embE N) := fun y y' h => by
  rw [← coordsE_embE N y, ← coordsE_embE N y', h]

/-- An `H¹` element supported in `|m| ≤ N` is the embedding of its coordinates. -/
theorem embE_coordsE (N : ℕ) (x : SchurH1) (hx : ∀ k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ), (x : ℤ → ℂ) k = 0) :
    embE N (coordsE N x) = x := by
  apply Subtype.ext
  funext k
  rw [embE_coeff]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)
  · rw [dif_pos hk]
    simp only [coordsE_apply, schurComp]
    simp
    apply Complex.ext <;> simp
  · rw [dif_neg hk, hx k hk]

open scoped Matrix.Norms.Frobenius

/-- The coordinate Schur map `ψ_N = coordsE ∘ Ψ_S ∘ embE`. -/
def psiE (N : ℕ) (S : Finset ℤ) (y : ModeIdx N → ℝ) : ModeIdx N → ℝ := coordsE N (schurMap S (embE N y))

theorem schurMap_embE_support (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ))
    (y : ModeIdx N → ℝ) : ∀ k ∉ Finset.Icc (-(N : ℤ)) (N : ℤ), ((schurMap S (embE N y) : SchurH1) : ℤ → ℂ) k = 0 := by
  intro k hk
  rw [schurMap_apply, if_neg (fun h => hk (hS h)), embE_coeff, dif_neg hk]

theorem schurMap_embE (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) (y : ModeIdx N → ℝ) :
    schurMap S (embE N y) = embE N (psiE N S y) :=
  (embE_coordsE N _ (schurMap_embE_support N S hS y)).symm

/-- The derivative of the coordinate Schur map in coordinates. -/
def schurJacM (N : ℕ) (S : Finset ℤ) (v : SchurH1) : Matrix (ModeIdx N) (ModeIdx N) ℝ :=
  fun i j => if i.1.1 ∈ S then schurComp i.2 (fderiv ℝ (schurDefect i.1.1) v (schurEps j.1.1 j.2)) else 0

theorem schurMap_hasFDerivAt (C : ℝ) (hD : SchurModeDeriv C) (R : ℝ) (hR : 1 ≤ R) (S : Finset ℤ)
    (hS' : ∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) (v : SchurH1) (hv : ‖v‖ ≤ R) :
    HasFDerivAt (fun u => schurMap S u - u)
      (∑ n ∈ S, (fderiv ℝ (schurDefect n) v).smulRight (actualH1ModeVector38 n)) v := by
  have hdiff : ∀ n ∈ S, DifferentiableAt ℝ (schurDefect n) v := fun n hn => (hD R hR n (hS' n hn) v hv).1
  have : (fun u => schurMap S u - u) = fun u => ∑ n ∈ S, schurDefect n u • actualH1ModeVector38 n :=
    funext (schurMap_sub_id S)
  rw [this]
  have h := HasFDerivAt.sum (u := S) (A := fun n u => schurDefect n u • actualH1ModeVector38 n)
    (fun n hn => (hdiff n hn).hasFDerivAt.smul_const (actualH1ModeVector38 n))
  convert h using 1
  funext u
  simp [Finset.sum_apply]

theorem schurComp_finsum {κ : Type*} (s : Finset κ) (a : Bool) (f : κ → ℂ) :
    schurComp a (∑ j ∈ s, f j) = ∑ j ∈ s, schurComp a (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => cases a <;> simp [schurComp]
  | insert j T hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ← ih]
    cases a <;> simp [schurComp]

theorem schurComp_realsmul (a : Bool) (r : ℝ) (z : ℂ) : schurComp a (r • z) = r * schurComp a z := by
  cases a <;> simp [schurComp]

/-- In coordinates, `D ψ_N(y) = I + M(embE y)`. -/
theorem psiE_hasFDerivAt (C : ℝ) (hD : SchurModeDeriv C) (R : ℝ) (hR : 1 ≤ R) (N : ℕ) (S : Finset ℤ)
    (hS' : ∀ n ∈ S, C * R ^ 3 ≤ |(n : ℝ)|) (y : ModeIdx N → ℝ) (hy : ‖embE N y‖ ≤ R) :
    HasFDerivAt (psiE N S)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (1 + schurJacM N S (embE N y)))) y := by
  set v := embE N y with hv
  have hB := schurMap_hasFDerivAt C hD R hR S hS' v hy
  have hmap : HasFDerivAt (schurMap S)
      (ContinuousLinearMap.id ℝ SchurH1 + ∑ n ∈ S, (fderiv ℝ (schurDefect n) v).smulRight (actualH1ModeVector38 n)) v := by
    have h := (hasFDerivAt_id v).add hB
    convert h using 1
    funext u
    simp
  have hcomp := (coordsE N).hasFDerivAt.comp y (hmap.comp y (embE N).hasFDerivAt)
  refine hcomp.congr_fderiv ?_
  symm
  apply ContinuousLinearMap.ext
  intro y'
  funext i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.one_mulVec,
    Pi.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.id_apply, map_add]
  rw [coordsE_embE]
  congr 1
  rw [coordsE_apply]
  have hBw : ((∑ n ∈ S, (fderiv ℝ (schurDefect n) v).smulRight (actualH1ModeVector38 n)) (embE N y') : SchurH1) =
      ∑ n ∈ S, (fderiv ℝ (schurDefect n) v (embE N y')) • actualH1ModeVector38 n := by
    simp [ContinuousLinearMap.sum_apply]
  rw [hBw, schurH1_sum_apply]
  by_cases hi : i.1.1 ∈ S
  · rw [if_pos hi]
    simp only [schurJacM, Matrix.mulVec, dotProduct, hi, if_true]
    rw [embE_apply, map_sum]
    simp_rw [map_smul]
    rw [schurComp_finsum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [schurComp_realsmul]; ring
  · rw [if_neg hi]
    simp [schurJacM, Matrix.mulVec, dotProduct, hi, schurComp]

theorem schurFrobMat_eq (N : ℕ) (S : Finset ℤ) (v : SchurH1) (i j : ModeIdx N) :
    schurFrobMat N S v i j = Real.sqrt (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) * schurJacM N S v i j *
      (Real.sqrt (1 + ((j.1.1 : ℤ) : ℝ) ^ 2))⁻¹ := by
  unfold schurFrobMat schurJacM
  by_cases hi : i.1.1 ∈ S
  · simp only [hi, if_true]
    have hob : schurOb j.1.1 j.2 = ((Real.sqrt (1 + ((j.1.1 : ℤ) : ℝ) ^ 2))⁻¹ : ℝ) • schurEps j.1.1 j.2 := by
      rw [← Complex.coe_smul]
      unfold schurOb schurEps
      simp
    rw [hob, map_smul, schurComp_realsmul]
    ring
  · simp [hi]

theorem det_one_add_frob_eq (N : ℕ) (S : Finset ℤ) (v : SchurH1) :
    (1 + schurFrobMat N S v).det = (1 + schurJacM N S v).det := by
  set d : ModeIdx N → ℝ := fun i => Real.sqrt (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) with hd
  have hd0 : ∀ i, d i ≠ 0 := fun i => (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmat : 1 + schurFrobMat N S v =
      Matrix.diagonal d * (1 + schurJacM N S v) * Matrix.diagonal (fun i => (d i)⁻¹) := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.add_apply, Matrix.one_apply]
    rw [schurFrobMat_eq]
    by_cases h : i = j
    · subst h
      have h0 := hd0 i
      simp only [hd] at h0
      simp [hd, h0]
      field_simp
    · simp [h]
      try (rw [hd])
      try ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have : (∏ i, d i) * ∏ i, (d i)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => mul_inv_cancel₀ (hd0 i)
  calc (∏ i, d i) * (1 + schurJacM N S v).det * ∏ i, (d i)⁻¹ = ((∏ i, d i) * ∏ i, (d i)⁻¹) * (1 + schurJacM N S v).det := by ring
    _ = _ := by rw [this, one_mul]

end NlsGge.Signed.Periodic
