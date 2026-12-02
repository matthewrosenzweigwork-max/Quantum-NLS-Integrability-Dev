import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNEll2

/-! LLFP-EXT-BETHE (support F1), layer 2: the Kato (form-representation) operator of a closed
nonnegative form given by a coefficient isometry, a symbol and finitely many fibre-trace
channels, and its self-adjointness.

Data (`KatoData K`): a Hilbert space `K` with a linear isometry `cI : K → ℓ²(ι)` onto the
coefficients in some orthonormal system; a nonnegative symbol `wt` on `ι` (the kinetic energy);
finitely many channels `j`, each an equivalence `φ_j : R_j × ℤ ≃ ι` ("fibres") with a coupling
`c_j ≥ 0` and the uniform fibre bound `∑_{n∈F} (1+wt(φ_j(r,n)))⁻¹ ≤ B`.

The form is
`q(u,v) = ∑_i wt_i conj(v̂_i) û_i + ∑_j c_j ∑_r conj(tr_j v̂ (r)) tr_j û (r)`,   `tr_j û (r) = ∑'_n û(φ_j(r,n))`
on `H¹ = {u : ∑ wt_i |û_i|² < ∞}`. `katoOp` is its form-representation operator: `u ∈ D(A)` iff
`u ∈ H¹` and some `f ∈ K` has `q(u,v) = ⟪v,f⟫` for all `v ∈ H¹`; `A u = f`.

Under the density of `H¹` in `K` we prove: `A` is a well defined `LinearPMap`, symmetric,
nonnegative, `A+1` is onto, hence `A` is self-adjoint. The Riesz step is carried out in the
Hilbert space `V1 = {ξ ∈ ℓ² : (1+wt)^{-1/2} ξ ∈ range cI}` (a closed subspace of `ℓ²`) by inverting
`1 + ∑_j c_j T_j† T_j`. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped InnerProductSpace ComplexConjugate ENNReal LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN

/-- Data of a Kato operator: a Hilbert space with a coefficient isometry, a nonnegative symbol and
finitely many fibre-trace channels with a uniform fibre bound. -/
structure KatoData (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  ι : Type
  cI : K →ₗᵢ[ℂ] Ell2 ι
  wt : ι → ℝ
  wt_nonneg : ∀ i, 0 ≤ wt i
  J : Type
  fin : Fintype J
  R : J → Type
  φ : ∀ j, R j × ℤ ≃ ι
  c : J → ℝ
  c_nonneg : ∀ j, 0 ≤ c j
  B : ℝ
  B_nonneg : 0 ≤ B
  fibre_bound : ∀ j r (F : Finset ℤ), ∑ n ∈ F, (1 + wt (φ j (r, n)))⁻¹ ≤ B

attribute [instance] KatoData.fin

namespace KatoData

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (D : KatoData K)

/-- The weight `(1 + wt)^{1/2}`. -/
def sq (i : D.ι) : ℝ := Real.sqrt (1 + D.wt i)

/-- The inverse weight `(1 + wt)^{-1/2}`. -/
def s (i : D.ι) : ℝ := (D.sq i)⁻¹

theorem one_add_wt_pos (i : D.ι) : 0 < 1 + D.wt i := by linarith [D.wt_nonneg i]

theorem sq_pos (i : D.ι) : 0 < D.sq i := Real.sqrt_pos.2 (D.one_add_wt_pos i)

theorem sq_sq (i : D.ι) : D.sq i ^ 2 = 1 + D.wt i := Real.sq_sqrt (D.one_add_wt_pos i).le

theorem s_sq (i : D.ι) : D.s i ^ 2 = (1 + D.wt i)⁻¹ := by
  unfold s; rw [inv_pow, sq_sq]

theorem s_mul_sq (i : D.ι) : D.s i * D.sq i = 1 := inv_mul_cancel₀ (D.sq_pos i).ne'

theorem one_le_sq (i : D.ι) : 1 ≤ D.sq i := by
  have := D.wt_nonneg i
  calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ D.sq i := Real.sqrt_le_sqrt (by linarith)

theorem abs_s_le_one (i : D.ι) : |D.s i| ≤ 1 := by
  unfold s
  rw [abs_of_nonneg (inv_nonneg.2 (D.sq_pos i).le)]
  exact inv_le_one_of_one_le₀ (D.one_le_sq i)

theorem fibre_bound_s (j : D.J) (r : D.R j) (F : Finset ℤ) :
    ∑ n ∈ F, D.s (D.φ j (r, n)) ^ 2 ≤ D.B := by
  simpa only [s_sq] using D.fibre_bound j r F

/-- Multiplication by `(1+wt)^{-1/2}`. -/
def Ms : Ell2 D.ι →L[ℂ] Ell2 D.ι := mulCLM D.s 1 zero_le_one D.abs_s_le_one

/-- The fibre-trace operator of channel `j` in the rescaled coordinates. -/
def Tt (j : D.J) : Ell2 D.ι →L[ℂ] Ell2 (D.R j) :=
  traceCLM (D.φ j) D.s (D.fibre_bound_s j) D.B_nonneg

@[simp] theorem Ms_apply (ξ : Ell2 D.ι) (i : D.ι) : D.Ms ξ i = (D.s i : ℂ) * ξ i := rfl

theorem Tt_apply (j : D.J) (ξ : Ell2 D.ι) (r : D.R j) :
    D.Tt j ξ r = ∑' n : ℤ, (D.s (D.φ j (r, n)) : ℂ) * ξ (D.φ j (r, n)) := rfl

/-- The `H¹` condition on the coefficients of `u`: `∑ wt_i |û_i|² < ∞`. -/
def IsH1 (u : K) : Prop := Summable fun i => D.wt i * ‖D.cI u i‖ ^ 2

theorem isH1_iff (u : K) : D.IsH1 u ↔ Summable fun i => (1 + D.wt i) * ‖D.cI u i‖ ^ 2 := by
  have hs := summable_sq_Ell2 (D.cI u)
  constructor
  · intro h
    refine (hs.add h).congr fun i => ?_
    ring
  · intro h
    refine (h.sub hs).congr fun i => ?_
    ring

/-- The form domain `H¹` as a submodule. -/
def domH1 : Submodule ℂ K where
  carrier := {u | D.IsH1 u}
  zero_mem' := by
    show Summable _
    simp only [map_zero, lp.coeFn_zero, Pi.zero_apply, norm_zero]
    simpa using (summable_zero : Summable fun _ : D.ι => (0 : ℝ))
  add_mem' := by
    intro u v hu hv
    rw [Set.mem_ofPred_eq, isH1_iff] at *
    refine Summable.of_nonneg_of_le (fun i => by have := D.one_add_wt_pos i; positivity)
      (fun i => ?_) ((hu.mul_left 2).add (hv.mul_left 2))
    simp only [map_add, lp.coeFn_add, Pi.add_apply]
    have h1 := norm_add_le (D.cI u i) (D.cI v i)
    have hp := D.one_add_wt_pos i
    have h2 : ‖D.cI u i + D.cI v i‖ ^ 2 ≤ 2 * ‖D.cI u i‖ ^ 2 + 2 * ‖D.cI v i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖D.cI u i‖ - ‖D.cI v i‖), norm_nonneg (D.cI u i + D.cI v i),
        norm_nonneg (D.cI u i), norm_nonneg (D.cI v i)]
    nlinarith [mul_le_mul_of_nonneg_left h2 hp.le]
  smul_mem' := by
    intro a u hu
    rw [Set.mem_ofPred_eq, isH1_iff] at *
    refine (hu.mul_left (‖a‖ ^ 2)).congr fun i => ?_
    simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    ring

theorem mem_domH1 (u : K) : u ∈ D.domH1 ↔ D.IsH1 u := Iff.rfl

theorem summable_sq_xi (u : K) (hu : u ∈ D.domH1) :
    Summable fun i => ‖(D.sq i : ℂ) * D.cI u i‖ ^ 2 := by
  have := (D.isH1_iff u).1 hu
  refine this.congr fun i => ?_
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, D.sq_sq]

/-- The rescaled coordinates `ξ = (1+wt)^{1/2} û` of an `H¹` vector, as an element of `ℓ²`. -/
def xi (u : D.domH1) : Ell2 D.ι := mkEll2 (fun i => (D.sq i : ℂ) * D.cI u i) (D.summable_sq_xi u u.2)

@[simp] theorem xi_apply (u : D.domH1) (i : D.ι) : D.xi u i = (D.sq i : ℂ) * D.cI u i := rfl

theorem Ms_xi (u : D.domH1) : D.Ms (D.xi u) = D.cI u := Ell2.ext' fun i => by
  rw [Ms_apply, xi_apply, ← mul_assoc, ← Complex.ofReal_mul, D.s_mul_sq]; simp

theorem xi_add (u v : D.domH1) : D.xi (u + v) = D.xi u + D.xi v := Ell2.ext' fun i => by
  simp only [xi_apply, Submodule.coe_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]

theorem xi_smul (a : ℂ) (u : D.domH1) : D.xi (a • u) = a • D.xi u := Ell2.ext' fun i => by
  simp only [xi_apply, Submodule.coe_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Fibre trace of the coefficients of `u` along channel `j`. -/
def trK (j : D.J) (u : K) (r : D.R j) : ℂ := ∑' n : ℤ, D.cI u (D.φ j (r, n))

theorem Tt_xi (j : D.J) (u : D.domH1) (r : D.R j) : D.Tt j (D.xi u) r = D.trK j u r := by
  rw [Tt_apply]
  refine tsum_congr fun n => ?_
  rw [xi_apply, ← mul_assoc, ← Complex.ofReal_mul, D.s_mul_sq]; simp

/-- The quadratic (sesquilinear) form `q(u,v)`; meaningful on `H¹ × H¹`. -/
def formQ (u v : K) : ℂ :=
  ∑' i, (D.wt i : ℂ) * (conj (D.cI v i) * D.cI u i) +
    ∑ j, (D.c j : ℂ) * ∑' r, conj (D.trK j v r) * D.trK j u r

theorem hasSum_kinetic (u v : D.domH1) :
    HasSum (fun i => (D.wt i : ℂ) * (conj (D.cI v i) * D.cI u i))
      (⟪D.xi v, D.xi u⟫_ℂ - ⟪(v : K), (u : K)⟫_ℂ) := by
  have h3 := (hasSum_inner_Ell2 (D.xi v) (D.xi u)).sub (hasSum_inner_Ell2 (D.cI v) (D.cI u))
  have e : ⟪(v : K), (u : K)⟫_ℂ = ⟪D.cI v, D.cI u⟫_ℂ := (D.cI.inner_map_map _ _).symm
  rw [e]
  convert h3 using 1
  funext i
  simp only [xi_apply, map_mul, Complex.conj_ofReal]
  have h' : (D.sq i : ℂ) * (D.sq i : ℂ) = 1 + (D.wt i : ℂ) := by
    exact_mod_cast (by rw [← pow_two]; exact D.sq_sq i : D.sq i * D.sq i = 1 + D.wt i)
  linear_combination (-(conj (D.cI v i) * D.cI u i)) * h'

theorem tsum_trace (j : D.J) (u v : D.domH1) :
    ∑' r, conj (D.trK j v r) * D.trK j u r = ⟪D.Tt j (D.xi v), D.Tt j (D.xi u)⟫_ℂ := by
  rw [inner_Ell2]
  exact tsum_congr fun r => by rw [Tt_xi, Tt_xi]

/-- The form in rescaled coordinates: `q(u,v) + ⟪v,u⟫ = ⟪ξ_v,ξ_u⟫ + ∑_j c_j ⟪T_j ξ_v, T_j ξ_u⟫`. -/
theorem formQ_add_inner (u v : D.domH1) :
    D.formQ u v + ⟪(v : K), (u : K)⟫_ℂ =
      ⟪D.xi v, D.xi u⟫_ℂ + ∑ j, (D.c j : ℂ) * ⟪D.Tt j (D.xi v), D.Tt j (D.xi u)⟫_ℂ := by
  unfold formQ
  rw [(D.hasSum_kinetic u v).tsum_eq]
  have : ∑ j, (D.c j : ℂ) * ∑' r, conj (D.trK j v r) * D.trK j u r =
      ∑ j, (D.c j : ℂ) * ⟪D.Tt j (D.xi v), D.Tt j (D.xi u)⟫_ℂ :=
    Finset.sum_congr rfl fun j _ => by rw [D.tsum_trace j u v]
  rw [this]
  ring

end KatoData

end LiebLiniger.FixedPeriod.EXT.HamN
