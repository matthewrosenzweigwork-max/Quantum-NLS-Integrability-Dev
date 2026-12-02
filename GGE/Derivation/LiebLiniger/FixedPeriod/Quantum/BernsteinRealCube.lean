import LiebLiniger.FixedPeriod.Quantum.BernsteinUnitCube

/-! Affine real-coordinate form of Q4-010. The polynomial is the literal
rescaled tensor Bernstein polynomial. Degenerate closed cubes are included by
the same formula: all sample points coincide, and the zero rescaled coordinate
has total Bernstein weight one. UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open Filter Set
open scoped BigOperators Topology unitInterval
namespace LiebLiniger.FixedPeriod.Quantum

/-- The genuine finite real coordinate cube. -/
def bernsteinRealCube (d : ℕ) (a b : ℝ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Icc a b)

def bernsteinAffinePoint (d : ℕ) (a b : ℝ) (x : BernsteinCube d) : Fin d → ℝ :=
  fun j => a + (b - a) * (x j : ℝ)

private theorem bernsteinAffinePoint_mem (d : ℕ) (a b : ℝ) (hab : a ≤ b)
    (x : BernsteinCube d) : bernsteinAffinePoint d a b x ∈ bernsteinRealCube d a b := by
  intro j hj
  have hx0 := (x j).property.1
  have hx1 := (x j).property.2
  have hab0 := sub_nonneg.mpr hab
  change a ≤ a + (b - a) * (x j : ℝ) ∧ a + (b - a) * (x j : ℝ) ≤ b
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hab0 hx0)
  · have := mul_le_mul_of_nonneg_left hx1 hab0
    linarith only [this]

/-- Pullback of the continuous function to the unit cube by the actual affine
map. No extension of f outside its source cube is used. -/
def bernsteinCubePullback (d : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : (Fin d → ℝ) → ℝ) (hf : ContinuousOn f (bernsteinRealCube d a b)) :
    C(BernsteinCube d, ℝ) :=
  ⟨f ∘ bernsteinAffinePoint d a b,
    hf.comp_continuous (by unfold bernsteinAffinePoint; fun_prop)
      (bernsteinAffinePoint_mem d a b hab)⟩

/-- Actual ordinary multivariate real polynomial on the original cube. -/
def bernsteinRealCubePolynomial (d : ℕ) (a b : ℝ) (f : (Fin d → ℝ) → ℝ)
    (n : ℕ) : MvPolynomial (Fin d) ℝ :=
  ∑ k : Fin d → Fin (n + 1),
    MvPolynomial.C (f (bernsteinAffinePoint d a b (bernsteinCubeGrid d n k))) *
      ∏ j, MvPolynomial.C (n.choose (k j) : ℝ) *
        (MvPolynomial.C ((b - a)⁻¹) * (MvPolynomial.X j - MvPolynomial.C a)) ^ (k j : ℕ) *
        (1 - MvPolynomial.C ((b - a)⁻¹) * (MvPolynomial.X j - MvPolynomial.C a)) ^
          (n - (k j : ℕ))

private theorem bernsteinRealCubePolynomial_eval (d n : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : (Fin d → ℝ) → ℝ) (hf : ContinuousOn f (bernsteinRealCube d a b))
    (x : Fin d → ℝ) (u : BernsteinCube d)
    (hu : ∀ j, (b - a)⁻¹ * (x j - a) = (u j : ℝ)) :
    MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f n) =
      bernsteinCubeValue d n (bernsteinCubePullback d a b hab f hf) u := by
  simp only [bernsteinRealCubePolynomial, bernsteinCubeValue, bernsteinCubeWeight,
    bernsteinCubePullback, ContinuousMap.coe_mk, Function.comp_apply,
    map_sum, map_mul, map_prod, map_pow, map_sub, map_one,
    MvPolynomial.eval_C, MvPolynomial.eval_X, hu, bernstein_apply, mul_comm]

/-- Whole Q4-010 value endpoint: the specified multivariate Bernstein
polynomials converge uniformly in value to every continuous real function on
the actual finite-dimensional closed cube. No topology or polynomial family is
weakened; every face and zero-dimensional/degenerate cube is included. -/
theorem bernstein_uniform_values (d : ℕ) (a b : ℝ) (hab : a ≤ b)
    (f : (Fin d → ℝ) → ℝ) (hf : ContinuousOn f (bernsteinRealCube d a b)) :
    TendstoUniformlyOn
      (fun n x => MvPolynomial.eval x (bernsteinRealCubePolynomial d a b f n))
      f atTop (bernsteinRealCube d a b) := by
  classical
  let F := bernsteinCubePullback d a b hab f hf
  have hF := bernsteinCube_uniform_values d F
  rw [Metric.tendstoUniformlyOn_iff]
  rw [Metric.tendstoUniformly_iff] at hF
  intro ε hε
  filter_upwards [hF ε hε] with n hn x hx
  by_cases heq : a = b
  · subst b
    have hxconst : x = fun _ : Fin d => a := by
      funext j
      exact le_antisymm (hx j (Set.mem_univ j)).2 (hx j (Set.mem_univ j)).1
    let u : BernsteinCube d := fun _ => 0
    have hu : ∀ j, (a - a)⁻¹ * (x j - a) = (u j : ℝ) := by
      intro j
      change (a - a)⁻¹ * (x j - a) = (0 : ℝ)
      rw [sub_self, inv_zero, zero_mul]
    have hpoint : bernsteinAffinePoint d a a u = x := by
      rw [hxconst]
      funext j
      simp only [bernsteinAffinePoint, sub_self, zero_mul, add_zero]
    have hpoly := bernsteinRealCubePolynomial_eval d n a a hab f hf x u hu
    have hfx : F u = f x := by
      change f (bernsteinAffinePoint d a a u) = f x
      rw [hpoint]
    simpa only [hpoly, hfx] using hn u
  · have hlt : a < b := lt_of_le_of_ne hab heq
    have hside : 0 < b - a := sub_pos.mpr hlt
    let u : BernsteinCube d := fun j => ⟨(x j - a) / (b - a),
      ⟨div_nonneg (sub_nonneg.mpr (hx j (Set.mem_univ j)).1) hside.le,
        (div_le_one₀ hside).mpr (by linarith only [(hx j (Set.mem_univ j)).2])⟩⟩
    have hu : ∀ j, (b - a)⁻¹ * (x j - a) = (u j : ℝ) := by
      intro j
      change (b - a)⁻¹ * (x j - a) = (x j - a) / (b - a)
      rw [div_eq_mul_inv, mul_comm]
    have hpoint : bernsteinAffinePoint d a b u = x := by
      funext j
      change a + (b - a) * ((x j - a) / (b - a)) = x j
      rw [mul_div_cancel₀ _ hside.ne']
      ring
    have hpoly := bernsteinRealCubePolynomial_eval d n a b hab f hf x u hu
    have hfx : F u = f x := by
      change f (bernsteinAffinePoint d a b u) = f x
      rw [hpoint]
    simpa only [hpoly, hfx] using hn u
end LiebLiniger.FixedPeriod.Quantum
