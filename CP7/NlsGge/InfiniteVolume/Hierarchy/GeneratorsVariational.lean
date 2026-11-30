import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic

/-!
# IN-HIERARCHY-GENERATOR clause (1): the exact variational normalization

`P_j(u) = −i δQ_{2j}/δū`, in the approved form: for every smooth field `u`, every smooth `φ`
supported in a bounded interval `(a,b)`, the real first variation of `∫_a^b ρ_{2j}(u + εφ)` at
`ε = 0` is `2 Re ∫_a^b \bar φ · (i P_j(u))`.  No period factor, no finite whole-line charge.

Dependencies (all proved, none assumed): IN-JACOBI line clause `jacobi_charge_identity` and
IN-POSITIVE-DENSITIES (via V1, the charge normalization `Q_{2j} = (-1)^{j+1}∫ q p_{2j+1}` that
IN-SPECTRAL-TRACE identifies), IN-FORMAL-RESOLVENT `formal_resolvent_identity`, and the source
Riccati recursion `NlsGge.HierarchyRiccati.Core.p`.
-/

set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy

open NlsGge.Hierarchy.Positive

theorem kappa_eq (j : ℕ) :
    (-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1) = -(2 * 2 ^ (2 * j) * Complex.I) := by
  have hI : Complex.I ^ (2 * j + 1) = (-1) ^ j * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
  have h : ((-1 : ℂ) ^ j) * ((-1) ^ j) = 1 := by
    rw [← mul_pow]; norm_num
  rw [mul_pow, hI]
  linear_combination (-(2 * 2 ^ (2 * j) * Complex.I)) * h

theorem hiGenerator_eq_eval {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (x : ℝ) :
    hiGenerator j u x = -((2 : ℂ) ^ (2 * j)) * eval (jets u (cf u) x) (pABC (2 * j + 1)).2.1 := by
  rw [hiGenerator, (eval_pABC u (cf u) hu (contDiff_cf hu) (2 * j + 1)).2.1]

theorem continuous_hiGenerator {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) :
    Continuous (hiGenerator j u) := by
  have h : hiGenerator j u =
      fun x => -((2 : ℂ) ^ (2 * j)) * eval (jets u (cf u) x) (pABC (2 * j + 1)).2.1 :=
    funext (hiGenerator_eq_eval hu j)
  rw [h]
  exact continuous_const.mul
    ((MvPolynomial.continuous_eval _).comp (continuous_pi fun w => continuous_jets hu w))

/-- pointwise first variation of the Riccati integrand -/
theorem eval_δv_Fc {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (j : ℕ) (t : ℝ) :
    eval (Vv u φ 0 t) (δv (ιR (Fc j))) =
      conj (φ t) * (Complex.I * hiGenerator j u t) + conj (conj (φ t) * (Complex.I * hiGenerator j u t))
        - ((-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1)) * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1))) := by
  have h := congrArg (eval (Vv u φ 0 t)) (var_identity_Gv (2 * j + 1))
  have hφ0 : Vv u φ 0 t (0, false, true) = φ t := by simp [Vv, jets]
  have hφ1 : Vv u φ 0 t (0, true, true) = conj (φ t) := by simp [Vv, jets, cf]
  simp only [map_mul, map_add, map_sub, eval_X, hφ0, hφ1, eval_Vv_zero_ιR] at h
  have h2 : eval (Vv u φ 0 t) (2 : VarPoly) = 2 := map_ofNat _ 2
  rw [h2] at h
  have hC := eval_pC_eq_neg_conj (jets u (cf u) t) (jets_swap hu t) (2 * j + 1)
  rw [hC] at h
  have hδ : δv (ιR (Fc j)) = C ((-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1)) *
      δv (ιR (X (0, false) * PowerSeries.coeff (2 * j + 1) Ys)) := by
    rw [Fc, map_mul (ιR), ιR_C, Derivation.leibniz, δv_C, smul_zero, add_zero, smul_eq_mul]
  rw [hδ, map_mul, eval_C, kappa_eq, hiGenerator_eq_eval hu]
  rw [kappa_eq] at *
  simp only [map_mul, map_neg, map_pow, Complex.conj_I, map_ofNat, Complex.conj_conj]
  linear_combination (-(2 ^ (2 * j) * Complex.I)) * h

/-- the integrated first variation of the Riccati charge -/
theorem integral_deriv_value {u φ : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (j : ℕ)
    {a b : ℝ} (hab : a < b) (hsupp : tsupport φ ⊆ Set.Ioo a b) :
    ∫ t in a..b, (eval (Vv u φ 0 t) (δv (ιR (Fc j)))).re =
      2 * (∫ t in a..b, conj (φ t) * (Complex.I * hiGenerator j u t)).re := by
  set κ : ℂ := (-1 : ℂ) ^ (j + 1) * (2 * Complex.I) ^ (2 * j + 1) with hκ
  set z : ℝ → ℂ := fun t => conj (φ t) * (Complex.I * hiGenerator j u t) with hz
  set g : ℝ → ℂ := fun t => eval (Vv u φ 0 t) (Gv (2 * j + 1)) with hg
  have hpt : ∀ t, (eval (Vv u φ 0 t) (δv (ιR (Fc j)))).re =
      2 * (z t).re - (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re := by
    intro t
    rw [eval_δv_Fc hu j t, Complex.sub_re, Complex.add_re, Complex.conj_re]
    ring
  have hzc : Continuous z :=
    (Complex.continuous_conj.comp hφ.continuous).mul (continuous_const.mul (continuous_hiGenerator hu j))
  have hgc : Continuous (fun t => (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re) :=
    Complex.continuous_re.comp (continuous_const.mul (continuous_Vv_slice hu hφ _ 0))
  simp_rw [hpt]
  have hi1 : IntervalIntegrable (fun t => 2 * (z t).re) volume a b :=
    (continuous_const.mul (Complex.continuous_re.comp hzc)).intervalIntegrable a b
  rw [intervalIntegral.integral_sub hi1 (hgc.intervalIntegrable a b), intervalIntegral.integral_const_mul]
  have hre : ∫ t in a..b, (z t).re = (∫ t in a..b, z t).re := by
    have := intervalIntegral.intervalIntegral_re (μ := volume) (a := a) (b := b) (hzc.intervalIntegrable a b)
    simpa using this
  have hftc : ∫ t in a..b, (κ * eval (Vv u φ 0 t) (D2 (Gv (2 * j + 1)))).re =
      (κ * g b).re - (κ * g a).re := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (κ * g t).re) (fun t _ => ?_) (hgc.intervalIntegrable _ _)
    exact hasDerivAt_re ((hasDerivAt_x hu hφ 0 t (Gv (2 * j + 1))).const_mul κ)
  have ha : g a = 0 := eval_Gv_eq_zero _ (fun k c => Vv_var_eq_zero hφ 0
    (fun h => lt_irrefl a (hsupp h).1) k c) _
  have hb : g b = 0 := eval_Gv_eq_zero _ (fun k c => Vv_var_eq_zero hφ 0
    (fun h => lt_irrefl b (hsupp h).2) k c) _
  rw [hre, hftc, ha, hb]
  simp

/-- **IN-HIERARCHY-GENERATOR, clause (1)**: `P_j(u) = −i δQ_{2j}/δū` on bounded intervals -/
theorem generator_variational_normalization (j : ℕ) :
    ∀ (u φ : ℝ → ℂ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ φ → ∀ a b : ℝ, a < b → tsupport φ ⊆ Set.Ioo a b →
      HasDerivAt (fun ε : ℝ => ∫ x in a..b, density j (fun x => u x + (ε : ℂ) * φ x) x)
        (2 * (∫ x in a..b, conj (φ x) * (Complex.I * hiGenerator j u x)).re) 0 := by
  intro u φ hu hφ a b hab hsupp
  obtain ⟨c, hc⟩ := localCharge_eq_riccati_add_const j hu hφ hab hsupp
  have e1 : (fun ε : ℝ => ∫ x in a..b, density j (fun x => u x + (ε : ℂ) * φ x) x) =
      fun ε : ℝ => (∫ t in a..b, (eval (Vv u φ ε t) (ιR (Fc j))).re) + c := by
    funext ε
    rw [show (fun x => u x + (ε : ℂ) * φ x) = vary u φ ε from rfl, hc ε]
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [riccatiDensity_eq_eval, eval_vary hu hφ]
  rw [e1, ← integral_deriv_value hu hφ j hab hsupp]
  exact (hasDerivAt_integral_eval hu hφ a b _).add_const c

end NlsGge.InfiniteVolume.Hierarchy
