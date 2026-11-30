import NlsGge.Signed.FourierPartitionBoundSchurLip
import NlsGge.Signed.FourierPartitionBoundSchurDet

/-! CP7 FP-13 item (2)(b): the `H¹`-orthonormal real basis `e_m/⟨m⟩`, `i e_m/⟨m⟩` of the mode span, and the Bessel
inequality `∑ f(b_i)² ≤ K²` for a real functional `f` with `|f x| ≤ K‖x‖`.  Used for the Frobenius bound of the
matrix of `B = DΨ − I`. -/
set_option autoImplicit false
noncomputable section
open NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
namespace NlsGge.Signed.Periodic

/-- The `H¹`-unit vectors `e_m/⟨m⟩` (`b = false`) and `i e_m/⟨m⟩` (`b = true`). -/
def schurOb (m : ℤ) (b : Bool) : SchurH1 :=
  ((Real.sqrt (1 + (m : ℝ) ^ 2))⁻¹ : ℂ) • (if b then Complex.I • actualH1ModeVector38 m else actualH1ModeVector38 m)

theorem schurOb_false (m : ℤ) : schurOb m false = ((Real.sqrt (1 + (m : ℝ) ^ 2))⁻¹ : ℂ) • actualH1ModeVector38 m := by
  simp [schurOb]

theorem schurOb_true (m : ℤ) : schurOb m true =
    (((Real.sqrt (1 + (m : ℝ) ^ 2))⁻¹ : ℂ) * Complex.I) • actualH1ModeVector38 m := by
  simp [schurOb, smul_smul]

/-- Bessel: a real functional bounded by `K‖·‖` has `∑_{m∈T,b} f(b_{m,b})² ≤ K²`. -/
theorem bessel_modes (T : Finset ℤ) (f : SchurH1 →L[ℝ] ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x, |f x| ≤ K * ‖x‖) :
    ∑ m ∈ T, (f (schurOb m false) ^ 2 + f (schurOb m true) ^ 2) ≤ K ^ 2 := by
  set s : ℝ := ∑ m ∈ T, (f (schurOb m false) ^ 2 + f (schurOb m true) ^ 2) with hs
  set c : ℤ → ℂ := fun m => (((f (schurOb m false) : ℝ) : ℂ) + ((f (schurOb m true) : ℝ) : ℂ) * Complex.I) *
    ((Real.sqrt (1 + (m : ℝ) ^ 2))⁻¹ : ℂ) with hc
  set x : SchurH1 := ∑ m ∈ T, c m • actualH1ModeVector38 m with hx
  have hxdecomp : ∀ m, c m • actualH1ModeVector38 m =
      f (schurOb m false) • schurOb m false + f (schurOb m true) • schurOb m true := by
    intro m
    simp only [hc]
    generalize f (schurOb m false) = A
    generalize f (schurOb m true) = B
    rw [← Complex.coe_smul, ← Complex.coe_smul, schurOb_false, schurOb_true, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  have hfx : f x = s := by
    rw [hx, map_sum, hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hxdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  have hnx : ‖x‖ ^ 2 = s := by
    rw [hx, norm_sq_sum_modes, hs]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
    have hr : Real.sqrt (1 + (m : ℝ) ^ 2) ^ 2 = 1 + (m : ℝ) ^ 2 := Real.sq_sqrt h1.le
    have hr1 : ‖((Real.sqrt (1 + (m : ℝ) ^ 2))⁻¹ : ℂ)‖ ^ 2 = 1 / (1 + (m : ℝ) ^ 2) := by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, hr, one_div]
    have hn : ‖c m‖ ^ 2 = (f (schurOb m false) ^ 2 + f (schurOb m true) ^ 2) / (1 + (m : ℝ) ^ 2) := by
      have : ‖((f (schurOb m false) : ℝ) : ℂ) + ((f (schurOb m true) : ℝ) : ℂ) * Complex.I‖ ^ 2 =
          f (schurOb m false) ^ 2 + f (schurOb m true) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [hc]
      simp only [norm_mul, mul_pow, this, hr1]
      ring
    rw [hn]; field_simp
  have hs0 : 0 ≤ s := by rw [← hnx]; positivity
  have h1 : s ≤ K * Real.sqrt s := by
    have := hf x
    rw [hfx] at this
    have hnorm : ‖x‖ = Real.sqrt s := by rw [← hnx, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm] at this
    exact (le_abs_self _).trans this
  by_cases hs00 : s = 0
  · rw [hs00]; positivity
  · have hpos : 0 < Real.sqrt s := Real.sqrt_pos.mpr (lt_of_le_of_ne hs0 (Ne.symm hs00))
    have h2 : Real.sqrt s ≤ K := by
      by_contra hh
      push_neg at hh
      have : K * Real.sqrt s < Real.sqrt s * Real.sqrt s := mul_lt_mul_of_pos_right hh hpos
      rw [Real.mul_self_sqrt hs0] at this
      linarith
    calc s = Real.sqrt s ^ 2 := (Real.sq_sqrt hs0).symm
      _ ≤ K ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2

open scoped Matrix.Norms.Frobenius

/-- Index set of the real coordinates of the modes `|m| ≤ N`: real and imaginary parts. -/
abbrev ModeIdx (N : ℕ) := ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) × Bool

/-- Real/imaginary component. -/
def schurComp (a : Bool) (z : ℂ) : ℝ := if a then z.im else z.re

theorem abs_schurComp_le (a : Bool) (z : ℂ) : |schurComp a z| ≤ ‖z‖ := by
  cases a
  · simpa [schurComp] using Complex.abs_re_le_norm z
  · simpa [schurComp] using Complex.abs_im_le_norm z

/-- Real-linear component functional. -/
def schurCompCLM (a : Bool) : ℂ →L[ℝ] ℝ := if a then Complex.imCLM else Complex.reCLM

theorem schurCompCLM_apply (a : Bool) (z : ℂ) : schurCompCLM a z = schurComp a z := by
  cases a <;> simp [schurCompCLM, schurComp]

/-- The matrix of `B = DΨ − I` in the `H¹`-orthonormal real basis `schurOb` of the mode span (rows `n ∈ S` scaled by `⟨n⟩`). -/
def schurFrobMat (N : ℕ) (S : Finset ℤ) (v : SchurH1) : Matrix (ModeIdx N) (ModeIdx N) ℝ :=
  fun i j => if i.1.1 ∈ S then Real.sqrt (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) *
    schurComp i.2 (fderiv ℝ (schurDefect i.1.1) v (schurOb j.1.1 j.2)) else 0

theorem schurFrob_sq_le (N : ℕ) (S : Finset ℤ) (hS : S ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ)) (v : SchurH1)
    (K : ℤ → ℝ) (hK0 : ∀ n, 0 ≤ K n) (hK : ∀ n ∈ S, ‖fderiv ℝ (schurDefect n) v‖ ≤ K n) :
    ‖schurFrobMat N S v‖ ^ 2 ≤ 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) * K n ^ 2 := by
  rw [NlsGge.Analysis.RegularizedDeterminant.frobenius_norm_sq]
  simp only [Real.norm_eq_abs, sq_abs]
  -- reduce to a sum over the rows
  have hrow : ∀ (n : ℤ) (a : Bool), n ∈ S →
      ∑ j : ModeIdx N, (Real.sqrt (1 + (n : ℝ) ^ 2) *
        schurComp a (fderiv ℝ (schurDefect n) v (schurOb j.1.1 j.2))) ^ 2 ≤ (1 + (n : ℝ) ^ 2) * K n ^ 2 := by
    intro n a hn
    have hbes := bessel_modes (Finset.Icc (-(N : ℤ)) (N : ℤ))
      ((schurCompCLM a).comp ((fderiv ℝ (schurDefect n) v).restrictScalars ℝ |>.comp (ContinuousLinearMap.id ℝ SchurH1)))
      (K n) (hK0 n) (fun x => by
        rw [ContinuousLinearMap.comp_apply, schurCompCLM_apply]
        exact (abs_schurComp_le a _).trans (((fderiv ℝ (schurDefect n) v).le_opNorm x).trans
          (mul_le_mul_of_nonneg_right (hK n hn) (norm_nonneg _))))
    have hsum : ∑ j : ModeIdx N, (schurComp a (fderiv ℝ (schurDefect n) v (schurOb j.1.1 j.2))) ^ 2 =
        ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((schurComp a (fderiv ℝ (schurDefect n) v (schurOb m false))) ^ 2 +
          (schurComp a (fderiv ℝ (schurDefect n) v (schurOb m true))) ^ 2) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun m =>
        (schurComp a (fderiv ℝ (schurDefect n) v (schurOb m true))) ^ 2 +
          (schurComp a (fderiv ℝ (schurDefect n) v (schurOb m false))) ^ 2)]
      refine Finset.sum_congr rfl fun m _ => by ring
    have hbes' : ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((schurComp a (fderiv ℝ (schurDefect n) v (schurOb m false))) ^ 2 +
          (schurComp a (fderiv ℝ (schurDefect n) v (schurOb m true))) ^ 2) ≤ K n ^ 2 := by
      simpa [schurCompCLM_apply] using hbes
    calc ∑ j : ModeIdx N, (Real.sqrt (1 + (n : ℝ) ^ 2) *
          schurComp a (fderiv ℝ (schurDefect n) v (schurOb j.1.1 j.2))) ^ 2
        = (1 + (n : ℝ) ^ 2) * ∑ j : ModeIdx N, (schurComp a (fderiv ℝ (schurDefect n) v (schurOb j.1.1 j.2))) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (1 + (n : ℝ) ^ 2) * K n ^ 2 := by
          rw [hsum]
          exact mul_le_mul_of_nonneg_left hbes' (by positivity)
  have hent : ∀ (i j : ModeIdx N), schurFrobMat N S v i j =
      if i.1.1 ∈ S then Real.sqrt (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) *
        schurComp i.2 (fderiv ℝ (schurDefect i.1.1) v (schurOb j.1.1 j.2)) else 0 := fun i j => rfl
  have hrow' : ∀ (i : ModeIdx N), ∑ j : ModeIdx N, schurFrobMat N S v i j ^ 2 ≤
      if i.1.1 ∈ S then (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) * K i.1.1 ^ 2 else 0 := by
    intro i
    by_cases hn : i.1.1 ∈ S
    · simp only [hent, hn, if_true]
      exact hrow i.1.1 i.2 hn
    · simp [hent, hn]
  calc ∑ i : ModeIdx N, ∑ j : ModeIdx N, schurFrobMat N S v i j ^ 2
      ≤ ∑ i : ModeIdx N, (if i.1.1 ∈ S then (1 + ((i.1.1 : ℤ) : ℝ) ^ 2) * K i.1.1 ^ 2 else 0) :=
        Finset.sum_le_sum fun i _ => hrow' i
    _ = 2 * ∑ n ∈ S, (1 + (n : ℝ) ^ 2) * K n ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_bool]
        rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n =>
          (if n ∈ S then (1 + (n : ℝ) ^ 2) * K n ^ 2 else 0) + (if n ∈ S then (1 + (n : ℝ) ^ 2) * K n ^ 2 else 0))]
        have h2 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((if n ∈ S then (1 + (n : ℝ) ^ 2) * K n ^ 2 else 0) + (if n ∈ S then (1 + (n : ℝ) ^ 2) * K n ^ 2 else 0)) =
            2 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (if n ∈ S then (1 + (n : ℝ) ^ 2) * K n ^ 2 else 0) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
        rw [h2, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]

end NlsGge.Signed.Periodic
