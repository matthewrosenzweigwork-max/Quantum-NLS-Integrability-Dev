/-
Batch005 E2/E3/E4 statement skeleton, Part 3 of 4 (support-only, not rooted, no node credit).
Pieces: 0015-201, 0015-202, 0015-203, 0015-204, 0015-205, 0015-206, 0015-207, 0015-208, 0015-209, 0015-210.
`E234Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_P3_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace
open MeasureTheory Filter
namespace LiebLiniger.FixedPeriod.Quantum

-- B4-0015-201
-- NEW (name proposed)
theorem LLFPB4_B5_transfer_scalar_conj {N : ℕ}
    (L ε : ℝ) (k : Fin N → ℝ) (z : ℂ) :
    conj (LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) (conj z)) =
      LLFPB4_eigenvalue L ε (fun a => (k a : ℂ)) z := by
  simp only [LLFPB4_eigenvalue, map_add, map_mul, map_prod, map_sub, map_div₀, map_one, map_neg,
    map_ofNat, Complex.conj_I, Complex.conj_ofReal, Complex.conj_conj, ← Complex.exp_conj]
  refine (add_comm _ _).trans ?_
  congr 1 <;> congr 1 <;>
    first
    | exact Finset.prod_congr rfl fun x _ => by ring
    | (congr 1; ring)
  

-- B4-0015-202
-- NEW (name proposed)
theorem LLFPB4_B5_adjoint_pairing
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : ℂ → H →L[ℂ] H)
    (z α β : ℂ) (u v : H)
    (hadj : ContinuousLinearMap.adjoint (T z) = T (conj z))
    (hu : T z u = α • u)
    (hv : T (conj z) v = β • v) :
    (α - conj β) * inner ℂ v u = 0 := by
  have h1 : inner ℂ v (T z u) = inner ℂ (ContinuousLinearMap.adjoint (T z) v) u :=
    (ContinuousLinearMap.adjoint_inner_left (T z) u v).symm
  rw [hu, hadj, hv, inner_smul_right, inner_smul_left] at h1
  rw [sub_mul, sub_eq_zero]
  exact h1

-- B4-0015-203
-- NEW (name proposed)
noncomputable def LLFPB4_B5_rootPoly {N : ℕ} (k : Fin N → ℝ) :
    Polynomial ℂ :=
  ∏ a : Fin N, (Polynomial.X - Polynomial.C (k a : ℂ))

-- NEW (name proposed)
theorem LLFPB4_B5_shift_product {N : ℕ}
    (k : Fin N → ℝ) (z h : ℂ)
    (hz : ∀ a : Fin N, z ≠ (k a : ℂ)) :
    (∏ a : Fin N, (1 + h / (z - (k a : ℂ)))) =
      (LLFPB4_B5_rootPoly k).eval (z + h) /
        (LLFPB4_B5_rootPoly k).eval z := by
  unfold LLFPB4_B5_rootPoly
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  have : z - (k a : ℂ) ≠ 0 := sub_ne_zero.2 (hz a)
  field_simp
  ring

-- B4-0015-204
-- NEW (name proposed)
noncomputable def LLFPB4_B5_shiftCross
    (P Q : Polynomial ℂ) (h : ℂ) : Polynomial ℂ :=
  P.comp (Polynomial.X + Polynomial.C h) * Q -
    Q.comp (Polynomial.X + Polynomial.C h) * P

-- NEW (name proposed)
theorem LLFPB4_B5_clear_ray {N M : ℕ}
    (L ε : ℝ) (k : Fin N → ℝ) (l : Fin M → ℝ)
    (y : ℝ) (hy : 0 < y)
    (heq : LLFPB4_eigenvalue L ε (fun a => (k a : ℂ))
        (Complex.I * (y : ℂ)) =
      LLFPB4_eigenvalue L ε (fun a => (l a : ℂ))
        (Complex.I * (y : ℂ))) :
    let P := LLFPB4_B5_rootPoly k
    let Q := LLFPB4_B5_rootPoly l
    let z := Complex.I * (y : ℂ)
    (LLFPB4_B5_shiftCross P Q (Complex.I * (ε : ℂ))).eval z +
      (Real.exp (-L*y) : ℂ) *
        (LLFPB4_B5_shiftCross P Q (-Complex.I * (ε : ℂ))).eval z = 0 := by
  dsimp only
  generalize hz : Complex.I * (y : ℂ) = z at heq ⊢
  have him : z.im = y := by rw [← hz]; simp
  have hzk : ∀ a : Fin N, z ≠ (k a : ℂ) := by
    intro a h
    have h' := congrArg Complex.im h
    simp only [him, Complex.ofReal_im] at h'
    linarith
  have hzl : ∀ a : Fin M, z ≠ (l a : ℂ) := by
    intro a h
    have h' := congrArg Complex.im h
    simp only [him, Complex.ofReal_im] at h'
    linarith
  have hP0 : (LLFPB4_B5_rootPoly k).eval z ≠ 0 := by
    simp only [LLFPB4_B5_rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.2 (hzk a)
  have hQ0 : (LLFPB4_B5_rootPoly l).eval z ≠ 0 := by
    simp only [LLFPB4_B5_rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.2 (hzl a)
  have hPp := LLFPB4_B5_shift_product k z (Complex.I * (ε : ℂ)) hzk
  have hPm := LLFPB4_B5_shift_product k z (-(Complex.I * (ε : ℂ))) hzk
  have hQp := LLFPB4_B5_shift_product l z (Complex.I * (ε : ℂ)) hzl
  have hQm := LLFPB4_B5_shift_product l z (-(Complex.I * (ε : ℂ))) hzl
  simp only [LLFPB4_eigenvalue] at heq
  have hm1 : ∀ {n : ℕ} (K : Fin n → ℝ),
      ∏ a : Fin n, (1 - Complex.I * (ε : ℂ) / (z - (K a : ℂ))) =
        ∏ a : Fin n, (1 + (-(Complex.I * (ε : ℂ))) / (z - (K a : ℂ))) := by
    intro n K
    exact Finset.prod_congr rfl fun a _ => by ring
  rw [hm1 k, hm1 l, hPp, hPm, hQp, hQm] at heq
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Complex.exp ((y : ℂ) * (L : ℂ) / 2) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := by rw [hw]; exact Complex.exp_ne_zero _
  have hE1 : Complex.exp (-Complex.I * z * (L : ℂ) / 2) = w := by
    rw [hw, ← hz]
    congr 1
    linear_combination (-(y : ℂ) * (L : ℂ) / 2) * Complex.I_sq
  have hE2 : Complex.exp (Complex.I * z * (L : ℂ) / 2) = w⁻¹ := by
    rw [hw, ← Complex.exp_neg, ← hz]
    congr 1
    linear_combination ((y : ℂ) * (L : ℂ) / 2) * Complex.I_sq
  have hRe : ((Real.exp (-(L * y)) : ℝ) : ℂ) = w⁻¹ * w⁻¹ := by
    rw [hw, Complex.ofReal_exp, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hE1, hE2] at heq
  simp only [LLFPB4_B5_shiftCross, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, neg_mul]
  rw [hRe]
  generalize (LLFPB4_B5_rootPoly k) = P at *
  generalize (LLFPB4_B5_rootPoly l) = Q at *
  have key : (P.eval (z + Complex.I * (ε : ℂ)) * Q.eval z - Q.eval (z + Complex.I * (ε : ℂ)) * P.eval z) +
      w⁻¹ * w⁻¹ * (P.eval (z + -(Complex.I * (ε : ℂ))) * Q.eval z -
        Q.eval (z + -(Complex.I * (ε : ℂ))) * P.eval z) =
      w⁻¹ * P.eval z * Q.eval z *
        ((w * (P.eval (z + Complex.I * (ε : ℂ)) / P.eval z) +
            w⁻¹ * (P.eval (z + -(Complex.I * (ε : ℂ))) / P.eval z)) -
          (w * (Q.eval (z + Complex.I * (ε : ℂ)) / Q.eval z) +
            w⁻¹ * (Q.eval (z + -(Complex.I * (ε : ℂ))) / Q.eval z))) := by
    field_simp
    ring
  rw [key, heq, sub_self, mul_zero]

-- B4-0015-205
-- NEW (name proposed)
theorem LLFPB4_B5_exp_polynomial_ray (L : ℝ) (hL : 0 < L)
    (P : Polynomial ℂ) :
    Filter.Tendsto
      (fun y : ℝ => (Real.exp (-L*y) : ℂ) *
        P.eval (Complex.I * (y : ℂ)))
      Filter.atTop (nhds (0 : ℂ)) := by
  have hterm : ∀ j : ℕ, Filter.Tendsto
      (fun y : ℝ => ((y ^ j * Real.exp (-L * y) : ℝ) : ℂ)) Filter.atTop (nhds 0) := by
    intro j
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp
      (Filter.tendsto_id.const_mul_atTop hL)
    have h2 := h1.const_mul ((L ^ j)⁻¹)
    have h3 : Filter.Tendsto (fun y : ℝ => y ^ j * Real.exp (-L * y)) Filter.atTop (nhds 0) := by
      rw [mul_zero] at h2
      refine h2.congr fun y => ?_
      simp only [Function.comp, id]
      have hLj : L ^ j ≠ 0 := pow_ne_zero _ hL.ne'
      rw [mul_pow, neg_mul]
      field_simp
    have h4 := (Complex.continuous_ofReal.tendsto 0).comp h3
    rw [Complex.ofReal_zero] at h4
    exact h4
  have hsum : Filter.Tendsto (fun y : ℝ => ∑ i ∈ Finset.range (P.natDegree + 1),
      (P.coeff i * Complex.I ^ i) * ((y ^ i * Real.exp (-L * y) : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
    have := tendsto_finsetSum (Finset.range (P.natDegree + 1))
      (fun i _ => (hterm i).const_mul (P.coeff i * Complex.I ^ i))
    simpa using this
  refine Filter.Tendsto.congr (fun y => ?_) hsum
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

-- B4-0015-206
-- NEW (name proposed)
theorem LLFPB4_B5_polynomial_ray_rigidity (P : Polynomial ℂ)
    (hlim : Filter.Tendsto
      (fun y : ℝ => P.eval (Complex.I * (y : ℂ)))
      Filter.atTop (nhds (0 : ℂ))) :
    P = 0 := by
  by_contra hne
  rcases le_or_gt P.degree 0 with hd | hd
  · have hC := Polynomial.eq_C_of_degree_le_zero hd
    rw [hC] at hlim
    simp only [Polynomial.eval_C] at hlim
    have h0 : P.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
    exact hne (by rw [hC, h0]; simp)
  · have hn : Filter.Tendsto (fun y : ℝ => ‖P.eval (Complex.I * (y : ℂ))‖)
        Filter.atTop Filter.atTop :=
      Polynomial.tendsto_norm_atTop P hd (by
        simpa [norm_mul, Complex.norm_real] using Filter.tendsto_abs_atTop_atTop)
    exact not_tendsto_nhds_of_tendsto_atTop hn 0 (by simpa using hlim.norm)

-- B4-0015-207
-- NEW (name proposed)
theorem LLFPB4_B5_extract_shift_identity {N M : ℕ}
    (L ε : ℝ) (hL : 0 < L)
    (k : Fin N → ℝ) (l : Fin M → ℝ)
    (heq : ∀ y : ℝ, 0 < y →
      LLFPB4_eigenvalue L ε (fun a => (k a : ℂ))
          (Complex.I * (y : ℂ)) =
        LLFPB4_eigenvalue L ε (fun a => (l a : ℂ))
          (Complex.I * (y : ℂ))) :
    LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k)
      (LLFPB4_B5_rootPoly l) (Complex.I * (ε : ℂ)) = 0 := by
  have hray : ∀ y : ℝ, 0 < y →
      (LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k) (LLFPB4_B5_rootPoly l)
          (Complex.I * (ε : ℂ))).eval (Complex.I * (y : ℂ)) =
        -(((Real.exp (-L * y) : ℝ) : ℂ) *
          (LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k) (LLFPB4_B5_rootPoly l)
            (-Complex.I * (ε : ℂ))).eval (Complex.I * (y : ℂ))) := by
    intro y hy
    have h := LLFPB4_B5_clear_ray L ε k l y hy (heq y hy)
    simp only at h
    linear_combination h
  have hlim : Filter.Tendsto (fun y : ℝ =>
      (LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k) (LLFPB4_B5_rootPoly l)
          (Complex.I * (ε : ℂ))).eval (Complex.I * (y : ℂ))) Filter.atTop (nhds 0) := by
    have h5 := (LLFPB4_B5_exp_polynomial_ray L hL
      (LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k) (LLFPB4_B5_rootPoly l)
        (-Complex.I * (ε : ℂ)))).neg
    rw [neg_zero] at h5
    refine Filter.Tendsto.congr' ?_ h5
    filter_upwards [Filter.eventually_gt_atTop 0] with y hy
    exact (hray y hy).symm
  exact LLFPB4_B5_polynomial_ray_rigidity _ hlim

-- AUX-BEGIN LLFPB4_B5_shiftCross_top_coeff
theorem LLFPB5_aux_P3_rootPoly_comp {N : ℕ} (k : Fin N → ℝ) (h : ℂ) :
    (LLFPB4_B5_rootPoly k).comp (Polynomial.X + Polynomial.C h) =
      ∏ a : Fin N, (Polynomial.X - Polynomial.C ((k a : ℂ) - h)) := by
  unfold LLFPB4_B5_rootPoly
  rw [Polynomial.prod_comp]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_sub]
  ring

theorem LLFPB5_aux_P3_prod_monic {n : ℕ} (f : Fin n → ℂ) :
    (∏ a : Fin n, (Polynomial.X - Polynomial.C (f a))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

theorem LLFPB5_aux_P3_prod_natDegree {n : ℕ} (f : Fin n → ℂ) :
    (∏ a : Fin n, (Polynomial.X - Polynomial.C (f a))).natDegree = n := by
  simp [Polynomial.natDegree_finsetProd_X_sub_C_eq_card]

theorem LLFPB5_aux_P3_prod_nextCoeff {n : ℕ} (f : Fin n → ℂ) :
    (∏ a : Fin n, (Polynomial.X - Polynomial.C (f a))).nextCoeff = -∑ a, f a :=
  Polynomial.prod_X_sub_C_nextCoeff f

theorem LLFPB5_aux_P3_rootPoly_eval_ne {N : ℕ} (k : Fin N → ℝ) (x : ℂ)
    (hx : ∀ a : Fin N, x ≠ (k a : ℂ)) : (LLFPB4_B5_rootPoly k).eval x ≠ 0 := by
  simp only [LLFPB4_B5_rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => sub_ne_zero.2 (hx a)
-- AUX-END LLFPB4_B5_shiftCross_top_coeff

-- B4-0015-208
-- NEW (name proposed)
theorem LLFPB4_B5_shiftCross_top_coeff {N M : ℕ}
    (k : Fin N → ℝ) (l : Fin M → ℝ) (h : ℂ)
    (hdeg : 0 < N + M) :
    (LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k)
      (LLFPB4_B5_rootPoly l) h).coeff (N + M - 1) =
        h * ((N : ℂ) - (M : ℂ)) := by
  have hA : (LLFPB4_B5_rootPoly k).Monic := LLFPB5_aux_P3_prod_monic _
  have hB : (LLFPB4_B5_rootPoly l).Monic := LLFPB5_aux_P3_prod_monic _
  have hAc : ((LLFPB4_B5_rootPoly k).comp (Polynomial.X + Polynomial.C h)).Monic := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_monic _
  have hBc : ((LLFPB4_B5_rootPoly l).comp (Polynomial.X + Polynomial.C h)).Monic := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_monic _
  have dA : (LLFPB4_B5_rootPoly k).natDegree = N := LLFPB5_aux_P3_prod_natDegree _
  have dB : (LLFPB4_B5_rootPoly l).natDegree = M := LLFPB5_aux_P3_prod_natDegree _
  have dAc : ((LLFPB4_B5_rootPoly k).comp (Polynomial.X + Polynomial.C h)).natDegree = N := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_natDegree _
  have dBc : ((LLFPB4_B5_rootPoly l).comp (Polynomial.X + Polynomial.C h)).natDegree = M := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_natDegree _
  have nA : (LLFPB4_B5_rootPoly k).nextCoeff = -∑ a, (k a : ℂ) := LLFPB5_aux_P3_prod_nextCoeff _
  have nB : (LLFPB4_B5_rootPoly l).nextCoeff = -∑ a, (l a : ℂ) := LLFPB5_aux_P3_prod_nextCoeff _
  have nAc : ((LLFPB4_B5_rootPoly k).comp (Polynomial.X + Polynomial.C h)).nextCoeff =
      -∑ a, ((k a : ℂ) - h) := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_nextCoeff _
  have nBc : ((LLFPB4_B5_rootPoly l).comp (Polynomial.X + Polynomial.C h)).nextCoeff =
      -∑ a, ((l a : ℂ) - h) := by
    rw [LLFPB5_aux_P3_rootPoly_comp]; exact LLFPB5_aux_P3_prod_nextCoeff _
  have d1 : ((LLFPB4_B5_rootPoly k).comp (Polynomial.X + Polynomial.C h) *
      LLFPB4_B5_rootPoly l).natDegree = N + M := by
    rw [hAc.natDegree_mul hB, dAc, dB]
  have d2 : ((LLFPB4_B5_rootPoly l).comp (Polynomial.X + Polynomial.C h) *
      LLFPB4_B5_rootPoly k).natDegree = N + M := by
    rw [hBc.natDegree_mul hA, dBc, dA, add_comm]
  unfold LLFPB4_B5_shiftCross
  rw [Polynomial.coeff_sub]
  have c1 := Polynomial.nextCoeff_of_natDegree_pos (p := (LLFPB4_B5_rootPoly k).comp
    (Polynomial.X + Polynomial.C h) * LLFPB4_B5_rootPoly l) (by omega)
  have c2 := Polynomial.nextCoeff_of_natDegree_pos (p := (LLFPB4_B5_rootPoly l).comp
    (Polynomial.X + Polynomial.C h) * LLFPB4_B5_rootPoly k) (by omega)
  rw [d1] at c1
  rw [d2] at c2
  rw [← c1, ← c2, hAc.nextCoeff_mul hB, hBc.nextCoeff_mul hA, nAc, nBc, nA, nB]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring

-- B4-0015-209
-- NEW (name proposed)
theorem LLFPB4_B5_shiftCross_degree_eq {N M : ℕ}
    (k : Fin N → ℝ) (l : Fin M → ℝ) (h : ℂ) (hh : h ≠ 0)
    (hid : LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k)
      (LLFPB4_B5_rootPoly l) h = 0) :
    N = M := by
  by_cases hdeg : 0 < N + M
  · have h1 := LLFPB4_B5_shiftCross_top_coeff k l h hdeg
    rw [hid, Polynomial.coeff_zero] at h1
    have h2 : ((N : ℂ) - (M : ℂ)) = 0 :=
      (mul_eq_zero.mp h1.symm).resolve_left hh
    exact_mod_cast sub_eq_zero.mp h2
  · omega

-- B4-0015-210
-- NEW (name proposed)
theorem LLFPB4_B5_shiftCross_root_membership {N M : ℕ}
    (ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ) (l : Fin M → ℝ)
    (hid : LLFPB4_B5_shiftCross (LLFPB4_B5_rootPoly k)
      (LLFPB4_B5_rootPoly l) (Complex.I * (ε : ℂ)) = 0) :
    ∀ a : Fin N, ∃ b : Fin M, k a = l b := by
  intro a
  have h0 := congrArg (Polynomial.eval (k a : ℂ)) hid
  simp only [LLFPB4_B5_shiftCross, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_zero] at h0
  have hPa : (LLFPB4_B5_rootPoly k).eval (k a : ℂ) = 0 := by
    simp only [LLFPB4_B5_rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
  have hPs : (LLFPB4_B5_rootPoly k).eval ((k a : ℂ) + Complex.I * (ε : ℂ)) ≠ 0 := by
    apply LLFPB5_aux_P3_rootPoly_eval_ne
    intro c hc
    have := congrArg Complex.im hc
    simp at this
    linarith
  rw [hPa, mul_zero, sub_zero] at h0
  have hQa : (LLFPB4_B5_rootPoly l).eval (k a : ℂ) = 0 :=
    (mul_eq_zero.mp h0).resolve_left hPs
  simp only [LLFPB4_B5_rootPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hQa
  obtain ⟨b, _, hb⟩ := Finset.prod_eq_zero_iff.mp hQa
  exact ⟨b, by exact_mod_cast sub_eq_zero.mp hb⟩

end LiebLiniger.FixedPeriod.Quantum
