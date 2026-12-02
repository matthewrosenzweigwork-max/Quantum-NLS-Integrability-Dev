import LiebLiniger.FixedPeriod.Quantum.HusimiMoments
import Mathlib.RingTheory.Binomial
import Mathlib.Data.Nat.Choose.Multinomial

/-!
Multinomial rising-factorial summation and the finite-dimensional occupation radial moment.
The finite-sum induction follows the pinned Mathlib multinomial theorem's `piAntidiag`
decomposition; all coefficients remain the literal multinomial coefficients.
-/

noncomputable section
open MeasureTheory Set Finset Polynomial
open scoped Real

namespace LiebLiniger.FixedPeriod.Quantum

private lemma descPochhammer_neg_nat (n k : ℕ) :
    (descPochhammer ℤ k).smeval (-(n : ℝ)) =
      (-1 : ℝ) ^ k * (n.ascFactorial k : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast,
      pow_one, pow_zero, nsmul_eq_mul, mul_one]
    rw [ih, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, pow_succ]
    ring

/-- The two-block Vandermonde identity for ascending factorials. -/
theorem rising_factorial_vandermonde (a b r : ℕ) :
    (((a + b).ascFactorial r : ℕ) : ℝ) =
      ∑ p ∈ antidiagonal r,
        (r.choose p.1 : ℝ) * ((a.ascFactorial p.1 : ℝ) * (b.ascFactorial p.2 : ℝ)) := by
  have h := Ring.descPochhammer_smeval_add (R := ℝ)
    (r := -(a : ℝ)) (s := -(b : ℝ)) r (Commute.all ..)
  have hab : -(a : ℝ) + -(b : ℝ) = -((a + b : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hab, descPochhammer_neg_nat] at h
  simp_rw [descPochhammer_neg_nat] at h
  apply mul_left_cancel₀ (pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0))
  rw [h, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p.1 + p.2 = r := mem_antidiagonal.mp hp
  rw [← hp', pow_add]
  ring

/-- A literal multinomial sum over weak compositions of `r`. -/
def multinomialRisingSum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ k ∈ piAntidiag s r,
    (Nat.multinomial s k : ℝ) * ∏ i ∈ s, (a i).ascFactorial (k i)

/-- Multinomial Vandermonde, including the empty index set and degree zero. -/
theorem multinomial_rising_factorial_finset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℕ) (r : ℕ) :
    multinomialRisingSum s a r = ((s.sum a).ascFactorial r : ℝ) := by
  classical
  unfold multinomialRisingSum
  induction s using Finset.cons_induction generalizing r with
  | empty => cases r <;> simp [Nat.zero_ascFactorial]
  | cons i s hi ih =>
    rw [Finset.sum_cons, piAntidiag_cons, Finset.sum_disjiUnion]
    simp only [Finset.sum_map, addRightEmbedding_apply, Pi.add_apply,
      Nat.multinomial_cons, Finset.prod_cons, ite_true, Nat.cast_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', hi, ite_false, add_zero]
    have hterms : ∀ p : ℕ × ℕ, p ∈ antidiagonal r →
        (∑ k ∈ piAntidiag s p.2,
          (((k i + p.1 + s.sum k).choose (k i + p.1) : ℕ) : ℝ) *
            (Nat.multinomial s (k + fun j => if j = i then p.1 else 0) : ℝ) *
            ((a i).ascFactorial (k i + p.1) *
              ∏ j ∈ s, (a j).ascFactorial (k j + if j = i then p.1 else 0))) =
          (r.choose p.1 : ℝ) * ((a i).ascFactorial p.1 : ℝ) *
            ((s.sum a).ascFactorial p.2 : ℝ) := by
      intro p hp
      have heq : (∑ k ∈ piAntidiag s p.2,
          (((k i + p.1 + s.sum k).choose (k i + p.1) : ℕ) : ℝ) *
            (Nat.multinomial s (k + fun j => if j = i then p.1 else 0) : ℝ) *
            ((a i).ascFactorial (k i + p.1) *
              ∏ j ∈ s, (a j).ascFactorial (k j + if j = i then p.1 else 0))) =
          ∑ k ∈ piAntidiag s p.2,
            ((r.choose p.1 : ℝ) * ((a i).ascFactorial p.1 : ℝ)) *
              ((Nat.multinomial s k : ℝ) * ∏ j ∈ s, (a j).ascFactorial (k j)) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [mem_piAntidiag] at hk
        have hki : k i = 0 := not_imp_comm.1 (hk.2 i) hi
        rw [hki, zero_add, hk.1, mem_antidiagonal.mp hp]
        have hm : Nat.multinomial s (k + fun j => if j = i then p.1 else 0) =
            Nat.multinomial s k := by
          apply Nat.multinomial_congr
          intro j hj
          simp only [Pi.add_apply, ite_eq_right (ne_of_mem_of_not_mem hj hi), add_zero]
        have hprod : (∏ j ∈ s, (a j).ascFactorial (k j + if j = i then p.1 else 0)) =
            ∏ j ∈ s, (a j).ascFactorial (k j) := by
          apply Finset.prod_congr rfl
          intro j hj
          simp only [ite_eq_right (ne_of_mem_of_not_mem hj hi), add_zero]
        rw [hm, hprod]
        ring
      rw [heq, ← Finset.mul_sum, ih]
    rw [Finset.sum_congr rfl hterms]
    simpa only [mul_assoc] using (rising_factorial_vandermonde (a i) (s.sum a) r).symm

/-- Source occupation-vector version: the rising factorial starts at `|α|+d`. -/
theorem multinomial_rising_factorial {d : ℕ} (α : Fin d → ℕ) (r : ℕ) :
    multinomialRisingSum univ (fun j => α j + 1) r =
      (((∑ j, α j) + d).ascFactorial r : ℝ) := by
  rw [multinomial_rising_factorial_finset]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

lemma cast_ascFactorial_eq_factorial_div (n s : ℕ) :
    ((n + 1).ascFactorial s : ℝ) = ((n + s).factorial : ℝ) / (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply (eq_div_iff hn).mpr
  have h : (n.factorial : ℝ) * ((n + 1).ascFactorial s : ℝ) =
      ((n + s).factorial : ℝ) := by exact_mod_cast Nat.factorial_mul_ascFactorial n s
  simpa only [mul_comm] using h

/-- Literal factorial-quotient form of the source's multinomial identity (LLFP-Q2-006). -/
theorem multinomial_factorial_identity {d : ℕ} (α : Fin d → ℕ) (r : ℕ) :
    (∑ k ∈ piAntidiag (univ : Finset (Fin d)) r,
      ((r.factorial : ℝ) / ∏ j, (k j).factorial) *
        ∏ j, (((α j + k j).factorial : ℝ) / (α j).factorial)) =
      (((∑ j, α j) + d).ascFactorial r : ℝ) := by
  rw [← multinomial_rising_factorial α r]
  unfold multinomialRisingSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkdeg : ∑ j, k j = r := (mem_piAntidiag.mp hk).1
  have hm : (Nat.multinomial (univ : Finset (Fin d)) k : ℝ) =
      (r.factorial : ℝ) / ∏ j, ((k j).factorial : ℝ) := by
    have hpos : (∏ j, ((k j).factorial : ℝ)) ≠ 0 := by positivity
    apply (eq_div_iff hpos).mpr
    have hs : (∏ j, ((k j).factorial : ℝ)) *
        (Nat.multinomial (univ : Finset (Fin d)) k : ℝ) = (r.factorial : ℝ) := by
      have hs := Nat.multinomial_spec (univ : Finset (Fin d)) k
      rw [hkdeg] at hs
      exact_mod_cast hs
    simpa only [mul_comm] using hs
  rw [hm]
  simp only [Nat.cast_prod]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact (cast_ascFactorial_eq_factorial_div (α j) (k j)).symm

/-- Product of the concrete single-mode diagonal kernels on the finite complex plane. -/
def occupationProductKernel {d : ℕ} (ε : ℝ) (α : Fin d → ℕ) (z : Fin d → ℂ) : ℝ :=
  ∏ j, coherentOccupationKernel ε (α j) (z j)

/-- A radial moment in the genuine finite-mode occupation density. -/
def occupationRadialMoment {d : ℕ} (ε : ℝ) (α : Fin d → ℕ) (r : ℕ) : ℝ :=
  ∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r * occupationProductKernel ε α z

lemma occupation_radial_integrand_expand {d : ℕ} (ε : ℝ) (α : Fin d → ℕ)
    (r : ℕ) (z : Fin d → ℂ) :
    (∑ j, ‖z j‖ ^ 2) ^ r * occupationProductKernel ε α z =
      ∑ k ∈ piAntidiag (univ : Finset (Fin d)) r,
        (Nat.multinomial univ k : ℝ) *
          ∏ j, ‖z j‖ ^ (2 * k j) * coherentOccupationKernel ε (α j) (z j) := by
  rw [Finset.sum_pow_eq_sum_piAntidiag]
  unfold occupationProductKernel
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [← pow_mul, Finset.prod_mul_distrib]
  ring

lemma integrable_occupationRadialMoment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (∑ j, ‖z j‖ ^ 2) ^ r * occupationProductKernel ε α z) := by
  simp_rw [occupation_radial_integrand_expand]
  apply integrable_finsetSum
  intro k hk
  exact (integrable_product_coherentOccupationMoment ε hε α k).const_mul _

lemma integral_product_coherentOccupationMoment_ascFactorial {d : ℕ} (ε : ℝ)
    (hε : 0 < ε) (α k : Fin d → ℕ) :
    (∫ z : Fin d → ℂ,
      ∏ j, ‖z j‖ ^ (2 * k j) * coherentOccupationKernel ε (α j) (z j)) =
      ε ^ (∑ j, k j) * ∏ j, ((α j + 1).ascFactorial (k j) : ℝ) := by
  have _hi := integrable_product_coherentOccupationMoment ε hε α k
  rw [integral_fintype_prod_volume_eq_prod
    (fun j (z : ℂ) => ‖z‖ ^ (2 * k j) * coherentOccupationKernel ε (α j) z)]
  change (∏ j, coherentOccupationMoment ε (α j) (k j)) = _
  simp_rw [coherent_diagonal_moment_ascFactorial ε _ _ hε]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

/-- Exact finite-dimensional radial moment for each occupation-basis density. -/
theorem occupation_radial_moment {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) (r : ℕ) :
    occupationRadialMoment ε α r =
      ε ^ r * (((∑ j, α j) + d).ascFactorial r : ℝ) := by
  have _hi := integrable_occupationRadialMoment ε hε α r
  unfold occupationRadialMoment
  simp_rw [occupation_radial_integrand_expand]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul,
      integral_product_coherentOccupationMoment_ascFactorial ε hε α]
    have hsum : (∑ k ∈ piAntidiag (univ : Finset (Fin d)) r,
        (Nat.multinomial univ k : ℝ) *
          (ε ^ (∑ j, k j) * ∏ j, ((α j + 1).ascFactorial (k j) : ℝ))) =
        ε ^ r * multinomialRisingSum univ (fun j => α j + 1) r := by
      unfold multinomialRisingSum
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [(mem_piAntidiag.mp hk).1]
      simp only [Nat.cast_prod]
      ring
    rw [hsum, multinomial_rising_factorial]
  · intro k hk
    exact (integrable_product_coherentOccupationMoment ε hε α k).const_mul _

/-- A concrete finite diagonal occupation-state density. -/
def finiteOccupationDensity {ι : Type*} [Fintype ι] {d : ℕ} (ε : ℝ)
    (α : ι → Fin d → ℕ) (w : ι → ℝ) (z : Fin d → ℂ) : ℝ :=
  ∑ i, w i * occupationProductKernel ε (α i) z

lemma finiteOccupationDensity_nonneg {ι : Type*} [Fintype ι] {d : ℕ} (ε : ℝ)
    (hε : 0 < ε) (α : ι → Fin d → ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (z : Fin d → ℂ) : 0 ≤ finiteOccupationDensity ε α w z := by
  apply Finset.sum_nonneg
  intro i hi
  apply mul_nonneg (hw i)
  unfold occupationProductKernel
  exact Finset.prod_nonneg fun j hj => coherentOccupationKernel_nonneg ε hε _ _

lemma finiteOccupationDensity_radial_expand {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (α : ι → Fin d → ℕ) (w : ι → ℝ) (r : ℕ) (z : Fin d → ℂ) :
    (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationDensity ε α w z =
      ∑ i, w i * ((∑ j, ‖z j‖ ^ 2) ^ r * occupationProductKernel ε (α i) z) := by
  unfold finiteOccupationDensity
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring

/-- Every radial moment of a finite occupation mixture is integrable. -/
theorem integrable_finiteOccupationDensity_radial {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (w : ι → ℝ) (r : ℕ) :
    Integrable (fun z : Fin d → ℂ =>
      (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationDensity ε α w z) := by
  simp_rw [finiteOccupationDensity_radial_expand]
  apply integrable_finsetSum
  intro i hi
  exact (integrable_occupationRadialMoment ε hε (α i) r).const_mul (w i)

/-- Exact radial moment of a finite occupation mixture, with all diagonal weights explicit. -/
theorem finiteOccupationDensity_radial_moment {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (w : ι → ℝ) (r : ℕ) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationDensity ε α w z) =
      ∑ i, w i * (ε ^ r * (((∑ j, α i j) + d).ascFactorial r : ℝ)) := by
  have _hi := integrable_finiteOccupationDensity_radial ε hε α w r
  simp_rw [finiteOccupationDensity_radial_expand]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul]
    change w i * occupationRadialMoment ε (α i) r = _
    rw [occupation_radial_moment ε hε]
  · intro i hi
    exact (integrable_occupationRadialMoment ε hε (α i) r).const_mul (w i)

/-- Trace one of the positive diagonal weights gives probability-density normalization. -/
theorem integral_finiteOccupationDensity {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (w : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    (∫ z : Fin d → ℂ, finiteOccupationDensity ε α w z) = 1 := by
  have h := finiteOccupationDensity_radial_moment ε hε α w 0
  simpa only [pow_zero, one_mul, Nat.ascFactorial_zero, Nat.cast_one, mul_one, hw] using h

/-- The fixed-number radial estimate for every normalized positive finite occupation mixture. -/
theorem finiteOccupationDensity_radial_bound {ι : Type*} [Fintype ι] {d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (α : ι → Fin d → ℕ) (w : ι → ℝ)
    (hwpos : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (N r : ℕ) (hd : 1 ≤ d) (hN : ∀ i, ∑ j, α i j ≤ N) :
    (∫ z : Fin d → ℂ, (∑ j, ‖z j‖ ^ 2) ^ r * finiteOccupationDensity ε α w z) ≤
      (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
  rw [finiteOccupationDensity_radial_moment ε hε]
  calc
    (∑ i, w i * (ε ^ r * (((∑ j, α i j) + d).ascFactorial r : ℝ))) ≤
        ∑ i, w i * (ε * ((N + d + r - 1 : ℕ) : ℝ)) ^ r := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hwpos i)
      have hm : (((∑ j, α i j) + d).ascFactorial r : ℝ) ≤
          ((N + d).ascFactorial r : ℝ) := by
        exact_mod_cast Nat.ascFactorial_le r (Nat.add_le_add_right (hN i) d)
      exact (mul_le_mul_of_nonneg_left hm (pow_nonneg hε.le r)).trans
        (scaled_ascFactorial_bound ε hε.le N d r hd)
    _ = _ := by rw [← Finset.sum_mul, hw, one_mul]

end LiebLiniger.FixedPeriod.Quantum
