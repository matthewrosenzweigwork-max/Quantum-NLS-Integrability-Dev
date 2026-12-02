import LiebLiniger.FixedPeriod.Quantum.CircleIntervalSectors
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Sign

/-! LLFP-EXT-BETHE / EXT-TRANSFER-EIGENVALUE support (F2, G3): the coordinate Bethe vector.

`betheChi ε k x` is the Davies-Korepin coordinate wavefunction (Davies-Korepin, CMA-R33-89, (I.5);
CONSULT-0004 §3)
  `χ_k(x) = Σ_{P ∈ S_N} sgn(P) ∏_{j>l} (k_{Pj} - k_{Pl} - i ε sgn(x_j - x_l)) exp(i Σ_a k_{Pa} x_a)`
on ordinary `x : Fin N → ℝ`, with `Real.sign` (sign `0` at ties).  This file proves the pointwise
permutation invariance `χ_k(x ∘ σ) = χ_k(x)` for ALL complex `k` and all `x` (G3), measurability, and
a box bound for complex `k`.  SUPPORT only: no eigenvalue/Bethe-equation statement is made here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.EXT.BetheChi

variable {N : ℕ}

/-- The Davies-Korepin chamber factor `∏_{j>l} (κ_j - κ_l - i ε sgn(x_j - x_l))`
(ordered pairs `l < j` in `Fin N`). -/
def chamberFactor (ε : ℝ) (κ : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∏ j : Fin N, ∏ l ∈ Finset.Iio j,
    (κ j - κ l - Complex.I * (ε : ℂ) * ((Real.sign (x j - x l) : ℝ) : ℂ))

/-- The plane wave `exp(i Σ_a q_a x_a)`. -/
def planeWave (q : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  Complex.exp (Complex.I * ∑ a, q a * (x a : ℂ))

/-- **The coordinate Bethe vector** (Davies-Korepin sum over permutations), unnormalized:
`χ_k(x) = Σ_P sgn(P) ∏_{j>l} (k_{Pj} - k_{Pl} - iε sgn(x_j - x_l)) exp(i Σ_a k_{Pa} x_a)`. -/
def betheChi (ε : ℝ) (k : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∑ P : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign P : ℤ) : ℂ) * chamberFactor ε (k ∘ P) x * planeWave (k ∘ P) x

/-! ### Permutation invariance (G3) -/

theorem planeWave_comp_perm (q : Fin N → ℂ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    planeWave (q ∘ σ) (x ∘ σ) = planeWave q x := by
  unfold planeWave
  congr 2
  exact Equiv.sum_comp σ (fun b => q b * (x b : ℂ))

theorem chamberFactor_comp_perm (ε : ℝ) (κ : Fin N → ℂ) (x : Fin N → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    chamberFactor ε (κ ∘ σ) (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * chamberFactor ε κ x := by
  have hanti : ∀ i j : Fin N,
      (fun i j : Fin N => κ j - κ i - Complex.I * (ε : ℂ) * ((Real.sign (x j - x i) : ℝ) : ℂ)) i j
        = -((fun i j : Fin N => κ j - κ i - Complex.I * (ε : ℂ) *
            ((Real.sign (x j - x i) : ℝ) : ℂ)) j i) := by
    intro i j
    have h : Real.sign (x i - x j) = - Real.sign (x j - x i) := by
      rw [← Real.sign_neg]; congr 1; ring
    simp only [h]
    push_cast
    ring
  have := Equiv.Perm.prod_Iio_comp_eq_sign_mul_prod σ hanti
  simpa [chamberFactor, Function.comp_apply] using this

theorem betheChi_comp_perm (ε : ℝ) (k : Fin N → ℂ) (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    betheChi ε k (x ∘ σ) = betheChi ε k x := by
  unfold betheChi
  rw [← Equiv.sum_comp (Equiv.mulRight σ⁻¹)
    (fun P : Equiv.Perm (Fin N) => ((Equiv.Perm.sign P : ℤ) : ℂ) *
      chamberFactor ε (k ∘ P) x * planeWave (k ∘ P) x)]
  refine Finset.sum_congr rfl fun P _ => ?_
  -- the term at `P` evaluated at `x ∘ σ` equals the term at `P * σ⁻¹` evaluated at `x`
  have hQ : Equiv.mulRight σ⁻¹ P = P * σ⁻¹ := rfl
  have hP : (k ∘ ⇑P) = (k ∘ ⇑(P * σ⁻¹)) ∘ ⇑σ := by
    funext a; simp
  have hs : ((Equiv.Perm.sign (P * σ⁻¹) : ℤ) : ℂ) =
      ((Equiv.Perm.sign P : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  rw [hQ, hP, chamberFactor_comp_perm, planeWave_comp_perm, hs]
  ring

/-! ### Measurability, continuity of the plane waves -/

theorem measurable_realSign : Measurable Real.sign := by
  unfold Real.sign
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
      measurable_const)

theorem measurable_chamberFactor (ε : ℝ) (κ : Fin N → ℂ) : Measurable (chamberFactor ε κ) := by
  unfold chamberFactor
  refine Finset.measurable_prod _ fun j _ => Finset.measurable_prod _ fun l _ => ?_
  have hd : Measurable fun x : Fin N → ℝ => x j - x l :=
    (measurable_pi_apply j).sub (measurable_pi_apply l)
  have h := measurable_realSign.comp hd
  exact measurable_const.sub (measurable_const.mul (Complex.measurable_ofReal.comp h))

theorem continuous_planeWave (q : Fin N → ℂ) : Continuous (planeWave q) := by
  unfold planeWave
  exact Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))))

theorem measurable_betheChi (ε : ℝ) (k : Fin N → ℂ) : Measurable (betheChi ε k) := by
  unfold betheChi
  exact Finset.measurable_sum _ fun P _ =>
    (measurable_const.mul (measurable_chamberFactor ε (k ∘ P))).mul
      (continuous_planeWave (k ∘ P)).measurable

/-! ### Boundedness on a box (complex `k` allowed) -/

theorem norm_signCast (P : Equiv.Perm (Fin N)) : ‖((Equiv.Perm.sign P : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign P) with h | h <;> rw [h] <;> simp

theorem norm_planeWave_le (q : Fin N → ℂ) (x : Fin N → ℝ) (R : ℝ) (hx : ∀ a, |x a| ≤ R) :
    ‖planeWave q x‖ ≤ Real.exp (R * ∑ a, |(q a).im|) := by
  unfold planeWave
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have him : (Complex.I * ∑ a, q a * (x a : ℂ)).re = -∑ a, (q a).im * x a := by
    simp [Complex.mul_re, Complex.im_sum, Complex.mul_im]
  rw [him, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : -((q a).im * x a) ≤ |(q a).im * x a| := neg_le_abs _
  rw [abs_mul] at h1
  exact h1.trans (by rw [mul_comm R]; exact mul_le_mul_of_nonneg_left (hx a) (abs_nonneg _))

theorem norm_chamberFactor_le (ε : ℝ) (κ : Fin N → ℂ) (x : Fin N → ℝ) :
    ‖chamberFactor ε κ x‖ ≤ ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (‖κ j - κ l‖ + |ε|) := by
  unfold chamberFactor
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => ?_
  refine (norm_sub_le _ _).trans ?_
  gcongr
  rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases Real.sign_apply_eq (x j - x l) with h | h | h <;> rw [h] <;> simp

/-- The explicit box constant. -/
def boxBound (ε : ℝ) (k : Fin N → ℂ) (R : ℝ) : ℝ :=
  ∑ P : Equiv.Perm (Fin N),
    (∏ j : Fin N, ∏ l ∈ Finset.Iio j, (‖k (P j) - k (P l)‖ + |ε|)) *
      Real.exp (R * ∑ a, |(k (P a)).im|)

theorem norm_betheChi_le (ε : ℝ) (k : Fin N → ℂ) (x : Fin N → ℝ) (R : ℝ)
    (hx : ∀ a, |x a| ≤ R) : ‖betheChi ε k x‖ ≤ boxBound ε k R := by
  unfold betheChi boxBound
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun P _ => ?_)
  rw [norm_mul, norm_mul, norm_signCast, one_mul]
  exact mul_le_mul (norm_chamberFactor_le ε (k ∘ P) x) (norm_planeWave_le (k ∘ P) x R hx)
    (norm_nonneg _) (Finset.prod_nonneg fun j _ => Finset.prod_nonneg fun l _ =>
      add_nonneg (norm_nonneg _) (abs_nonneg _))

/-! ### `MemLp` on the centered interval box `[-L/2, L/2]^N` -/

theorem ae_mem_box (L : ℝ) :
    ∀ᵐ x ∂(Quantum.transferCoordinateMeasure L N), ∀ a, |x a| ≤ L / 2 := by
  have hmeas : Quantum.transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ : Fin N => Set.Icc (-L / 2) (L / 2)) := by
    rw [Measure.restrict_pi_pi]
    rfl
  rw [hmeas]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ : Fin N => measurableSet_Icc)]
    with x hx a
  have := hx a (Set.mem_univ a)
  rw [abs_le]
  constructor <;> linarith [this.1, this.2, show -L / 2 = -(L / 2) by ring]

theorem betheChi_memLp (L ε : ℝ) (k : Fin N → ℂ) (p : ENNReal) :
    MemLp (betheChi ε k) p (Quantum.transferCoordinateMeasure L N) := by
  refine MemLp.of_bound (measurable_betheChi ε k).aestronglyMeasurable (boxBound ε k (L / 2)) ?_
  filter_upwards [ae_mem_box (N := N) L] with x hx
  exact norm_betheChi_le ε k x (L / 2) hx

end LiebLiniger.FixedPeriod.EXT.BetheChi
