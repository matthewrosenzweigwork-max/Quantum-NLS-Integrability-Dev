import Mathlib
import NlsGge.Hierarchy.Positive.Coercivity

/-!
# IN-CHARGE-INTERPOLATION proof, generic helpers (static worker)

The first three theorems are READ-ONLY COPIES of nls's reviewed generic helpers
(`wt/q2/NlsGge/Signed/ChargeInterpolationMoments.lean`, sha256 932248d196fad7d2c8b012f63e24b7e3aeeb2050fdcbaa6162b4e0a5935f806d, and
`wt/q2/NlsGge/Signed/ChargeInterpolation.lean`, sha256 a26686235ddf4ef8ccc3013e14a87fb4065efdf371f4096b6f971e5e9d2c3955),
placed in namespace `NlsGge.Signed.CIProof` so that the two modules can coexist.  New: `weighted_moment_interp`.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Signed.CIProof

/-- Hölder interpolation of nonnegative even moments, including the zeroth moment.
No normalization by the mass is required, so the zero measure is included. -/
theorem lintegral_even_moment_interpolation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (hf : AEMeasurable f μ)
    (j k : ℕ) (hjk : j < k) :
    (∫⁻ x, f x ^ (2 * j) ∂μ) ≤
      (μ Set.univ) ^ (1 - (j : ℝ) / k) *
        (∫⁻ x, f x ^ (2 * k) ∂μ) ^ ((j : ℝ) / k) := by
  by_cases hj : j = 0
  · subst j
    simp
  have hjp : (0 : ℝ) < j := by exact_mod_cast (Nat.pos_of_ne_zero hj)
  have hkp : (0 : ℝ) < k := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le j) hjk)
  have hjkr : (j : ℝ) < k := by exact_mod_cast hjk
  have hkj : 0 < (k : ℝ) - j := sub_pos.mpr hjkr
  have hpq : ((k : ℝ) / ((k : ℝ) - j)).HolderConjugate ((k : ℝ) / j) := by
    apply Real.holderConjugate_iff.mpr
    constructor
    · exact (lt_div_iff₀ hkj).mpr (by linarith only [hjp])
    · field_simp
      ring
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    (f := fun _ => 1) (g := fun x => f x ^ (2 * j))
    aemeasurable_const (hf.pow_const (2 * j))
  have he : (2 * j : ℝ) * ((k : ℝ) / j) = 2 * k := by field_simp
  have hi : 1 / ((k : ℝ) / ((k : ℝ) - j)) = 1 - (j : ℝ) / k := by field_simp
  simpa only [Pi.mul_apply, one_mul, ENNReal.one_rpow, lintegral_one,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, Nat.cast_mul, Nat.cast_ofNat,
    he, hi, one_div_div, div_one] using h

/-- Finite endpoint moments give a finite lower moment before real conversion.
This is an analytic helper, not a theorem about the concrete spectral measure. -/
theorem finite_even_moment_interpolation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ≥0∞) (hf : AEMeasurable f μ)
    (j k : ℕ) (hjk : j < k) (hμ : μ Set.univ ≠ ∞)
    (hk : (∫⁻ x, f x ^ (2 * k) ∂μ) ≠ ∞) :
    (∫⁻ x, f x ^ (2 * j) ∂μ) ≠ ∞ ∧
    (∫⁻ x, f x ^ (2 * j) ∂μ).toReal ≤
      (μ Set.univ).toReal ^ (1 - (j : ℝ) / k) *
        (∫⁻ x, f x ^ (2 * k) ∂μ).toReal ^ ((j : ℝ) / k) := by
  have ht0 : 0 ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have ht1 : (j : ℝ) / k < 1 := by
    apply (div_lt_one (by exact_mod_cast (show 0 < k by omega))).mpr
    exact_mod_cast hjk
  have hbound := lintegral_even_moment_interpolation μ f hf j k hjk
  have hfinite : (μ Set.univ) ^ (1 - (j : ℝ) / k) *
      (∫⁻ x, f x ^ (2 * k) ∂μ) ^ ((j : ℝ) / k) ≠ ∞ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.rpow_ne_top_of_nonneg (by linarith only [ht1]) hμ
    · exact ENNReal.rpow_ne_top_of_nonneg ht0 hk
  refine ⟨ne_top_of_le_ne_top hfinite hbound, ?_⟩
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow] using
    ENNReal.toReal_mono hfinite hbound

/-- Real even-moment interpolation for a finite positive measure. Both real
integrals are required to be integrable before their values are used. -/
theorem integral_even_moment_interpolation {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : AEMeasurable f μ) (j k : ℕ) (hjk : j < k)
    (hj : Integrable (fun x => f x ^ (2 * j)) μ)
    (hk : Integrable (fun x => f x ^ (2 * k)) μ) :
    (∫ x, f x ^ (2 * j) ∂μ) ≤
      (μ Set.univ).toReal ^ (1 - (j : ℝ) / k) *
        (∫ x, f x ^ (2 * k) ∂μ) ^ ((j : ℝ) / k) := by
  have hbridge (n : ℕ) (hn : Integrable (fun x => f x ^ (2 * n)) μ) :
      (∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ (2 * n) ∂μ) =
        ENNReal.ofReal (∫ x, f x ^ (2 * n) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hn
      (Filter.Eventually.of_forall fun x => (even_two_mul n).pow_nonneg (f x))]
    apply lintegral_congr
    intro x
    rw [← ENNReal.ofReal_pow (norm_nonneg _), ← norm_pow,
      Real.norm_of_nonneg ((even_two_mul n).pow_nonneg (f x))]
  have h := (finite_even_moment_interpolation μ (fun x => ENNReal.ofReal ‖f x‖)
    hf.norm.ennreal_ofReal j k hjk (measure_ne_top μ Set.univ)
    (by rw [hbridge k hk]; exact ENNReal.ofReal_ne_top)).2
  rw [hbridge j hj, hbridge k hk,
    ENNReal.toReal_ofReal (integral_nonneg fun x => (even_two_mul j).pow_nonneg (f x)),
    ENNReal.toReal_ofReal (integral_nonneg fun x => (even_two_mul k).pow_nonneg (f x))] at h
  exact h


/-- A finite nonnegative combination of sublinear powers is absorbed uniformly
on the nonnegative half-line. The constant is chosen before the scalar variable. -/
theorem finite_sublinear_power_absorption {ι : Type*} (s : Finset ι)
    (t a : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i < 1)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      (∑ i ∈ s, t i * x ^ a i) ≤ eps * x + C := by
  classical
  let delta : ℝ := eps / ((s.card : ℝ) + 1)
  have hdelta : 0 < delta := div_pos heps (by positivity)
  have hex : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x → i ∈ s →
      t i * x ^ a i ≤ delta * x + C := by
    intro i
    by_cases hi : i ∈ s
    ·
      obtain ⟨C, hC, hbound⟩ := NlsGge.Hierarchy.Positive.sublinear_power_absorption
        (a i) (t i) delta (ha0 i hi) (ha1 i hi) (ht i hi) hdelta
      refine ⟨C, hC, fun x hx _ => ?_⟩
      simpa only [Real.one_rpow, mul_one] using hbound 1 x zero_le_one hx
    · exact ⟨0, le_rfl, fun _ _ his => False.elim (hi his)⟩
  choose C hC hbound using hex
  refine ⟨∑ i ∈ s, C i, ?_, ?_⟩
  · exact Finset.sum_nonneg fun i hi => hC i
  · intro x hx
    calc
      _ ≤ ∑ i ∈ s, (delta * x + C i) :=
        Finset.sum_le_sum fun i hi => hbound i x hx hi
      _ = (s.card : ℝ) * delta * x + ∑ i ∈ s, C i := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
      _ ≤ eps * x + ∑ i ∈ s, C i := by
        refine add_le_add ?_ le_rfl
        apply mul_le_mul_of_nonneg_right _ hx
        dsimp only [delta]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (s.card : ℝ) + 1)]
        nlinarith only [heps]


/-- Moment interpolation for the positive weighted line measure `w dt` with `f(t) = 2t`. -/
theorem weighted_moment_interp (w : ℝ → ℝ) (hw0 : ∀ t, 0 ≤ w t) (hwm : AEMeasurable w volume)
    (hI : ∀ j : ℕ, Integrable (fun t : ℝ => (2 * t) ^ (2 * j) * w t)) (j k : ℕ) (hjk : j < k) :
    (∫ t, (2 * t) ^ (2 * j) * w t) ≤
      (∫ t, w t) ^ (1 - (j : ℝ) / k) * (∫ t, (2 * t) ^ (2 * k) * w t) ^ ((j : ℝ) / k) := by
  set ν : Measure ℝ := volume.withDensity fun t => ENNReal.ofReal (w t) with hν
  have hwm' : AEMeasurable (fun t => ENNReal.ofReal (w t)) volume := hwm.ennreal_ofReal
  have hf : AEMeasurable (fun t : ℝ => ENNReal.ofReal (|2 * t|)) ν :=
    (by fun_prop : Measurable fun t : ℝ => ENNReal.ofReal (|2 * t|)).aemeasurable
  have hmom : ∀ n : ℕ, ∫⁻ t, (ENNReal.ofReal |2 * t|) ^ (2 * n) ∂ν =
      ENNReal.ofReal (∫ t, (2 * t) ^ (2 * n) * w t) := by
    intro n
    rw [hν, lintegral_withDensity_eq_lintegral_mul₀ hwm' (by fun_prop : Measurable fun t : ℝ =>
      (ENNReal.ofReal |2 * t|) ^ (2 * n)).aemeasurable]
    have hnn : 0 ≤ᵐ[volume] fun t => (2 * t) ^ (2 * n) * w t :=
      Filter.Eventually.of_forall fun t => mul_nonneg ((even_two_mul n).pow_nonneg _) (hw0 t)
    rw [ofReal_integral_eq_lintegral_ofReal (hI n) hnn]
    apply lintegral_congr
    intro t
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (hw0 t) |>.symm.symm,
      mul_comm]
    congr 1
    rw [← abs_pow, abs_of_nonneg ((even_two_mul n).pow_nonneg _)]
  have hmass : ν Set.univ = ENNReal.ofReal (∫ t, w t) := by
    have h0 := hmom 0
    simpa using h0
  have hIn : ∀ n : ℕ, 0 ≤ ∫ t, (2 * t) ^ (2 * n) * w t := fun n =>
    integral_nonneg fun t => mul_nonneg ((even_two_mul n).pow_nonneg _) (hw0 t)
  have h0n : 0 ≤ ∫ t, w t := integral_nonneg hw0
  have hk0 : (0 : ℝ) ≤ (j : ℝ) / k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hk1 : (j : ℝ) / k < 1 := by
    rw [div_lt_one (by exact_mod_cast (show 0 < k by omega))]; exact_mod_cast hjk
  have h := lintegral_even_moment_interpolation ν (fun t => ENNReal.ofReal |2 * t|) hf j k hjk
  rw [hmom j, hmom k, hmass, ENNReal.ofReal_rpow_of_nonneg h0n (by linarith),
    ENNReal.ofReal_rpow_of_nonneg (hIn k) hk0, ← ENNReal.ofReal_mul (Real.rpow_nonneg h0n _),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg h0n _)
      (Real.rpow_nonneg (hIn k) _))] at h
  exact h

end NlsGge.Signed.CIProof
