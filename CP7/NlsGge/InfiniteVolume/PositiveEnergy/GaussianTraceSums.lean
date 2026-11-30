import NlsGge.InfiniteVolume.Moments.CovarianceMoments

/-! Scalar covariance sums for MO-17. No physical Gaussian is defined here. -/

open MeasureTheory Filter Set
open scoped ENNReal Topology
open NlsGge.Signed

noncomputable section
namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Rescaling a circle preserves the exact even series. -/
theorem evenSeries_div_scale (c : ℕ → ℝ) (L r : ℝ) :
    evenSeries (fun j => c j / L ^ (2 * j)) r = evenSeries c (r / L) := by
  unfold evenSeries
  apply tsum_congr
  intro j
  rw [div_pow]
  ring

theorem factorialWeight_div_scale (p b L : ℝ) (j : ℕ) :
    factorialWeight p (b / L) j = factorialWeight p b j / L ^ (2 * j) := by
  unfold factorialWeight
  rw [div_pow]
  ring

theorem factorialSymbol_div_scale (p b L r : ℝ) :
    factorialSymbol p (b / L) r = factorialSymbol p b (r / L) := by
  unfold factorialSymbol
  have he : factorialWeight p (b / L) = fun j => factorialWeight p b j / L ^ (2 * j) :=
    funext (factorialWeight_div_scale p b L)
  rw [he, evenSeries_div_scale]

/-- MO-16 gives finiteness at every fixed positive period, including periods below one.
Only finiteness is asserted; no uniform constant is claimed as the period shrinks. -/
theorem summable_derivative_covariance_all_periods
    {p b η : ℝ} (hp : 2 < p) (hb : 0 < b) (hη : 0 < η)
    (sc : ℕ → ℝ) (B_S : ℝ)
    (hsc : ∀ j, |sc j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries sc r)
    (j : ℕ) {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℤ => |2 * Real.pi * n / L| ^ (2 * j) /
      evenSeries sc (2 * Real.pi * n / L)) := by
  let c : ℕ → ℝ := fun k => sc k / L ^ (2 * k)
  have hc : ∀ k, |c k| ≤ B_S * factorialWeight p (b / L) k := by
    intro k
    dsimp only [c]
    rw [abs_div, abs_of_pos (pow_pos hL _), factorialWeight_div_scale, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hsc k) (pow_nonneg hL.le _)
  have hs : ∀ r, η * factorialSymbol p (b / L) r ≤ evenSeries c r := by
    intro r
    rw [factorialSymbol_div_scale, evenSeries_div_scale]
    exact hS (r / L)
  obtain ⟨C, _, hC⟩ := Moments.covariance_moments_same_radius p (b / L) η hp
    (div_pos hb hL) hη
  have hsum := (hC c B_S hc hs j 1 le_rfl).2.1
  have he : (fun n : ℤ => |2 * Real.pi * n / L| ^ (2 * j) /
      evenSeries sc (2 * Real.pi * n / L)) =
      fun n : ℤ => (L ^ (2 * j))⁻¹ *
        (|2 * Real.pi * n / 1| ^ (2 * j) / evenSeries c (2 * Real.pi * n / 1)) := by
    funext n
    rw [evenSeries_div_scale, abs_div, abs_of_pos hL, div_pow]
    simp only [div_one]
    ring
  rw [he]
  exact hsum.mul_left _

/-- Finite jet numerators may be summed only after each covariance series is summable. -/
theorem summable_finite_jet_covariance
    {p b η : ℝ} (hp : 2 < p) (hb : 0 < b) (hη : 0 < η)
    (sc : ℕ → ℝ) (B_S : ℝ)
    (hsc : ∀ j, |sc j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries sc r)
    (a : ℕ → ℝ) (s : Finset ℕ) {L : ℝ} (hL : 0 < L) :
    Summable (fun n : ℤ => (∑ j ∈ s, a j * (2 * Real.pi * n / L) ^ (2 * j)) /
      evenSeries sc (2 * Real.pi * n / L)) := by
  have hs (j : ℕ) : Summable (fun n : ℤ => a j *
      (|2 * Real.pi * n / L| ^ (2 * j) / evenSeries sc (2 * Real.pi * n / L))) :=
    (summable_derivative_covariance_all_periods hp hb hη sc B_S hsc hS j hL).mul_left _
  have hsum := (hasSum_sum (s := s) (fun j _ => (hs j).hasSum)).summable
  convert hsum using 1
  funext n
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw [show |2 * Real.pi * n / L| ^ (2 * j) = (2 * Real.pi * n / L) ^ (2 * j) by
    rw [pow_mul, pow_mul, sq_abs]]
  ring

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

theorem evenSeries_le_factorialSymbol {p b B : ℝ} (hp : 0 < p)
    (sc : ℕ → ℝ) (hsc : ∀ j, |sc j| ≤ B * factorialWeight p b j) (r : ℝ) :
    evenSeries sc r ≤ B * factorialSymbol p b r := by
  have hle := Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hsc j))
      (by rw [pow_mul]; positivity))
    (evenSeries_summable_of_bound hp hsc r)
    (by simpa only [mul_assoc] using (factorialSymbol_summable hp b r).mul_left B)
  simp_rw [mul_assoc] at hle
  rw [tsum_mul_left] at hle
  exact hle

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Nonnegative Tonelli sums with infinite total mass force their finite real partial
sums to diverge, after finiteness of every row has been established. -/
theorem trace_partial_sums_tendsto_atTop {ι : Type*} (f : ℕ → ι → ℝ)
    (h0 : ∀ j n, 0 ≤ f j n) (hs : ∀ j, Summable (f j))
    (htop : (∑' j, ∑' n, ENNReal.ofReal (f j n)) = ∞) :
    Tendsto (fun J : ℕ => ∑ j ∈ Finset.range J, ∑' n, f j n) atTop atTop := by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun j => tsum_nonneg (h0 j))).1
  intro hsum
  have he : (∑' j, ∑' n, ENNReal.ofReal (f j n)) =
      ∑' j, ENNReal.ofReal (∑' n, f j n) := by
    apply tsum_congr
    intro j
    exact (ENNReal.ofReal_tsum_of_nonneg (h0 j) (hs j)).symm
  exact hsum.tsum_ofReal_ne_top (he.symm.trans htop)

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- Positivity includes the constant term, so every real symbol value is at least one. -/
theorem one_le_factorialSymbol {p : ℝ} (hp : 0 < p) (b r : ℝ) :
    1 ≤ factorialSymbol p b r := by
  have h := (factorialSymbol_summable hp b r).le_tsum 0
    (fun j _ => mul_nonneg (factorialWeight_nonneg _ _ _) (by rw [pow_mul]; positivity))
  simpa only [factorialSymbol, evenSeries, factorialWeight_zero, mul_zero, pow_zero, mul_one] using h

/-- The whole absolute symbol dominates the signed symbol; no coefficientwise lower
bound or gap condition is imposed. -/
theorem evenSeries_le_absolute {p b B : ℝ} (hp : 0 < p) (β : ℕ → ℝ)
    (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j) (r : ℝ) :
    evenSeries β r ≤ evenSeries (fun j => |β j|) r := by
  have ha : ∀ j, |(|β j|)| ≤ B * factorialWeight p b j := by
    simpa only [abs_abs] using hβ
  exact Summable.tsum_le_tsum (fun j => mul_le_mul_of_nonneg_right (le_abs_self _) (by rw [pow_mul]; positivity))
    (evenSeries_summable_of_bound hp hβ r) (evenSeries_summable_of_bound hp ha r)

/-- Removing any fixed prefix leaves the source's whole-symbol coercivity at infinity. -/
theorem absolute_tail_symbol_eventually_lower
    {p b B κ R : ℝ} (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ)
    (hβ : IsAdmissibleWith p b β B κ R) (J₀ : ℕ) :
    ∀ᶠ r in cocompact ℝ,
      (κ / 2) * factorialSymbol p b r ≤
        ∑' j : ℕ, |β (j + J₀)| * r ^ (2 * (j + J₀)) := by
  classical
  let P : Polynomial ℝ := ∑ j ∈ Finset.range J₀, Polynomial.C |β j| * Polynomial.X ^ (2 * j)
  have hP (r : ℝ) : P.eval r = ∑ j ∈ Finset.range J₀, |β j| * r ^ (2 * j) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hκ : 0 < κ / 2 := by linarith [hβ.2.1]
  have ho := (polynomial_isLittleO_factorialSymbol hp hb P).bound hκ
  have hlarge : ∀ᶠ r : ℝ in cocompact ℝ, R ≤ |r| := by
    simpa only [Real.norm_eq_abs] using
      (tendsto_norm_cocompact_atTop (E := ℝ)).eventually (eventually_ge_atTop R)
  filter_upwards [ho, hlarge] with r hr hR
  have hF : 0 ≤ factorialSymbol p b r := (one_le_factorialSymbol (by linarith) b r).trans' (by norm_num)
  have hprefix : P.eval r ≤ (κ / 2) * factorialSymbol p b r := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hF] at hr
    exact (le_abs_self _).trans hr
  have ha : ∀ j, |(|β j|)| ≤ B * factorialWeight p b j := by
    simpa only [abs_abs] using hβ.2.2.2.1
  have hsum := (evenSeries_summable_of_bound (by linarith : 0 < p) ha r).sum_add_tsum_nat_add J₀
  have hdom := evenSeries_le_absolute (by linarith : 0 < p) β hβ.2.2.2.1 r
  have hlower := hβ.2.2.2.2 r hR
  rw [← hP] at hsum
  change P.eval r + _ = evenSeries (fun j => |β j|) r at hsum
  linarith only [hsum, hdom, hlower, hprefix]

/-- An infinite lattice with a positive lower bound has infinite nonnegative mass. -/
theorem tsum_ofReal_eq_top_of_uniform_lower {ι : Type*} [Infinite ι]
    (f : ι → ℝ) {c : ℝ} (hc : 0 < c) (hf : ∀ i, c ≤ f i) :
    ∑' i, ENNReal.ofReal (f i) = ∞ := by
  apply top_unique
  calc
    ∞ = ∑' _ : ι, ENNReal.ofReal c :=
      (ENNReal.tsum_const_eq_top_of_ne_zero (by simpa using hc)).symm
    _ ≤ ∑' i, ENNReal.ofReal (f i) := ENNReal.tsum_le_tsum fun i => ENNReal.ofReal_le_ofReal (hf i)

/-- Tonelli exposes the infinite completed covariance sum before any conversion to reals. -/
theorem completed_covariance_double_sum_eq_top
    {p b B : ℝ} (hp : 0 < p) (hB : 0 < B)
    (S : ℝ → ℝ) (hSpos : ∀ r, 0 < S r)
    (hSupper : ∀ r, S r ≤ B * factorialSymbol p b r)
    (ξ : ℤ → ℝ) :
    ∑' j : ℕ, ∑' n : ℤ,
      ENNReal.ofReal (factorialWeight p b j * ξ n ^ (2 * j) / S (ξ n)) = ∞ := by
  rw [ENNReal.tsum_comm]
  have he (n : ℤ) : (∑' j : ℕ,
      ENNReal.ofReal (factorialWeight p b j * ξ n ^ (2 * j) / S (ξ n))) =
      ENNReal.ofReal (factorialSymbol p b (ξ n) / S (ξ n)) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j => div_nonneg (mul_nonneg (factorialWeight_nonneg _ _ _) (by rw [pow_mul]; positivity))
        (hSpos _).le) ((factorialSymbol_summable hp b (ξ n)).div_const _),
      tsum_div_const]
    rfl
  simp_rw [he]
  apply tsum_ofReal_eq_top_of_uniform_lower _ (inv_pos.mpr hB)
  intro n
  apply (le_div_iff₀ (hSpos _)).2
  calc B⁻¹ * S (ξ n) ≤ B⁻¹ * (B * factorialSymbol p b (ξ n)) :=
      mul_le_mul_of_nonneg_left (hSupper _) (inv_nonneg.mpr hB.le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hB.ne', one_mul]

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The completed scalar derivative trace diverges at every fixed positive period. -/
theorem completed_derivative_trace_tendsto_atTop
    {p b η B : ℝ} (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hB : 0 < B)
    (sc : ℕ → ℝ) (hsc : ∀ j, |sc j| ≤ B * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries sc r)
    {L : ℝ} (hL : 0 < L) :
    Tendsto (fun J : ℕ => (1 / L) *
      ∑ j ∈ Finset.range J, ∑' n : ℤ,
        factorialWeight p b j * (2 * Real.pi * n / L) ^ (2 * j) /
          evenSeries sc (2 * Real.pi * n / L)) atTop atTop := by
  have hSpos (r : ℝ) : 0 < evenSeries sc r :=
    (mul_pos hη (lt_of_lt_of_le zero_lt_one (one_le_factorialSymbol (by linarith) b r))).trans_le (hS r)
  apply Tendsto.const_mul_atTop (one_div_pos.mpr hL)
  apply trace_partial_sums_tendsto_atTop
    (fun j (n : ℤ) => factorialWeight p b j * (2 * Real.pi * n / L) ^ (2 * j) /
      evenSeries sc (2 * Real.pi * n / L))
    (fun j n => div_nonneg (mul_nonneg (factorialWeight_nonneg _ _ _)
      (by rw [pow_mul]; positivity)) (hSpos _).le)
  · intro j
    have hs := (summable_derivative_covariance_all_periods hp hb hη sc B hsc hS j hL).mul_left
      (factorialWeight p b j)
    convert hs using 1
    funext n
    rw [show |2 * Real.pi * n / L| ^ (2 * j) = (2 * Real.pi * n / L) ^ (2 * j) by
      rw [pow_mul, pow_mul, sq_abs]]
    ring
  · exact completed_covariance_double_sum_eq_top (by linarith) hB (evenSeries sc) hSpos
      (evenSeries_le_factorialSymbol (by linarith) sc hsc) (fun n => 2 * Real.pi * n / L)

/-- A positive lower bound along any injected infinite sequence forces infinite ENNReal mass. -/
theorem tsum_ofReal_eq_top_of_injected_eventual_lower {ι : Type*}
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) (e : ℕ → ι) (he : Function.Injective e)
    {c : ℝ} (hc : 0 < c) (hlower : ∀ᶠ n in atTop, c ≤ f (e n)) :
    ∑' i, ENNReal.ofReal (f i) = ∞ := by
  by_contra htop
  have hs : Summable f := by
    simpa only [ENNReal.toReal_ofReal (hf _)] using ENNReal.summable_toReal htop
  have hzero := (hs.comp_injective he).tendsto_atTop_zero
  have hle : c ≤ 0 := ge_of_tendsto hzero hlower
  exact (not_le_of_gt hc) hle

/-- Absolute tails remain summable at each real frequency. -/
theorem summable_absolute_tail {p b B : ℝ} (hp : 0 < p) (β : ℕ → ℝ)
    (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j) (J₀ : ℕ) (r : ℝ) :
    Summable (fun j : ℕ => |β (j + J₀)| * r ^ (2 * (j + J₀))) := by
  have ha : ∀ j, |(|β j|)| ≤ B * factorialWeight p b j := by
    simpa only [abs_abs] using hβ
  have hs : Summable (fun j : ℕ => |β j| * r ^ (2 * j)) :=
    evenSeries_summable_of_bound hp ha r
  exact (summable_nat_add_iff J₀).2 hs

theorem tsum_ofReal_div_of_nonneg {ι : Type*} (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (hs : Summable f) {s : ℝ} (hs0 : 0 < s) :
    (∑' i, ENNReal.ofReal (f i / s)) = ENNReal.ofReal ((∑' i, f i) / s) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => div_nonneg (hf i) hs0.le)
    (hs.div_const s), tsum_div_const]

/-- The whole-symbol absolute tail lower bound divided by the SAME reference symbol. -/
theorem absolute_tail_ratio_eventually_lower
    {p b B κ R B_S : ℝ} (hp : 2 < p) (hb : 0 < b) (hB_S : 0 < B_S)
    (β : ℕ → ℝ) (hβ : IsAdmissibleWith p b β B κ R)
    (S : ℝ → ℝ) (hSpos : ∀ r, 0 < S r)
    (hSupper : ∀ r, S r ≤ B_S * factorialSymbol p b r) (J₀ : ℕ) :
    ∀ᶠ r in cocompact ℝ, κ / (2 * B_S) ≤
      (∑' j : ℕ, |β (j + J₀)| * r ^ (2 * (j + J₀))) / S r := by
  have hκ : 0 < κ := hβ.2.1
  have hc : 0 ≤ κ / (2 * B_S) := by positivity
  filter_upwards [absolute_tail_symbol_eventually_lower hp hb β hβ J₀] with r hr
  apply (le_div_iff₀ (hSpos r)).2
  calc
    κ / (2 * B_S) * S r ≤ κ / (2 * B_S) * (B_S * factorialSymbol p b r) :=
      mul_le_mul_of_nonneg_left (hSupper r) hc
    _ = (κ / 2) * factorialSymbol p b r := by field_simp
    _ ≤ _ := hr

/-- Positive physical lattice frequencies escape every compact subset of the line. -/
theorem physical_lattice_nat_tendsto_cocompact {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ => 2 * Real.pi * (n : ℝ) / L) atTop (cocompact ℝ) := by
  have hh : Tendsto (fun n : ℕ => (2 * Real.pi / L) * (n : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
  have he : (fun n : ℕ => 2 * Real.pi * (n : ℝ) / L) =
      fun n : ℕ => (2 * Real.pi / L) * (n : ℝ) := by funext n; ring
  rw [he]
  exact hh.mono_right atTop_le_cocompact

/-- The absolute coefficient tail has infinite lattice covariance mass. -/
theorem absolute_tail_covariance_double_sum_eq_top
    {p b B κ R B_S : ℝ} (hp : 2 < p) (hb : 0 < b) (hB_S : 0 < B_S)
    (β : ℕ → ℝ) (hβ : IsAdmissibleWith p b β B κ R)
    (S : ℝ → ℝ) (hSpos : ∀ r, 0 < S r)
    (hSupper : ∀ r, S r ≤ B_S * factorialSymbol p b r)
    (J₀ : ℕ) {L : ℝ} (hL : 0 < L) :
    ∑' j : ℕ, ∑' n : ℤ,
      ENNReal.ofReal (|β (j + J₀)| * (2 * Real.pi * n / L) ^ (2 * (j + J₀)) /
        S (2 * Real.pi * n / L)) = ∞ := by
  rw [ENNReal.tsum_comm]
  let A : ℝ → ℝ := fun r => ∑' j : ℕ, |β (j + J₀)| * r ^ (2 * (j + J₀))
  have hA0 (r : ℝ) : 0 ≤ A r := tsum_nonneg fun j =>
    mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity)
  have he (n : ℤ) : (∑' j : ℕ, ENNReal.ofReal
      (|β (j + J₀)| * (2 * Real.pi * n / L) ^ (2 * (j + J₀)) / S (2 * Real.pi * n / L))) =
      ENNReal.ofReal (A (2 * Real.pi * n / L) / S (2 * Real.pi * n / L)) :=
    tsum_ofReal_div_of_nonneg _
      (fun j => mul_nonneg (abs_nonneg _) (by rw [pow_mul]; positivity))
      (summable_absolute_tail (by linarith) β hβ.2.2.2.1 J₀ _) (hSpos _)
  simp_rw [he]
  have hκ : 0 < κ := hβ.2.1
  apply tsum_ofReal_eq_top_of_injected_eventual_lower
    (fun n : ℤ => A (2 * Real.pi * n / L) / S (2 * Real.pi * n / L))
    (fun n => div_nonneg (hA0 _) (hSpos _).le) (fun n : ℕ => (n : ℤ))
    Nat.cast_injective (show 0 < κ / (2 * B_S) by positivity)
  have hlarge := (physical_lattice_nat_tendsto_cocompact hL).eventually
    (absolute_tail_ratio_eventually_lower hp hb hB_S β hβ S hSpos hSupper J₀)
  simpa only [Int.cast_natCast] using hlarge

end NlsGge.InfiniteVolume.PositiveEnergy

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The absolute-tail scalar partial covariance trace diverges with the same b,
every finite starting order, and every positive period. -/
theorem absolute_tail_derivative_trace_tendsto_atTop
    {p b η B_S B κ R : ℝ} (hp : 2 < p) (hb : 0 < b) (hη : 0 < η) (hB_S : 0 < B_S)
    (sc : ℕ → ℝ) (hsc : ∀ j, |sc j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r, η * factorialSymbol p b r ≤ evenSeries sc r)
    (β : ℕ → ℝ) (hβ : IsAdmissibleWith p b β B κ R)
    (J₀ : ℕ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun J : ℕ => (1 / L) *
      ∑ j ∈ Finset.range J, ∑' n : ℤ,
        |β (j + J₀)| * (2 * Real.pi * n / L) ^ (2 * (j + J₀)) /
          evenSeries sc (2 * Real.pi * n / L)) atTop atTop := by
  have hSpos (r : ℝ) : 0 < evenSeries sc r :=
    (mul_pos hη (lt_of_lt_of_le zero_lt_one (one_le_factorialSymbol (by linarith) b r))).trans_le (hS r)
  apply Tendsto.const_mul_atTop (one_div_pos.mpr hL)
  apply trace_partial_sums_tendsto_atTop
    (fun j (n : ℤ) => |β (j + J₀)| * (2 * Real.pi * n / L) ^ (2 * (j + J₀)) /
      evenSeries sc (2 * Real.pi * n / L))
    (fun j n => div_nonneg (mul_nonneg (abs_nonneg _)
      (by rw [pow_mul]; positivity)) (hSpos _).le)
  · intro j
    have hs := (summable_derivative_covariance_all_periods hp hb hη sc B_S hsc hS
      (j + J₀) hL).mul_left |β (j + J₀)|
    convert hs using 1
    funext n
    rw [show |2 * Real.pi * n / L| ^ (2 * (j + J₀)) = (2 * Real.pi * n / L) ^ (2 * (j + J₀)) by
      rw [pow_mul, pow_mul, sq_abs]]
    ring
  · exact absolute_tail_covariance_double_sum_eq_top hp hb hB_S β hβ (evenSeries sc) hSpos
      (evenSeries_le_factorialSymbol (by linarith) sc hsc) J₀ hL

/-- Interchanging a finite jet sum and a covariance series is justified by row summability. -/
theorem finite_sum_covariance_tsum {ι : Type*} (f : ℕ → ι → ℝ) (s : Finset ℕ)
    (hs : ∀ j ∈ s, Summable (f j)) :
    (∑ j ∈ s, ∑' n, f j n) = ∑' n, ∑ j ∈ s, f j n :=
  (Summable.tsum_finsetSum hs).symm

end NlsGge.InfiniteVolume.PositiveEnergy
