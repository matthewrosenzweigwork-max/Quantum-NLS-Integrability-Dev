import LiebLiniger.FixedPeriod.Spectral.FullWeight
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Algebra.Order.Floor.Semiring

/-! The actual floor occupations and their weighted full-sequence convergence. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod
open Filter
open scoped Topology

/-- Source occupation at a mode: no upper mode cutoff. -/
def occupation (ε : ℝ) (E : ℤ → ℝ) (m : ℤ) : ℕ := ⌊E m / ε⌋₊

lemma scaled_floor_bounds {E ε : ℝ} (hE : 0 ≤ E) (hε : 0 < ε) :
    0 ≤ ε * (⌊E / ε⌋₊ : ℝ) ∧ ε * (⌊E / ε⌋₊ : ℝ) ≤ E ∧
    E - ε * (⌊E / ε⌋₊ : ℝ) < ε := by
  have hlo := Nat.floor_le (div_nonneg hE hε.le)
  have hhi := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one (E / ε))
  have hmul := (le_div_iff₀ hε).mp hlo
  exact ⟨mul_nonneg hε.le (Nat.cast_nonneg _), by nlinarith, by nlinarith⟩

lemma scaled_floor_error_tendsto {E : ℝ} (hE : 0 ≤ E) :
    Tendsto (fun ε : ℝ => |ε * (⌊E / ε⌋₊ : ℝ) - E|) (𝓝[>] 0) (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => abs_nonneg _))
    (g := fun ε : ℝ => ε) _ (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hb := scaled_floor_bounds hE hε
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
  linarith [hb.2.2]

/-- Summability of the physical mass forces a genuinely finite occupation support. -/
theorem occupation_finite_support (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) {ε : ℝ} (hε : 0 < ε) :
    Set.Finite {m | occupation ε E m ≠ 0} := by
  have hev : ∀ᶠ m in Filter.cofinite, E m < ε :=
    hs.tendsto_cofinite_zero.eventually (Iio_mem_nhds hε)
  apply (Filter.eventually_cofinite.mp hev).subset
  intro m hm
  have hn : 0 < occupation ε E m := Nat.pos_of_ne_zero hm
  have hdiv : 1 ≤ E m / ε := Nat.floor_pos.mp hn
  exact not_lt.mpr (by simpa only [one_mul] using (le_div_iff₀ hε).mp hdiv)


/-- Before using the real weighted error sum, establish its summability for
    each actual positive epsilon from the same summable physical moment. -/
theorem weighted_floor_error_summable (E w : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hw : ∀ m, 0 ≤ w m)
    (hs : Summable (fun m => w m * E m)) {ε : ℝ} (hε : 0 < ε) :
    Summable (fun m => w m * |ε * (occupation ε E m : ℝ) - E m|) := by
  apply hs.of_nonneg_of_le (fun m => mul_nonneg (hw m) (abs_nonneg _))
  intro m
  have hb := scaled_floor_bounds (hE m) hε
  apply mul_le_mul_of_nonneg_left _ (hw m)
  change |ε * (⌊E m / ε⌋₊ : ℝ) - E m| ≤ E m
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
  linarith only [hb.1]

/-- Tannery's theorem applies to the complete weighted occupation error, with
its summable physical action moment established before taking a real sum. -/
theorem weighted_floor_tendsto (E w : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hw : ∀ m, 0 ≤ w m)
    (hs : Summable (fun m => w m * E m)) :
    Tendsto (fun ε : ℝ => ∑' m, w m * |ε * (occupation ε E m : ℝ) - E m|)
      (𝓝[>] 0) (𝓝 0) := by
  have ht := tendsto_tsum_of_dominated_convergence hs
    (g := fun _ : ℤ => (0 : ℝ))
    (fun m => by simpa only [occupation, mul_zero] using
      (scaled_floor_error_tendsto (hE m)).const_mul (w m))
    (f := fun ε m => w m * |ε * (occupation ε E m : ℝ) - E m|) ?_
  · simpa only [tsum_zero] using ht
  · filter_upwards [self_mem_nhdsWithin] with ε hε m
    have hb := scaled_floor_bounds (hE m) hε
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw m) (abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (hw m)
    change |ε * (⌊E m / ε⌋₊ : ℝ) - E m| ≤ E m
    rw [abs_of_nonpos (sub_nonpos.mpr hb.2.1)]
    linarith [hb.1]


lemma occupation_zero_of_nonpos (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    {ε : ℝ} (hε : ε ≤ 0) (m : ℤ) : occupation ε E m = 0 := by
  apply Nat.floor_eq_zero.mpr
  exact (div_nonpos_of_nonneg_of_nonpos (hE m) hε).trans_lt zero_lt_one

/-- The literal Nat-floor formula is zero also at nonpositive epsilon, so its
    actual support is finite on the full parameter carrier without a fallback. -/
lemma occupation_finite_support_all (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) : Set.Finite {m | occupation ε E m ≠ 0} := by
  by_cases hε : 0 < ε
  · exact occupation_finite_support E hE hs hε
  · have he : {m | occupation ε E m ≠ 0} = ∅ := by
      ext m
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact not_not.mpr (occupation_zero_of_nonpos E hE (le_of_not_gt hε) m)
    rw [he]
    exact Set.finite_empty

/-- Actual finite particle number, summed over exactly the nonzero occupations.
    The summability argument funds the finite support rather than imposing a cutoff. -/
def particleNumber (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (ε : ℝ) : ℕ :=
  ∑ m ∈ (occupation_finite_support_all E hE hs ε).toFinset, occupation ε E m

/-- The exact source quantum mass epsilon times the finite particle count. -/
def occupationMass (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (ε : ℝ) : ℝ :=
  ε * (particleNumber E hE hs ε : ℝ)

lemma occupation_cast_summable (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) : Summable (fun m => (occupation ε E m : ℝ)) := by
  apply summable_of_hasFiniteSupport
  apply (occupation_finite_support_all E hE hs ε).subset
  intro m hm
  change (occupation ε E m : ℝ) ≠ 0 at hm
  exact fun h => hm (by simp [h])

lemma particleNumber_cast_eq_tsum (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) :
    (particleNumber E hE hs ε : ℝ) = ∑' m, (occupation ε E m : ℝ) := by
  classical
  rw [particleNumber, Nat.cast_sum]
  symm
  apply tsum_eq_sum
  intro m hm
  have hz : occupation ε E m = 0 := by
    by_contra hn
    exact hm ((occupation_finite_support_all E hE hs ε).mem_toFinset.mpr hn)
  simp only [hz, Nat.cast_zero]

lemma occupationMass_eq_tsum (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (ε : ℝ) :
    occupationMass E hE hs ε = ∑' m, ε * (occupation ε E m : ℝ) := by
  rw [occupationMass, particleNumber_cast_eq_tsum]
  exact ((occupation_cast_summable E hE hs ε).tsum_mul_left ε).symm

lemma occupationMass_nonneg (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ occupationMass E hE hs ε :=
  mul_nonneg hε (Nat.cast_nonneg _)

/-- The actual finite quantum mass never exceeds the summable physical mass. -/
theorem occupationMass_le (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) {ε : ℝ} (hε : 0 < ε) :
    occupationMass E hE hs ε ≤ ∑' m, E m := by
  rw [occupationMass_eq_tsum]
  exact ((occupation_cast_summable E hE hs ε).mul_left ε).tsum_le_tsum
    (fun m => (scaled_floor_bounds (hE m) hε).2.1) hs

/-- The unweighted absolute occupation error is exactly the missing mass.
    All three series have already been shown summable before this identity. -/
lemma occupationMass_error_eq (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) {ε : ℝ} (hε : 0 < ε) :
    (∑' m, |ε * (occupation ε E m : ℝ) - E m|) =
      (∑' m, E m) - occupationMass E hE hs ε := by
  have hscaled := (occupation_cast_summable E hE hs ε).mul_left ε
  have herr : Summable (fun m => |ε * (occupation ε E m : ℝ) - E m|) := by
    simpa only [one_mul] using weighted_floor_error_summable E (fun _ => 1)
      hE (fun _ => zero_le_one) (by simpa only [one_mul] using hs) hε
  calc
    (∑' m, |ε * (occupation ε E m : ℝ) - E m|) =
        ∑' m, (E m - ε * (occupation ε E m : ℝ)) := by
      apply tsum_congr
      intro m
      change |ε * (⌊E m / ε⌋₊ : ℝ) - E m| = E m - ε * (⌊E m / ε⌋₊ : ℝ)
      rw [abs_of_nonpos (sub_nonpos.mpr (scaled_floor_bounds (hE m) hε).2.1)]
      ring
    _ = (∑' m, E m) - ∑' m, ε * (occupation ε E m : ℝ) := hs.tsum_sub hscaled
    _ = (∑' m, E m) - occupationMass E hE hs ε := by rw [occupationMass_eq_tsum]

/-- Full positive-epsilon mass convergence of the actual finite particle law. -/
theorem occupationMass_tendsto (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m) (hs : Summable E) :
    Tendsto (occupationMass E hE hs) (𝓝[>] (0 : ℝ)) (𝓝 (∑' m, E m)) := by
  have herr : Tendsto (fun ε : ℝ => ∑' m, |ε * (occupation ε E m : ℝ) - E m|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [one_mul] using weighted_floor_tendsto E (fun _ => 1)
      hE (fun _ => zero_le_one) (by simpa only [one_mul] using hs)
  have h := (tendsto_const_nhds (x := ∑' m, E m)).sub herr
  simp only [sub_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [occupationMass_error_eq E hE hs hε]
  ring

/-- The source S3-001 weighted statement for every fixed real power.
    Its summability is derived from the actual full-weight admissibility input. -/
theorem admissible_weighted_floor_tendsto {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ)))
    (s : ℝ) (hs : 0 ≤ s) :
    Tendsto (fun ε : ℝ => ∑' (m : ℤ),
      (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s *
        |ε * (occupation ε E m : ℝ) - E m|) (𝓝[>] 0) (𝓝 0) := by
  exact weighted_floor_tendsto E
    (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s)
    hE (fun m => Real.rpow_nonneg (by positivity) s)
    (Spectral.admissible_polynomial_moments b L hL E hE hAdm s)

/-- Zero physical mass forces the literal vacuum occupations, without ever
    constructing normalized quantiles. -/
theorem occupation_vacuum_of_mass_zero (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : (∑' m, E m) = 0) :
    (∀ m, E m = 0) ∧ (∀ ε m, occupation ε E m = 0) ∧
      (∀ ε, particleNumber E hE hs ε = 0) ∧
      (∀ ε, occupationMass E hE hs ε = 0) := by
  have hzero (m : ℤ) : E m = 0 := by
    apply le_antisymm _ (hE m)
    have hm := hs.le_tsum m (fun n _ => hE n)
    rwa [hM] at hm
  have hocc (ε : ℝ) (m : ℤ) : occupation ε E m = 0 := by
    simp only [occupation, hzero, zero_div, Nat.floor_zero]
  refine ⟨hzero, hocc, ?_, ?_⟩
  · intro ε
    simp only [particleNumber, hocc, Finset.sum_const_zero]
  · intro ε
    simp only [occupationMass, particleNumber, hocc, Finset.sum_const_zero,
      Nat.cast_zero, mul_zero]

/-- Source's immediate S3-002 consequence: positive mass gives eventual
    positivity and particle number divergence for the full epsilon family. -/
theorem particleNumber_tendsto_atTop (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m, E m) :
    Tendsto (particleNumber E hE hs) (𝓝[>] (0 : ℝ)) atTop := by
  apply tendsto_atTop.mpr
  intro B
  have hhalf : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∑' m, E m) / 2 < occupationMass E hE hs ε :=
    (occupationMass_tendsto E hE hs).eventually_const_lt (half_lt_self hM)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ε < (∑' m, E m) / (2 * ((B : ℝ) + 1)) := by
    have hp : 0 < (∑' m, E m) / (2 * ((B : ℝ) + 1)) := by positivity
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).eventually_lt_const hp
  filter_upwards [hhalf, hsmall, self_mem_nhdsWithin] with ε hεmass hεsmall hεpos
  by_contra hBN
  have hNB : (particleNumber E hE hs ε : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hBN))
  have hpos : (0 : ℝ) < ε := hεpos
  have hmul := mul_le_mul_of_nonneg_left hNB hpos.le
  have hupper := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((B : ℝ) + 1))).mp hεsmall
  change (∑' m, E m) / 2 < ε * (particleNumber E hE hs ε : ℝ) at hεmass
  nlinarith only [hmul, hupper, hεmass, hpos]


/-- The explicit lower mass bound used before introducing normalized quantiles. -/
theorem occupationMass_eventually_ge_half (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m, E m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), (∑' m, E m) / 2 ≤ occupationMass E hE hs ε := by
  exact ((occupationMass_tendsto E hE hs).eventually_const_lt
    (half_lt_self hM)).mono (fun _ h => h.le)

/-- In particular the actual number of Bethe roots is eventually nonzero. -/
theorem particleNumber_eventually_pos (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hs : Summable E) (hM : 0 < ∑' m, E m) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < particleNumber E hE hs ε := by
  exact (particleNumber_tendsto_atTop E hE hs hM).eventually (eventually_gt_atTop 0)

/-- Vacuum weighted errors vanish identically at every fixed power, including
    zero, before taking the positive-epsilon limit. -/
theorem weighted_floor_error_zero_of_mass_zero (E w : ℤ → ℝ)
    (hE : ∀ m, 0 ≤ E m) (hs : Summable E) (hM : (∑' m, E m) = 0) (ε : ℝ) :
    (∑' m, w m * |ε * (occupation ε E m : ℝ) - E m|) = 0 := by
  obtain ⟨hzero, hocc, _, _⟩ := occupation_vacuum_of_mass_zero E hE hs hM
  simp only [hzero, hocc, Nat.cast_zero, mul_zero, sub_zero, abs_zero, tsum_zero]

/-- Source mass convergence with the summability input actually realized by
    the admitted full hierarchy weight, rather than imposed separately. -/
theorem admissible_occupationMass_tendsto {c : ℕ → ℝ}
    (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hAdm : Summable (fun m : ℤ =>
      NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
        (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) :
    Tendsto (occupationMass E hE
      (Spectral.admissible_mass_energy_summable b L hL E hE hAdm).1)
      (𝓝[>] (0 : ℝ)) (𝓝 (∑' m, E m)) :=
  occupationMass_tendsto E hE
    (Spectral.admissible_mass_energy_summable b L hL E hE hAdm).1

end LiebLiniger.FixedPeriod
