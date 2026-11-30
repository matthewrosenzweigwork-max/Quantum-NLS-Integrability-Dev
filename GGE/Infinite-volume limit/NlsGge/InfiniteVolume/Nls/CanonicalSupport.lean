import NlsGge.InfiniteVolume.Nls.CanonicalSupportCells
import NlsGge.InfiniteVolume.Nls.BorelClass
import NlsGge.InfiniteVolume.Probability.PointwiseErgodic
import NlsGge.InfiniteVolume.Probability.ProductConditionalExpectation

/-!
# Stationary first moments and canonical averaged support


The rational-interval event is countable. A rational-grid step approximation
extends convergence to every compact continuous test on that same event.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology CompactlySupported

namespace NlsGge.InfiniteVolume.Nls

/-- Rational half-open steps approximate a compact continuous test, with all
errors supported on one fixed compact interval. -/
theorem exists_rational_step_approx (φ : C_c(ℝ, ℝ)) :
    ∃ M : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (S : Finset ℤ) (l r : ℤ → ℚ) (c : ℤ → ℝ),
        (∀ k ∈ S, Set.Ico (l k : ℝ) (r k : ℝ) ⊆ Set.Icc (-(M : ℝ)) M) ∧
        ∀ x : ℝ,
          |φ x - ∑ k ∈ S, (Set.Ico (l k : ℝ) (r k : ℝ)).indicator (fun _ => c k) x| ≤
            (Set.Icc (-(M : ℝ)) M).indicator (fun _ => ε) x := by
  classical
  obtain ⟨m, hm⟩ := Probability.exists_nat_interval_containing_tsupport φ
  let M := m + 1
  refine ⟨M, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hφ⟩ := Metric.uniformContinuous_iff.mp (CompactlySupportedContinuousMapClass.uniformContinuous φ) ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  let d : ℝ := (n : ℝ) + 1
  have hd : 0 < d := by dsimp [d]; positivity
  let S := Finset.Ico (-((M * (n + 1) : ℕ) : ℤ)) ((M * (n + 1) : ℕ) : ℤ)
  let l : ℤ → ℚ := fun k => (k : ℚ) / (n + 1 : ℚ)
  let r : ℤ → ℚ := fun k => ((k : ℚ) + 1) / (n + 1 : ℚ)
  let c : ℤ → ℝ := fun k => φ ((k : ℝ) / d)
  have hl (k : ℤ) : (l k : ℝ) = (k : ℝ) / d := by simp [l, d]
  have hr (k : ℤ) : (r k : ℝ) = ((k : ℝ) + 1) / d := by simp [r, d]
  have hSd (k : ℤ) (hk : k ∈ S) : -(M : ℝ) * d ≤ (k : ℝ) ∧
      (k : ℝ) + 1 ≤ (M : ℝ) * d := by
    have hk' := Finset.mem_Ico.mp hk
    constructor
    · have h := (Int.cast_le (R := ℝ)).mpr hk'.1
      simpa [d, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
    · have h := (Int.cast_le (R := ℝ)).mpr (by omega : k + 1 ≤ ((M * (n + 1) : ℕ) : ℤ))
      simpa [d, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using h
  have hsub (k : ℤ) (hk : k ∈ S) :
      Set.Ico (l k : ℝ) (r k : ℝ) ⊆ Set.Icc (-(M : ℝ)) M := by
    intro x hx
    rw [hl, hr] at hx
    obtain ⟨hkl, hkr⟩ := hSd k hk
    exact ⟨by nlinarith [(div_le_iff₀ hd).mp hx.1],
      by nlinarith [(lt_div_iff₀ hd).mp hx.2]⟩
  refine ⟨S, l, r, c, hsub, fun x => ?_⟩
  by_cases hx : x ∈ Set.Ico (-(M : ℝ)) M
  · let j : ℤ := ⌊x * d⌋
    have hjl : (j : ℝ) ≤ x * d := Int.floor_le _
    have hjr : x * d < (j : ℝ) + 1 := Int.lt_floor_add_one _
    have hjS : j ∈ S := by
      apply Finset.mem_Ico.mpr
      constructor
      · apply Int.le_floor.mpr
        have hcast : (((-((M * (n + 1) : ℕ) : ℤ)) : ℤ) : ℝ) = -(M : ℝ) * d := by
          simp [d, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        nlinarith [hx.1]
      · apply (Int.cast_lt (R := ℝ)).mp
        have hcast : (((M * (n + 1) : ℕ) : ℤ) : ℝ) = (M : ℝ) * d := by
          simp [d, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        nlinarith [hx.2]
    have hjx : x ∈ Set.Ico (l j : ℝ) (r j : ℝ) := by
      rw [hl, hr]
      exact ⟨(div_le_iff₀ hd).mpr hjl, (lt_div_iff₀ hd).mpr hjr⟩
    have hsum : (∑ k ∈ S, (Set.Ico (l k : ℝ) (r k : ℝ)).indicator (fun _ => c k) x) = c j := by
      rw [Finset.sum_eq_single j]
      · exact Set.indicator_of_mem hjx _
      · intro k _ hkj
        apply Set.indicator_of_notMem
        intro hkx
        rw [hl, hr] at hkx
        have hk1 := (div_le_iff₀ hd).mp hkx.1
        have hk2 := (lt_div_iff₀ hd).mp hkx.2
        have hkj' : k = j := by
          have h1 : k ≤ j := Int.le_floor.mpr hk1
          have h2 : j < k + 1 := Int.floor_lt.mpr (by simpa only [Int.cast_add, Int.cast_one] using hk2)
          omega
        exact hkj hkj'
      · exact fun h => (h hjS).elim
    rw [hsum, Set.indicator_of_mem (show x ∈ Set.Icc (-(M : ℝ)) M from ⟨hx.1, hx.2.le⟩)]
    have hdist : dist x ((j : ℝ) / d) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (by nlinarith [(div_le_iff₀ hd).mpr hjl])]
      have hsmall : x - (j : ℝ) / d < 1 / d := by
        apply (mul_lt_mul_iff_left₀ hd).mp
        field_simp
        nlinarith
      exact hsmall.trans hn
    have hv : |φ x - c j| < ε := by simpa only [Real.dist_eq, c] using hφ hdist
    exact hv.le
  · have hzero : φ x = 0 := by
      apply Probability.compactlySupported_eq_zero_of_not_mem_tsupport
      intro hxt
      have hxm := hm hxt
      apply hx
      dsimp [M]
      constructor <;> push_cast <;> linarith [hxm.1, hxm.2]
    have hsum : (∑ k ∈ S, (Set.Ico (l k : ℝ) (r k : ℝ)).indicator (fun _ => c k) x) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      apply Set.indicator_of_notMem
      intro hkx
      obtain ⟨hkl, hkr⟩ := hSd k hk
      rw [hl, hr] at hkx
      apply hx
      exact ⟨by nlinarith [(div_le_iff₀ hd).mp hkx.1],
        by nlinarith [(lt_div_iff₀ hd).mp hkx.2]⟩
    rw [hzero, hsum, sub_self, abs_zero]
    exact Set.indicator_nonneg (fun _ _ => hε.le) _

/-- Rational-interval convergence and atomless local finiteness imply convergence
of all compact continuous tests. This uses one fixed sequence and one limit. -/
theorem tendsto_testIntegral_of_rational_Icc
    (ν : ℕ → Measure ℝ) (μ : Measure ℝ)
    [∀ n, IsFiniteMeasureOnCompacts (ν n)] [IsFiniteMeasureOnCompacts μ]
    [∀ n, NullSingletonClass (ν n)] [NullSingletonClass μ]
    (h : ∀ a b : ℚ, a ≤ b → Tendsto (fun n => (ν n).real (Set.Icc (a : ℝ) b))
      atTop (𝓝 (μ.real (Set.Icc (a : ℝ) b)))) (φ : C_c(ℝ, ℝ)) :
    Tendsto (fun n => ∫ t, φ t ∂ν n) atTop (𝓝 (∫ t, φ t ∂μ)) := by
  classical
  obtain ⟨M, happrox⟩ := exists_rational_step_approx φ
  let K : Set ℝ := Set.Icc (-(M : ℝ)) M
  have hmass : Tendsto (fun n => (ν n).real K) atTop (𝓝 (μ.real K)) := by
    simpa only [Rat.cast_neg, Rat.cast_natCast] using
      h (-(M : ℚ)) M (by have := Nat.cast_nonneg (α := ℚ) M; linarith)
  obtain ⟨B₀, hB₀⟩ := hmass.bddAbove_range
  let B := max (max B₀ (μ.real K)) 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hνB (n : ℕ) : (ν n).real K ≤ B :=
    (hB₀ (Set.mem_range_self n)).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hμB : μ.real K ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := ε / (3 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hB)
  obtain ⟨S, l, r, c, hsub, herr⟩ := happrox δ hδ
  let f : ℝ → ℝ := fun x =>
    ∑ k ∈ S, (Set.Ico (l k : ℝ) (r k : ℝ)).indicator (fun _ => c k) x
  have hfi (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] : Integrable f ρ := by
    apply integrable_finsetSum
    intro k _
    exact (integrableOn_const (measure_Ico_lt_top (μ := ρ)).ne).integrable_indicator measurableSet_Ico
  have hstep (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] [NullSingletonClass ρ] :
      (∫ x, f x ∂ρ) = ∑ k ∈ S, ρ.real (Set.Icc (l k : ℝ) (r k : ℝ)) * c k := by
    rw [show f = (fun x => ∑ k ∈ S,
      (Set.Ico (l k : ℝ) (r k : ℝ)).indicator (fun _ => c k) x) from rfl,
      integral_finsetSum S (fun k _ =>
        (integrableOn_const (measure_Ico_lt_top (μ := ρ)).ne).integrable_indicator measurableSet_Ico)]
    apply Finset.sum_congr rfl
    intro k _
    rw [integral_indicator measurableSet_Ico, restrict_Ico_eq_restrict_Icc, setIntegral_const,
      smul_eq_mul]
  have hfconv : Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
    simp_rw [hstep]
    apply tendsto_finsetSum
    intro k _
    apply Tendsto.mul_const
    by_cases hlr : l k ≤ r k
    · exact h _ _ hlr
    · have he : Set.Icc (l k : ℝ) (r k : ℝ) = ∅ :=
        Set.Icc_eq_empty_of_lt (by exact_mod_cast lt_of_not_ge hlr)
      simp only [he, measureReal_empty]
      exact tendsto_const_nhds
  have herror (ρ : Measure ℝ) [IsFiniteMeasureOnCompacts ρ] :
      |(∫ x, φ x ∂ρ) - ∫ x, f x ∂ρ| ≤ δ * ρ.real K := by
    rw [← integral_sub (f := fun x : ℝ => φ x)
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport) (hfi ρ)]
    have hg : Integrable (K.indicator (fun _ => δ)) ρ :=
      (integrableOn_const (isCompact_Icc.measure_lt_top (μ := ρ)).ne).integrable_indicator
        measurableSet_Icc
    have he := norm_integral_le_of_norm_le (f := fun x : ℝ => φ x - f x) hg
      (ae_of_all ρ (fun x => by simpa only [Real.norm_eq_abs, f, K] using herr x))
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul] at he
    simpa only [Real.norm_eq_abs, mul_comm] using he
  obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.mp hfconv (ε / 3) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have heν := (herror (ν n)).trans (mul_le_mul_of_nonneg_left (hνB n) hδ.le)
  have heμ := (herror μ).trans (mul_le_mul_of_nonneg_left hμB hδ.le)
  have hmid : |(∫ x, f x ∂ν n) - ∫ x, f x ∂μ| < ε / 3 := by
    simpa only [Real.dist_eq] using hn₀ n hn
  have hδB : δ * B = ε / 3 := by dsimp [δ]; field_simp
  rw [hδB] at heν heμ
  rw [Real.dist_eq]
  calc
    |(∫ x, φ x ∂ν n) - ∫ x, φ x ∂μ| ≤
        |(∫ x, φ x ∂ν n) - ∫ x, f x ∂ν n| +
        |(∫ x, f x ∂ν n) - ∫ x, f x ∂μ| +
        |(∫ x, φ x ∂μ) - ∫ x, f x ∂μ| := by
      simpa only [Real.dist_eq, abs_sub_comm (∫ x, f x ∂μ) (∫ x, φ x ∂μ)] using
        dist_triangle4 (∫ x, φ x ∂ν n) (∫ x, f x ∂ν n)
          (∫ x, f x ∂μ) (∫ x, φ x ∂μ)
    _ < ε := by linarith

/-- The centered ergodic theorem for one time interval, with finiteness on
all integer translates established before converting its cell sums to reals. -/
theorem ae_averagedEnergyMeasure_Icc_tendsto (p a b τ₀ τ₁ : ℝ)
    (P : Measure SmoothNlsPath) [IsProbabilityMeasure P]
    (hshift : MeasurePreserving (pathShift 0 1 0) P P)
    (hcell : (∫⁻ u, cellTimeEnergy p a b τ₀ τ₁ u ∂P) < ⊤) :
    ∀ᵐ u ∂P, ∀ hu : LocalEnergyIntegrable
      (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2),
      Tendsto (fun N => (averagedEnergyMeasure p a b ⟨u, hu⟩ N).1.real (Set.Icc τ₀ τ₁))
        atTop (𝓝 (P[(fun v => (cellTimeEnergy p a b τ₀ τ₁ v).toReal) |
          MeasurableSpace.invariants (pathShift 0 1 0)] u)) := by
  let F : SmoothNlsPath → ℝ := fun u => (cellTimeEnergy p a b τ₀ τ₁ u).toReal
  have hF : Integrable F P := integrable_toReal_of_lintegral_ne_top
    (measurable_cellTimeEnergy p a b τ₀ τ₁).aemeasurable hcell.ne
  have hfin : ∀ᵐ u ∂P, ∀ k : ℤ,
      cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (k : ℝ) 0 u) ≠ ⊤ := by
    apply ae_all_iff.mpr
    intro k
    have hk := measurePreserving_pathShift_int P hshift k
    have hm := (measurable_cellTimeEnergy p a b τ₀ τ₁).comp hk.measurable
    apply (ae_lt_top hm ?_).mono
    · exact fun _ h => h.ne
    · dsimp only [Function.comp_def]
      rw [hk.lintegral_comp (measurable_cellTimeEnergy p a b τ₀ τ₁)]
      exact hcell.ne
  have hL : Function.LeftInverse (pathShift 0 (-1) 0) (pathShift 0 1 0) := by
    intro u
    rw [pathShift_comp]
    norm_num
    exact pathShift_zero u
  have hR : Function.RightInverse (pathShift 0 (-1) 0) (pathShift 0 1 0) := by
    intro u
    rw [pathShift_comp]
    norm_num
    exact pathShift_zero u
  have hpoint := ((Probability.nonergodic_centered_averages P _ hshift F hF).2.2
    (pathShift 0 (-1) 0) (pathShiftHomeomorph 0 (-1) 0).measurable hL hR).1
  filter_upwards [hpoint, hfin] with u hlim hfu
  intro hu
  have heq (N : ℕ) :
      (averagedEnergyMeasure p a b ⟨u, hu⟩ N).1.real (Set.Icc τ₀ τ₁) =
        (2 * ((N + 1 : ℕ) : ℝ))⁻¹ *
          ((∑ k ∈ Finset.range (N + 1), F ((pathShift 0 1 0)^[k] u)) +
           ∑ k ∈ Finset.range (N + 1), F ((pathShift 0 (-1) 0)^[k + 1] u)) := by
    have hpfin (k : ℕ) :
        cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (k : ℝ) 0 u) ≠ ⊤ := by
      exact_mod_cast hfu (k : ℤ)
    have hnfin (k : ℕ) :
        cellTimeEnergy p a b τ₀ τ₁ (pathShift 0 (-((k : ℝ) + 1)) 0 u) ≠ ⊤ := by
      have hc : ((-(k : ℤ) - 1 : ℤ) : ℝ) = -((k : ℝ) + 1) := by
        push_cast
        ring
      rw [← hc]
      exact hfu _
    rw [Measure.real, averagedEnergyMeasure_apply_cellSums p a b τ₀ τ₁ ⟨u, hu⟩ N, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_add (ENNReal.sum_ne_top.mpr (fun k _ => hpfin k))
        (ENNReal.sum_ne_top.mpr (fun k _ => hnfin k)),
      ENNReal.toReal_sum (fun k _ => hpfin k), ENNReal.toReal_sum (fun k _ => hnfin k)]
    simp only [F, pathShift_spatial_iterate, mul_one, mul_neg_one, Nat.cast_add, Nat.cast_one]
  have hlim' := hlim.comp (tendsto_add_atTop_nat 1)
  exact hlim'.congr (fun N => (heq N).symm)

/-- A nonnegative density with finite integer-window integrals defines a locally
finite time measure. -/
theorem isFiniteMeasureOnCompacts_withDensity_of_integer_windows
    (g : ℝ → ℝ) (hg : ∀ t, 0 ≤ g t)
    (hi : ∀ m : ℕ, IntegrableOn g (Set.Icc (-(m : ℝ)) m) volume) :
    IsFiniteMeasureOnCompacts (volume.withDensity (fun t => ENNReal.ofReal (g t))) := by
  constructor
  intro K hK
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨m, hm⟩ := exists_nat_gt R
  have hsub : K ⊆ Set.Icc (-(m : ℝ)) m := by
    intro t ht
    have htR : |t| ≤ R := by simpa only [Real.norm_eq_abs] using hR t ht
    exact abs_le.mp (htR.trans hm.le)
  rw [withDensity_apply _ hK.isClosed.measurableSet]
  apply lt_of_le_of_lt (lintegral_mono_set hsub)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi m) (ae_of_all _ hg)]
  exact ENNReal.ofReal_lt_top

/-- NS-08: the common rational event and conditional time density give the
source canonical path class on one full event. -/
theorem ae_canonicalPathClass_of_stationary_energy_moment
    (p a b : ℝ) (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (P : ProbabilityMeasure SmoothNlsPath)
    (hsolution : ∀ᵐ u ∂(P : Measure SmoothNlsPath), IsSolution u)
    (hshift : MeasurePreserving (pathShift 0 1 0)
      (P : Measure SmoothNlsPath) (P : Measure SmoothNlsPath))
    (hcell : ∀ τ₀ τ₁ : ℝ, τ₀ ≤ τ₁ →
      (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc (0 : ℝ) 1,
        PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) < ⊤) :
    (P : Measure SmoothNlsPath) (borelPathClass p a b) = 1 := by
  let H : ℝ × SmoothNlsPath → ℝ≥0∞ := fun z =>
    ∫⁻ x in Set.Icc (0 : ℝ) 1, PositiveEnergy.energy p a b (evaluate z.1 z.2) x
  have hH : Measurable H := by
    have hm : Measurable (fun z : (ℝ × SmoothNlsPath) × ℝ =>
        pathDensityHat p a b (z.1.2, (z.1.1, z.2))) :=
      (measurable_pathDensityHat p a b).comp
        ((measurable_snd.comp measurable_fst).prodMk
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hm.lintegral_prod_right'
  have hlocal (m : ℕ) (_ : 1 ≤ m) :
      (∫⁻ z in Set.Icc (-(m : ℝ)) (m : ℝ) ×ˢ (Set.univ : Set SmoothNlsPath),
        H z ∂volume.prod (P : Measure SmoothNlsPath)) < ⊤ := by
    rw [← Measure.restrict_prod_eq_prod_univ,
      lintegral_prod_symm H hH.aemeasurable]
    exact hcell _ _ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  obtain ⟨g, _, hgpos, _, _, hcommon⟩ :=
    Probability.exists_product_condExp_time_density
      (MeasurableSpace.invariants (pathShift 0 1 0)) (P : Measure SmoothNlsPath)
      (MeasurableSpace.invariants_le _) H hH hlocal
  have hrat : ∀ᵐ u ∂(P : Measure SmoothNlsPath), ∀ τ₀ τ₁ : ℚ, τ₀ ≤ τ₁ →
      ∀ hu : LocalEnergyIntegrable
        (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2),
      Tendsto (fun N => (averagedEnergyMeasure p a b ⟨u, hu⟩ N).1.real
        (Set.Icc (τ₀ : ℝ) τ₁)) atTop
        (𝓝 ((P : Measure SmoothNlsPath)[
          (fun v => (cellTimeEnergy p a b τ₀ τ₁ v).toReal) |
            MeasurableSpace.invariants (pathShift 0 1 0)] u)) := by
    apply ae_all_iff.mpr
    intro τ₀
    apply ae_all_iff.mpr
    intro τ₁
    by_cases ht : τ₀ ≤ τ₁
    · exact (ae_averagedEnergyMeasure_Icc_tendsto p a b τ₀ τ₁
        (P : Measure SmoothNlsPath) hshift (hcell _ _ (by exact_mod_cast ht))).mono
        (fun _ hu _ => hu)
    · exact ae_of_all _ (fun _ ht' => (ht ht').elim)
  have hclass : ∀ᵐ u ∂(P : Measure SmoothNlsPath), u ∈ borelPathClass p a b := by
    filter_upwards [hsolution,
      ae_localEnergyIntegrable_of_stationary_energy_moment p a b
        (P : Measure SmoothNlsPath) hshift hcell, hcommon, hrat]
      with u hsol hu hgu hru
    change LocalEnergyIntegrable
      (fun z : ℝ × ℝ => PositiveEnergy.energy p a b (evaluate z.1 u) z.2) at hu
    let μ : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (g (t, u)))
    let : IsFiniteMeasureOnCompacts μ :=
      isFiniteMeasureOnCompacts_withDensity_of_integer_windows _
        (fun t => hgpos (t, u)) hgu.1
    have hμac : μ ≪ volume := withDensity_absolutelyContinuous _ _
    let ν : ℕ → Measure ℝ := fun N => (averagedEnergyMeasure p a b ⟨u, hu⟩ N).1
    let (N : ℕ) : IsFiniteMeasureOnCompacts (ν N) :=
      averagedEnergyMeasure_isFiniteMeasureOnCompacts p a b ⟨u, hu⟩ N
    let (N : ℕ) : NullSingletonClass (ν N) :=
      ⟨fun t => averagedEnergyMeasure_absolutelyContinuous p a b ⟨u, hu⟩ N
        (measure_singleton t)⟩
    have hμrat (τ₀ τ₁ : ℚ) :
        μ.real (Set.Icc (τ₀ : ℝ) τ₁) = ∫ t in Set.Icc (τ₀ : ℝ) τ₁, g (t, u) := by
      obtain ⟨m, hm⟩ := exists_nat_ge (max |(τ₀ : ℝ)| |(τ₁ : ℝ)|)
      have hsub : Set.Icc (τ₀ : ℝ) (τ₁ : ℝ) ⊆ Set.Icc (-(m : ℝ)) m := by
        intro t ht
        have h₀ := (le_max_left |(τ₀ : ℝ)| |(τ₁ : ℝ)|).trans hm
        have h₁ := (le_max_right |(τ₀ : ℝ)| |(τ₁ : ℝ)|).trans hm
        exact ⟨(abs_le.mp h₀).1.trans ht.1, ht.2.trans (abs_le.mp h₁).2⟩
      have hi := (hgu.1 m).mono_set hsub
      rw [Measure.real, withDensity_apply _ measurableSet_Icc]
      exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun t => hgpos (t, u))) hi.1).symm
    refine ⟨hsol, hu, ⟨μ, inferInstance⟩, hμac, fun φ => ?_⟩
    apply tendsto_testIntegral_of_rational_Icc ν μ ?_ φ
    intro τ₀ τ₁ ht
    rw [hμrat, hgu.2 τ₀ τ₁ ht]
    exact hru τ₀ τ₁ ht hu
  exact (mem_ae_iff_prob_eq_one
    (measurableSet_canonicalPathClass_and_shift_invariant p a b hp hb ha hap).1).mp hclass

end NlsGge.InfiniteVolume.Nls
