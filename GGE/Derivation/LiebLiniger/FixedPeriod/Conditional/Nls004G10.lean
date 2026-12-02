import LiebLiniger.FixedPeriod.Conditional.Nls004G08Dstar
import LiebLiniger.FixedPeriod.Conditional.Nls004G09
import LiebLiniger.FixedPeriod.Conditional.Nls004R2Shell

/-!
# NLS-004 G10: uniform geometric relative partition bound (support only)

For fixed positive scale and coefficient bounds, the constant precedes both the
bounded base sequence and the Fourier cutoff. The partition is the literal
`relativeZ = rawZ / freeZ` from G26. The proof follows the source shell argument:
reserve G07 energy, use G08 on each H¹ ball, G09 on large shells, and R2 for
summability. Finite initial shells use nonnegative reserved energy. No lower
bound on the relative partition is assumed.

Proof pattern: `NlsGge/Hierarchy/UniformPartitionBound38.lean` at the assigned
base; geometric coefficients are never treated as bounded coefficients.
G08 Core/Energy/Final/Dstar are byte-identical copies of commit
51e7d5724d4a6b780f25916d7a439a9d75c46017, pending independent review.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Pilot NlsGge.Schur NlsGge.Measure
open NlsGge.HierarchyRiccati.Core MeasureTheory Filter
open scoped ENNReal Topology

/-- The reduced literal geometric energy is the reserved-coefficient series. -/
theorem geomEnergy_dstar_eq (b lo up : ℝ) (d : BoundedCoefficients lo up)
    (N : ℕ) (z : FourierPlane N) :
    geomEnergy b (dstar b d) N z = E_Vstar b lo up d N z := by
  unfold geomEnergy geomEnergyTerm E_Vstar alpha
  exact tsum_congr fun j => by ring

/-- The reduced weight is exactly `V - eta * B`, with its full series. -/
theorem V_dstar_eq_sub (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (r : ℝ) :
    V b (dstar b d) r = V b d.val r - eta b lo up * reservedB b d r := by
  let ds : BoundedCoefficients (3 * lo / 4) up :=
    ⟨dstar b d, by positivity, by linarith, dstar_bounds d hb⟩
  have hterm : ∀ j : ℕ, alpha b (dstar b d) j * r ^ (2 * j) =
      alpha b d.val j * r ^ (2 * j) -
        eta b lo up * (alpha b d.val (j + 1) * r ^ (2 * j)) := by
    intro j
    have h := energy_split_termwise hb hlo hlu d (fun j => r ^ (2 * j)) j
    calc
      alpha b (dstar b d) j * r ^ (2 * j) =
          dstar b d j * b ^ (2 * j) * r ^ (2 * j) / (j.factorial : ℝ) ^ 4 := by
            unfold alpha
            ring
      _ = _ := eq_sub_of_add_eq h
  rw [show V b (dstar b d) r = V b ds.val r from rfl,
    V_eq_tsum_alpha ds, V_eq_tsum_alpha d]
  simp_rw [show ds.val = dstar b d from rfl, hterm]
  rw [(alpha_summable' d b r).tsum_sub ((alphaShift_summable d hb r).mul_left _),
    tsum_mul_left]
  rfl

/-- The free normalizer ratio is bounded uniformly before choosing `d` and `N`. -/
theorem freeZ_dstar_le_uniform (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo)
    (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      freeZ b (dstar b d) N ≤ C * freeZ b d.val N := by
  obtain ⟨C, hC, hprod⟩ := product_bound_uniform b lo up hb hlo hlu
  refine ⟨C, hC, fun d N => ?_⟩
  have hrate : ∀ n : ℤ, rate b (dstar b d) n =
      rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)) :=
    fun n => V_dstar_eq_sub b lo up hb hlo hlu d _
  have hid : freeZ b (dstar b d) N =
      (∏ n ∈ modes N, rate b d.val n /
        (rate b d.val n - eta b lo up * reservedB b d (2 * Real.pi * (n : ℝ)))) *
          freeZ b d.val N := by
    rw [freeZ_eq_modes, freeZ_eq_modes, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro n hn
    rw [← hrate n]
    have ha : rate b d.val n ≠ 0 := (V_pos lo up b hlo hlu d _).ne'
    exact (div_mul_div_cancel₀' ha _ _).symm
  rw [hid]
  exact mul_le_mul_of_nonneg_right (hprod d N) (freeZ_pos b lo up hlo hlu d N).le

private def shellLevel (c R0 : ℝ) (k : ℕ) : ℝ :=
  if R0 ≤ (k : ℝ) then c * Real.exp (c * (k : ℝ) ^ (1 / 4 : ℝ)) else 0

private theorem shell_summable (C eta c R0 : ℝ)
    (hC : 0 < C) (heta : 0 < eta) (hc : 0 < c) :
    Summable (fun k : ℕ => Real.exp (C * ((k : ℝ) + 2) ^ 9 - eta * shellLevel c R0 k)) := by
  have heq : (fun k : ℕ => Real.exp (C * ((k : ℝ) + 2) ^ 9 - eta * shellLevel c R0 k))
      =ᶠ[atTop] (fun k : ℕ => Real.exp (C * ((k : ℝ) + 2) ^ 9 -
        eta * c * Real.exp (c * (k : ℝ) ^ (1 / 4 : ℝ)))) := by
    filter_upwards [(tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R0))] with k hk
    simp only [shellLevel, hk, ite_true, mul_assoc]
  exact (summable_congr_atTop heq).mpr (r2_shell_summable C eta c hC heta hc)

private theorem shell_lintegral_bound (b lo up : ℝ) (hb : 0 < b)
    (hlo : 0 < lo) (hlu : lo ≤ up) (c : BoundedCoefficients lo up) (N : ℕ)
    (P : ℝ≥0∞) (Cs' g' R₀' : ℝ)
    (hschur : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ z in {z | planeH1Norm38 N z < R},
          ENNReal.ofReal (Real.exp (-geomEnergy b (dstar b c) N z)) ∂planeVolume N ≤
        P * ENNReal.ofReal (Real.exp (Cs' * (1 + R) ^ 9)))
    (hcoer : ∀ (z : FourierPlane N) (R : ℝ), R₀' ≤ R → R ≤ planeH1Norm38 N z →
      g' * Real.exp (g' * R ^ (1 / 4 : ℝ)) ≤ E_B b c.val N z) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N ≤
      P * ∑' k : ℕ, ENNReal.ofReal (Real.exp (Cs' * ((k : ℝ) + 2) ^ 9 -
        eta b lo up * shellLevel g' R₀' k)) := by
  have hmeas : Continuous (planeH1Norm38 N) := (planeH1Embedding38 N).continuous.norm
  have hcover : (Set.univ : Set (FourierPlane N)) ⊆
      ⋃ k : ℕ, {z | (k : ℝ) ≤ planeH1Norm38 N z ∧ planeH1Norm38 N z < (k : ℝ) + 1} := by
    intro z _
    have h0 : 0 ≤ planeH1Norm38 N z := norm_nonneg _
    refine Set.mem_iUnion.mpr ⟨⌊planeH1Norm38 N z⌋₊, Nat.floor_le h0, Nat.lt_floor_add_one _⟩
  have hε := eta_pos b hb hlo (lt_of_lt_of_le hlo hlu)
  let cs : BoundedCoefficients (3 * lo / 4) up :=
    ⟨dstar b c, by positivity, by linarith, dstar_bounds c hb⟩
  calc ∫⁻ z, ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N
      = ∫⁻ z in Set.univ, ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ z in ⋃ k : ℕ, {z | (k : ℝ) ≤ planeH1Norm38 N z ∧ planeH1Norm38 N z < (k : ℝ) + 1},
          ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N :=
        lintegral_mono_set hcover
    _ ≤ ∑' k : ℕ, ∫⁻ z in {z | (k : ℝ) ≤ planeH1Norm38 N z ∧ planeH1Norm38 N z < (k : ℝ) + 1},
          ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N :=
        lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, P * ENNReal.ofReal (Real.exp (Cs' * ((k : ℝ) + 2) ^ 9 -
          eta b lo up * shellLevel g' R₀' k)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        set Sk : Set (FourierPlane N) :=
          {z | (k : ℝ) ≤ planeH1Norm38 N z ∧ planeH1Norm38 N z < (k : ℝ) + 1} with hSk
        have hSkm : MeasurableSet Sk :=
          (measurableSet_le measurable_const hmeas.measurable).inter
            (measurableSet_lt hmeas.measurable measurable_const)
        have hEm : Measurable fun z => ENNReal.ofReal
            (Real.exp (-geomEnergy b (dstar b c) N z)) :=
          (Real.continuous_exp.comp
            (continuous_geomEnergy (3 * lo / 4) up b hb (by positivity) (by linarith) cs N).neg).measurable.ennreal_ofReal
        have hlev : ∀ z ∈ Sk, shellLevel g' R₀' k ≤ E_B b c.val N z := by
          intro z hz
          unfold shellLevel
          split_ifs with h
          · exact hcoer z k h hz.1
          · exact (nonneg_of_mul_nonneg_right (eta_E_B_bounds lo up b hb hlo hlu c N z).1 hε)
        calc ∫⁻ z in Sk, ENNReal.ofReal (Real.exp (-geomEnergy b c.val N z)) ∂planeVolume N
            ≤ ∫⁻ z in Sk, ENNReal.ofReal (Real.exp (-(eta b lo up * shellLevel g' R₀' k))) *
                ENNReal.ofReal (Real.exp (-geomEnergy b (dstar b c) N z))
                ∂planeVolume N := by
              refine setLIntegral_mono' hSkm fun z hz => ?_
              rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              apply ENNReal.ofReal_le_ofReal
              apply Real.exp_le_exp.mpr
              have hsplit := energy_split lo up b hb hlo hlu c N z
              rw [← geomEnergy_dstar_eq] at hsplit
              have := mul_le_mul_of_nonneg_left (hlev z hz) hε.le
              linarith
          _ = ENNReal.ofReal (Real.exp (-(eta b lo up * shellLevel g' R₀' k))) *
                ∫⁻ z in Sk, ENNReal.ofReal (Real.exp (-geomEnergy b (dstar b c) N z))
                  ∂planeVolume N := lintegral_const_mul _ hEm
          _ ≤ ENNReal.ofReal (Real.exp (-(eta b lo up * shellLevel g' R₀' k))) *
                ∫⁻ z in {z | planeH1Norm38 N z < (k : ℝ) + 1},
                  ENNReal.ofReal (Real.exp (-geomEnergy b (dstar b c) N z))
                    ∂planeVolume N := by
              gcongr
              exact fun z hz => hz.2
          _ ≤ ENNReal.ofReal (Real.exp (-(eta b lo up * shellLevel g' R₀' k))) *
                (P * ENNReal.ofReal (Real.exp (Cs' * (1 + ((k : ℝ) + 1)) ^ 9))) := by
              gcongr
              exact hschur _ (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
          _ = P * ENNReal.ofReal (Real.exp (Cs' * ((k : ℝ) + 2) ^ 9 -
                eta b lo up * shellLevel g' R₀' k)) := by
              rw [mul_left_comm, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
              congr 3
              ring
    _ = P * ∑' k : ℕ, ENNReal.ofReal (Real.exp (Cs' * ((k : ℝ) + 2) ^ 9 -
          eta b lo up * shellLevel g' R₀' k)) := by
        rw [ENNReal.tsum_mul_left]


/-- G10: the original raw/free relative partition is uniformly bounded for
all bounded base sequences and all Fourier cutoffs, including zero. -/
theorem geom_G10 (b lo up : ℝ) (hb : 0 < b) (hlo : 0 < lo) (hlu : lo ≤ up) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : BoundedCoefficients lo up) (N : ℕ),
      relativeZ b d.val N ≤ C := by
  obtain ⟨Cs, hCs, hball⟩ := geom_G08_dstar b lo up hb hlo hlu
  obtain ⟨g, R0, hg, hR0, hcoer⟩ := reservedEnergy_coercive_geom b lo up hb hlo hlu
  obtain ⟨Cp, hCp, hfree⟩ := freeZ_dstar_le_uniform b lo up hb hlo hlu
  have heta := eta_pos b hb hlo (lt_of_lt_of_le hlo hlu)
  have hsum := shell_summable Cs (eta b lo up) g R0 hCs heta hg
  let S : ℝ := ∑' k : ℕ, Real.exp (Cs * ((k : ℝ) + 2) ^ 9 -
    eta b lo up * shellLevel g R0 k)
  have hS0 : 0 ≤ S := tsum_nonneg fun k => (Real.exp_pos _).le
  refine ⟨Cp * S + 1, by positivity, fun d N => ?_⟩
  let ds : BoundedCoefficients (3 * lo / 4) up :=
    ⟨dstar b d, by positivity, by linarith, dstar_bounds d hb⟩
  have hD := freeZ_pos b lo up hlo hlu d N
  have hDs : 0 < freeZ b (dstar b d) N :=
    freeZ_pos b (3 * lo / 4) up (by positivity) (by linarith) ds N
  have hI := integrable_exp_neg_geomEnergy lo up b hb hlo hlu d N
  have hIs := integrable_exp_neg_geomEnergy (3 * lo / 4) up b hb (by positivity)
    (by linarith) ds N
  have hschur : ∀ R : ℝ, 1 ≤ R →
      ∫⁻ z in {z | planeH1Norm38 N z < R},
        ENNReal.ofReal (Real.exp (-geomEnergy b (dstar b d) N z)) ∂planeVolume N ≤
      ENNReal.ofReal (freeZ b (dstar b d) N) * ENNReal.ofReal (Real.exp (Cs * (1 + R) ^ 9)) := by
    intro R hR
    rw [← ofReal_integral_eq_lintegral_ofReal hIs.integrableOn
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul hDs.le]
    apply ENNReal.ofReal_le_ofReal
    exact (div_le_iff₀ hDs).mp (hball d R hR N) |>.trans_eq (mul_comm _ _)
  have hcoer' : ∀ (z : FourierPlane N) (R : ℝ), R0 ≤ R → R ≤ planeH1Norm38 N z →
      g * Real.exp (g * R ^ (1 / 4 : ℝ)) ≤ E_B b d.val N z := by
    intro z R h0 hR
    refine le_trans ?_ (hcoer d N z (h0.trans hR))
    apply mul_le_mul_of_nonneg_left _ hg.le
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hR0.le.trans h0) hR (by norm_num)) hg.le
  have hdom := shell_lintegral_bound b lo up hb hlo hlu d N
    (ENNReal.ofReal (freeZ b (dstar b d) N)) Cs g R0 hschur hcoer'
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => (Real.exp_pos _).le) hsum,
    ← ENNReal.ofReal_mul hDs.le,
    ← ofReal_integral_eq_lintegral_ofReal hI
      (Filter.Eventually.of_forall fun z => (Real.exp_pos _).le)] at hdom
  have hdom' : rawZ b d.val N ≤ freeZ b (dstar b d) N * S :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hDs.le hS0)).mp hdom
  have hbound : rawZ b d.val N ≤ Cp * S * freeZ b d.val N := by
    calc rawZ b d.val N ≤ freeZ b (dstar b d) N * S := hdom'
      _ ≤ (Cp * freeZ b d.val N) * S := mul_le_mul_of_nonneg_right (hfree d N) hS0
      _ = _ := by ring
  unfold relativeZ
  rw [div_le_iff₀ hD]
  linarith only [hbound, hD]

end LiebLiniger.FixedPeriod.Conditional.Nls004
end
