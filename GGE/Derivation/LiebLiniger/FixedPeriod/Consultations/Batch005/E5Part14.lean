/-
Batch005 E5 (completeness) statement skeleton, Part 14 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-345, 0013-346, 0013-347, 0013-348.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P14_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part12
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part13
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Helpers

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-345
-- NEW (names proposed)
noncomputable def LLFPB4_B5_averagedCircle {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (t : ℝ) (k : Fin N → ℝ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
    LLFPB4_circleChi L t (fun a => (k a : ℂ))

noncomputable def LLFPB4_B5_continuationVec {N : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (m : Fin N → ℤ) (hm : Monotone m) (t : ℝ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  if ht : 0 < t then
    LLFPB4_betheVec L t
      (fun a => (LLFPB4_B5_modeRoots L
        (Fact.out : 0 < L) m hm t a : ℂ))
  else LLFPB4_B5_freeUnitVec L m

-- NEW (names proposed)
theorem LLFPB4_B5_continuationVec_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ)
    (hm : Monotone m) :
    LLFPB4_B5_continuationVec L m hm 0 =
      LLFPB4_B5_freeUnitVec L m := by
  simp [LLFPB4_B5_continuationVec]

-- AUX-BEGIN LLFPB5_aux_E5P14_sqrtVolume_over_freeCircle_norm
theorem LLFPB5_aux_E5P14_sqrtVolume_over_freeCircle_norm {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    Real.sqrt (L ^ N) / ‖LLFPB4_B5_freeCircle L m‖ =
      Real.sqrt ((N.factorial : ℝ) /
        (LLFPB4_B5_modeMultiplicityFactor m : ℝ)) := by
  have hL : 0 < L := Fact.out
  have hR : 0 < L ^ N := pow_pos hL N
  have hDnat : 0 < LLFPB4_B5_modeMultiplicityFactor m := by
    unfold LLFPB4_B5_modeMultiplicityFactor
    apply Finset.prod_pos
    intro v hv
    exact Nat.factorial_pos _
  have hD : 0 < (LLFPB4_B5_modeMultiplicityFactor m : ℝ) := by
    exact_mod_cast hDnat
  have hF : 0 < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  let q : ℝ := Real.sqrt (L ^ N) / ‖LLFPB4_B5_freeCircle L m‖
  let r : ℝ := Real.sqrt ((N.factorial : ℝ) /
    (LLFPB4_B5_modeMultiplicityFactor m : ℝ))
  have hq : 0 ≤ q := by
    dsimp [q]
    exact div_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hr : 0 ≤ r := by
    dsimp [r]
    exact Real.sqrt_nonneg _
  have hq_sq : q ^ 2 =
      (N.factorial : ℝ) / (LLFPB4_B5_modeMultiplicityFactor m : ℝ) := by
    dsimp [q]
    calc
      (Real.sqrt (L ^ N) / ‖LLFPB4_B5_freeCircle L m‖) ^ 2 =
          (L ^ N) / ‖LLFPB4_B5_freeCircle L m‖ ^ 2 := by
            rw [div_pow, Real.sq_sqrt (le_of_lt hR)]
      _ = (L ^ N) /
          (L ^ N * (LLFPB4_B5_modeMultiplicityFactor m : ℝ) /
            (N.factorial : ℝ)) := by
            rw [LLFPB4_B5_freeCircle_norm_sq]
      _ = (N.factorial : ℝ) /
          (LLFPB4_B5_modeMultiplicityFactor m : ℝ) := by
            field_simp [ne_of_gt hR, ne_of_gt hD, ne_of_gt hF]
  have hr_sq : r ^ 2 =
      (N.factorial : ℝ) / (LLFPB4_B5_modeMultiplicityFactor m : ℝ) := by
    dsimp [r]
    exact Real.sq_sqrt (div_nonneg hF.le hD.le)
  have hmul : (q - r) * (q + r) = 0 := by
    nlinarith [hq_sq, hr_sq]
  have hqr : q = r := by
    rcases mul_eq_zero.mp hmul with hdiff | hsum
    · linarith
    · have hq0 : q = 0 := by linarith [hq, hr, hsum]
      have hr0 : r = 0 := by linarith [hq, hr, hsum]
      linarith
  simpa [q, r] using hqr
-- AUX-END

theorem LLFPB4_B5_normalized_repeated_mode_bound {N : ℕ}
    (hN : 2 ≤ N) (L : ℝ) [Fact (0 < L)]
    (m : Fin N → ℤ) (hm : Monotone m)
    (t : ℝ) (ht : 0 < t)
    (hsmall : LLFPB4_B5_gapConstant L N * Real.sqrt t ≤ 1) :
    ‖LLFPB4_B5_continuationVec L m hm t -
      LLFPB4_B5_freeUnitVec L m‖ ≤
      2 * Real.sqrt
        ((N.factorial : ℝ) / (LLFPB4_B5_modeMultiplicityFactor m : ℝ)) *
          LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
  have hL : 0 < L := Fact.out
  let k := LLFPB4_B5_modeRoots L hL m hm t
  have hk : StrictMono k :=
    (LLFPB4_B5_modeRoots_spec L hL m hm t ht).1
  have hV : 0 < LLFPB4_B5_realVandermonde k :=
    LLFPB4_B5_realVandermonde_pos k hk
  have hF : 0 < (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hc : 0 < (N.factorial : ℝ) * LLFPB4_B5_realVandermonde k :=
    mul_pos hF hV
  let avg := LLFPB4_B5_averagedCircle L t k
  have hfreeRep :
      ((circleIntervalSymmetricSectorEquiv L N
          (LLFPB4_B5_freeCircle L m) :
          SymmetricSector (transferIntervalMeasure L) N) :
            ProductL2 (transferIntervalMeasure L) (Fin N))
        =ᵐ[transferCoordinateMeasure L N] LLFPB4_B5_freeWave L m := by
    exact (physicalTransferWavefunction_ae L N
      (LLFPB4_B5_freeCircle L m)).symm.trans
        (LLFPB4_B5_freeCircle_representative L m)
  have hcube : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) →
      ‖LLFPB4_B5_averagedWave t k x -
        LLFPB4_B5_freeWave L m x‖ ≤
        LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
    intro x hx
    rw [LLFPB5_aux_E5H_freeWave_eq_averagedWave_zero L m x]
    exact LLFPB4_B5_averaged_wave_uniform_bound hN L hL m hm t ht hsmall x hx
  have hdiff : ‖avg - LLFPB4_B5_freeCircle L m‖ ≤
      Real.sqrt (L ^ N) *
        (LLFPB4_B5_waveBoundConstant L N * Real.sqrt t) := by
    simpa [avg, LLFPB4_B5_averagedCircle] using
      (LLFPB5_aux_E5H_averagedCircle_sub_norm_le L t k hk
        (LLFPB4_B5_freeCircle L m) (LLFPB4_B5_freeWave L m)
        (LLFPB4_B5_waveBoundConstant L N * Real.sqrt t) hfreeRep hcube)
  have hPN : LLFPB4_B5_positiveNormalize avg =
      LLFPB4_betheVec L t (fun a => (k a : ℂ)) := by
    change LLFPB4_B5_positiveNormalize
        ((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
          LLFPB4_circleChi L t (fun a => (k a : ℂ))) = _
    have hcast :
        (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ =
          ((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ)⁻¹ : ℝ) : ℂ) := by
      simp
    rw [hcast]
    rw [LLFPB4_B5_positiveNormalize_pos_smul _ (inv_pos.mpr hc)]
    rfl
  have hbetheNorm :
      ‖LLFPB4_betheVec L t (fun a => (k a : ℂ))‖ = 1 :=
    LLFPB4_betheVec_norm L t ht k hk.injective
  have havg : avg ≠ 0 := by
    intro havg0
    have hz : (0 : SymmetricSector (volume : Measure (AddCircle L)) N) =
        LLFPB4_betheVec L t (fun a => (k a : ℂ)) := by
      calc
        0 = LLFPB4_B5_positiveNormalize avg := by
          simp [havg0, LLFPB4_B5_positiveNormalize]
        _ = LLFPB4_betheVec L t (fun a => (k a : ℂ)) := hPN
    have hzero : ‖LLFPB4_betheVec L t (fun a => (k a : ℂ))‖ = 0 := by
      rw [← hz, norm_zero]
    rw [hzero] at hbetheNorm
    norm_num at hbetheNorm
  have hfree : LLFPB4_B5_freeCircle L m ≠ 0 :=
    LLFPB4_B5_freeCircle_ne_zero L m
  have hstable :
      ‖LLFPB4_betheVec L t (fun a => (k a : ℂ)) -
          LLFPB4_B5_freeUnitVec L m‖ ≤
        2 * ‖avg - LLFPB4_B5_freeCircle L m‖ /
          ‖LLFPB4_B5_freeCircle L m‖ := by
    have h := LLFPB4_B5_positiveNormalize_difference avg
      (LLFPB4_B5_freeCircle L m) havg hfree
    rw [hPN] at h
    simpa [LLFPB4_B5_freeUnitVec, LLFPB4_B5_positiveNormalize] using h
  have hdiff' : ‖avg - LLFPB4_B5_freeCircle L m‖ ≤
      Real.sqrt (L ^ N) * LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
    calc
      ‖avg - LLFPB4_B5_freeCircle L m‖ ≤
          Real.sqrt (L ^ N) *
            (LLFPB4_B5_waveBoundConstant L N * Real.sqrt t) := hdiff
      _ = Real.sqrt (L ^ N) * LLFPB4_B5_waveBoundConstant L N *
          Real.sqrt t := by ring
  have hnum : 2 * ‖avg - LLFPB4_B5_freeCircle L m‖ ≤
      2 * (Real.sqrt (L ^ N) * LLFPB4_B5_waveBoundConstant L N *
        Real.sqrt t) :=
    mul_le_mul_of_nonneg_left hdiff' (by norm_num)
  have hfreeNorm : 0 < ‖LLFPB4_B5_freeCircle L m‖ :=
    norm_pos_iff.mpr hfree
  have hratio := LLFPB5_aux_E5P14_sqrtVolume_over_freeCircle_norm L m
  rw [LLFPB4_B5_continuationVec, dite_eq_left ht]
  calc
    ‖LLFPB4_betheVec L t (fun a => (k a : ℂ)) -
        LLFPB4_B5_freeUnitVec L m‖ ≤
        2 * ‖avg - LLFPB4_B5_freeCircle L m‖ /
          ‖LLFPB4_B5_freeCircle L m‖ := hstable
    _ ≤ 2 * (Real.sqrt (L ^ N) * LLFPB4_B5_waveBoundConstant L N *
          Real.sqrt t) / ‖LLFPB4_B5_freeCircle L m‖ :=
      div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ = 2 * Real.sqrt ((N.factorial : ℝ) /
          (LLFPB4_B5_modeMultiplicityFactor m : ℝ)) *
          LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
      calc
        2 * (Real.sqrt (L ^ N) * LLFPB4_B5_waveBoundConstant L N *
            Real.sqrt t) / ‖LLFPB4_B5_freeCircle L m‖ =
            2 * (Real.sqrt (L ^ N) / ‖LLFPB4_B5_freeCircle L m‖) *
              LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
                field_simp [ne_of_gt hfreeNorm]
        _ = 2 * Real.sqrt ((N.factorial : ℝ) /
              (LLFPB4_B5_modeMultiplicityFactor m : ℝ)) *
              LLFPB4_B5_waveBoundConstant L N * Real.sqrt t := by
                rw [hratio]

-- AUX-BEGIN LLFPB5_aux_E5P14_chamberWave_continuousOn
theorem LLFPB5_aux_E5P14_chamberWave_continuousOn {N : ℕ} (U : Set ℝ)
    (k : ℝ → Fin N → ℝ) (hk : ContinuousOn k U)
    (hinj : ∀ t ∈ U, Function.Injective (k t)) :
    ContinuousOn
      (fun p : ℝ × (Fin N → ℝ) => LLFPB4_B5_averagedChamberWave p.1 (k p.1) p.2)
      (U ×ˢ (Set.univ : Set (Fin N → ℝ))) := by
  unfold LLFPB4_B5_averagedChamberWave
  have hkp : ∀ i, ContinuousOn (fun p : ℝ × (Fin N → ℝ) => k p.1 i)
      (U ×ˢ (Set.univ : Set (Fin N → ℝ))) := fun i =>
    ((continuous_apply i).comp_continuousOn hk).comp continuous_fst.continuousOn
      (fun p hp => hp.1)
  have hkc : ∀ i, ContinuousOn (fun p : ℝ × (Fin N → ℝ) => ((k p.1 i : ℝ) : ℂ))
      (U ×ˢ (Set.univ : Set (Fin N → ℝ))) := fun i =>
    Complex.continuous_ofReal.comp_continuousOn (hkp i)
  refine continuousOn_const.mul ?_
  refine continuousOn_finsetSum _ (fun σ _ => ?_)
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_finsetProd _ (fun a _ => continuousOn_finsetProd _ (fun b hb => ?_))
    refine continuousOn_const.sub (ContinuousOn.div ?_ ((hkc (σ b)).sub (hkc (σ a))) ?_)
    · exact continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn continuous_fst.continuousOn)
    · intro p hp
      have hab : b ≠ a := (Finset.mem_filter.1 hb).2.ne'
      have hne : k p.1 (σ b) ≠ k p.1 (σ a) := fun h => hab (σ.injective (hinj p.1 hp.1 h))
      intro h
      exact hne (by exact_mod_cast sub_eq_zero.1 h)
  · refine Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul ?_)
    refine continuousOn_finsetSum _ (fun a _ => (hkc (σ a)).mul ?_)
    exact (Complex.continuous_ofReal.comp ((continuous_apply a).comp continuous_snd)).continuousOn
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P14_chamberWave_uniform_cube
theorem LLFPB5_aux_E5P14_chamberWave_uniform_cube {N : ℕ} (L : ℝ) (U : Set ℝ)
    (k : ℝ → Fin N → ℝ) (hk : ContinuousOn k U)
    (hinj : ∀ t ∈ U, Function.Injective (k t)) (t0 : ℝ) (hU : U ∈ 𝓝 t0)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in 𝓝 t0, ∀ y : Fin N → ℝ, (∀ a, |y a| ≤ L / 2) →
      ‖LLFPB4_B5_averagedChamberWave t (k t) y -
        LLFPB4_B5_averagedChamberWave t0 (k t0) y‖ ≤ η := by
  let K : Set (Fin N → ℝ) := Set.pi Set.univ (fun _ : Fin N => Set.Icc (-(L / 2)) (L / 2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hG := LLFPB5_aux_E5P14_chamberWave_continuousOn U k hk hinj
  have hmap : Continuous (fun q : ℝ × K => (q.1, q.2.1)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  have hmaps : Set.MapsTo (fun q : ℝ × K => (q.1, q.2.1)) (U ×ˢ (Set.univ : Set K))
      (U ×ˢ (Set.univ : Set (Fin N → ℝ))) :=
    fun q hq => ⟨hq.1, Set.mem_univ _⟩
  have hF : ContinuousOn (fun q : ℝ × K =>
      LLFPB4_B5_averagedChamberWave q.1 (k q.1) q.2.1) (U ×ˢ (Set.univ : Set K)) :=
    ContinuousOn.comp (g := fun p : ℝ × (Fin N → ℝ) =>
      LLFPB4_B5_averagedChamberWave p.1 (k p.1) p.2) (f := fun q : ℝ × K => (q.1, q.2.1))
      hG hmap.continuousOn hmaps
  have htu := ContinuousOn.tendstoUniformly
    (f := fun (t : ℝ) (y : K) => LLFPB4_B5_averagedChamberWave t (k t) y.1) hU hF
  filter_upwards [Metric.tendstoUniformly_iff.1 htu η hη] with t ht y hy
  have hyK : y ∈ K := fun a _ => abs_le.1 (hy a)
  have := ht ⟨y, hyK⟩
  rw [dist_eq_norm, norm_sub_rev] at this
  exact this.le
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P14_averagedCircle_roots_tendsto
theorem LLFPB5_aux_E5P14_averagedCircle_roots_tendsto {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) (hm : Monotone m) (t0 : ℝ) (ht0 : 0 < t0) :
    Tendsto (fun t => LLFPB4_B5_averagedCircle L t
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t))
      (𝓝 t0) (𝓝 (LLFPB4_B5_averagedCircle L t0
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0))) := by
  have hL : 0 < L := Fact.out
  have hUpos : ∀ t ∈ Set.Ioi (t0 / 2), 0 < t := fun t ht => lt_trans (by linarith) ht
  have hkmono : ∀ t, 0 < t → StrictMono (LLFPB4_B5_modeRoots L hL m hm t) := fun t ht =>
    (LLFPB4_B5_modeRoots_spec L hL m hm t ht).1
  have hkc : ContinuousOn (LLFPB4_B5_modeRoots L hL m hm) (Set.Ioi (t0 / 2)) :=
    (LLFPB4_B5_modeRoots_continuousOn_pos L hL m hm).mono (fun t ht => hUpos t ht)
  have hUn : Set.Ioi (t0 / 2) ∈ 𝓝 t0 := Ioi_mem_nhds (by linarith)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  have hs0 : 0 ≤ Real.sqrt (L ^ N) := Real.sqrt_nonneg _
  have hη0 : 0 < ε / (Real.sqrt (L ^ N) + 1) := div_pos hε (by linarith)
  have hsη : Real.sqrt (L ^ N) * (ε / (Real.sqrt (L ^ N) + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  filter_upwards [LLFPB5_aux_E5P14_chamberWave_uniform_cube L _ _ hkc
      (fun t ht => (hkmono t (hUpos t ht)).injective) t0 hUn _ hη0, hUn] with t hu htU
  have htpos : 0 < t := hUpos t htU
  have hbd : ‖LLFPB4_B5_averagedCircle L t (LLFPB4_B5_modeRoots L hL m hm t) -
      LLFPB4_B5_averagedCircle L t0 (LLFPB4_B5_modeRoots L hL m hm t0)‖ ≤
        Real.sqrt (L ^ N) * (ε / (Real.sqrt (L ^ N) + 1)) := by
    refine LLFPB5_aux_E5H_averagedCircle_sub_norm_le L t _ (hkmono t htpos)
      (LLFPB4_B5_averagedCircle L t0 (LLFPB4_B5_modeRoots L hL m hm t0))
      (LLFPB4_B5_averagedWave t0 (LLFPB4_B5_modeRoots L hL m hm t0)) _
      (LLFPB5_aux_E5H_averagedCircle_rep L t0 _ (hkmono t0 ht0)) ?_
    intro x hx
    exact hu (LLFPB4_sort x) (fun a => hx _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  exact lt_of_le_of_lt hbd hsη
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P14_continuationVec_eq_normalize
theorem LLFPB5_aux_E5P14_continuationVec_eq_normalize {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    LLFPB4_B5_continuationVec L m hm t =
      LLFPB4_B5_positiveNormalize (LLFPB4_B5_averagedCircle L t
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t)) := by
  have hk := (LLFPB4_B5_modeRoots_spec L (Fact.out : 0 < L) m hm t ht).1
  have hV := LLFPB4_B5_realVandermonde_pos _ hk
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hc : 0 < ((N.factorial : ℝ) * LLFPB4_B5_realVandermonde
      (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t)) := mul_pos hf hV
  unfold LLFPB4_B5_continuationVec LLFPB4_B5_averagedCircle
  rw [dif_pos ht]
  have := LLFPB4_B5_positiveNormalize_pos_smul _ (inv_pos.2 hc)
    (LLFPB4_circleChi L t (fun a => (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t a : ℂ)))
  rw [Complex.ofReal_inv] at this
  rw [this]
  rfl
-- AUX-END

theorem LLFPB4_B5_continuationVec_tendsto_zero {N : ℕ}
    (hN : 2 ≤ N) (L : ℝ) [Fact (0 < L)]
    (m : Fin N → ℤ) (hm : Monotone m) :
    Tendsto (LLFPB4_B5_continuationVec L m hm)
      (𝓝[>] (0 : ℝ)) (𝓝 (LLFPB4_B5_freeUnitVec L m)) :=
  LLFPB5_aux_E5H_tendsto_of_sqrt_bound _ _ (LLFPB4_B5_gapConstant L N)
    (2 * Real.sqrt
        ((N.factorial : ℝ) / (LLFPB4_B5_modeMultiplicityFactor m : ℝ)) *
          LLFPB4_B5_waveBoundConstant L N)
    (fun t ht hsmall => LLFPB4_B5_normalized_repeated_mode_bound hN L m hm t ht hsmall)

-- B4-0013-346
-- NEW (name proposed)
theorem LLFPB4_B5_continuationVec_continuousOn_pos {N : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (m : Fin N → ℤ) (hm : Monotone m) :
    ContinuousOn (LLFPB4_B5_continuationVec L m hm) (Set.Ioi 0) := by
  intro t0 ht0
  have ht0 : 0 < t0 := ht0
  refine ContinuousAt.continuousWithinAt ?_
  have hA := LLFPB5_aux_E5P14_averagedCircle_roots_tendsto L m hm t0 ht0
  have hk := (LLFPB4_B5_modeRoots_spec L (Fact.out : 0 < L) m hm t0 ht0).1
  have hne : LLFPB4_B5_averagedCircle L t0
      (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0) ≠ 0 := by
    have hnorm := LLFPB4_betheVec_norm L t0 ht0
      (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0) hk.injective
    have hchi : LLFPB4_circleChi L t0
        (fun a => (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0 a : ℂ)) ≠ 0 := by
      intro h0
      unfold LLFPB4_betheVec at hnorm
      rw [h0, smul_zero, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hV := LLFPB4_B5_realVandermonde_pos _ hk
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    have hc : (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos hf hV).ne'
    exact smul_ne_zero (inv_ne_zero hc) hchi
  have hnorm_cont : ContinuousAt (LLFPB4_B5_positiveNormalize :
      SymmetricSector (volume : Measure (AddCircle L)) N →
        SymmetricSector (volume : Measure (AddCircle L)) N)
      (LLFPB4_B5_averagedCircle L t0
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t0)) :=
    LLFPB4_B5_positiveNormalize_continuousOn.continuousAt
      (isOpen_compl_singleton.mem_nhds hne)
  have hcomp := hnorm_cont.tendsto.comp hA
  have heq : (LLFPB4_B5_continuationVec L m hm) =ᶠ[𝓝 t0]
      (fun t => LLFPB4_B5_positiveNormalize (LLFPB4_B5_averagedCircle L t
        (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m hm t))) := by
    filter_upwards [Ioi_mem_nhds ht0] with t ht
    exact LLFPB5_aux_E5P14_continuationVec_eq_normalize L m hm t ht
  have h0 := LLFPB5_aux_E5P14_continuationVec_eq_normalize L m hm t0 ht0
  show Tendsto _ _ _
  rw [h0]
  exact hcomp.congr' (heq.mono fun t ht => ht.symm)

-- B4-0013-347
-- NEW (name proposed)
noncomputable def LLFPB4_B5_sortedModes {N : ℕ}
    (m : Fin N → ℤ) : Fin N → ℤ :=
  m ∘ Tuple.sort m

-- NEW (names proposed)
theorem LLFPB4_B5_freeUnitVec_sort {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LLFPB4_B5_freeUnitVec L (LLFPB4_B5_sortedModes m) =
      LLFPB4_B5_freeUnitVec L m := by
  have hperm := symmetricTensorContinuousMultilinear_permutation
    (volume : Measure (AddCircle L)) N (Tuple.sort m)
    (fun i => physicalFourierMode L (m i))
  have hcircle : LLFPB4_B5_freeCircle L (m ∘ Tuple.sort m) =
      LLFPB4_B5_freeCircle L m := by
    change (Real.sqrt L : ℂ) ^ N •
        symmetricTensorContinuousMultilinear (volume : Measure (AddCircle L)) N
          (fun i => physicalFourierMode L (m (Tuple.sort m i))) =
      (Real.sqrt L : ℂ) ^ N •
        symmetricTensorContinuousMultilinear (volume : Measure (AddCircle L)) N
          (fun i => physicalFourierMode L (m i))
    exact congrArg (fun u : SymmetricSector (volume : Measure (AddCircle L)) N =>
      (Real.sqrt L : ℂ) ^ N • u) hperm
  unfold LLFPB4_B5_freeUnitVec LLFPB4_B5_sortedModes
  rw [hcircle]

-- AUX-BEGIN LLFPB5_aux_E5P14_freeCircle_ne_zero
theorem LLFPB5_aux_E5P14_freeCircle_ne_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LLFPB4_B5_freeCircle L m ≠ 0 := by
  classical
  let fixed : Finset (Equiv.Perm (Fin N)) :=
    Finset.univ.filter (fun σ => m = fun i => m (σ.symm i))
  have hfixed : 0 < fixed.card := by
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    funext i
    have hi : (1 : Equiv.Perm (Fin N)).symm i = i := by
      simpa only [Equiv.Perm.one_apply] using
        (Equiv.symm_apply_apply (1 : Equiv.Perm (Fin N)) i)
    simpa only [hi]
  have hsum : ∑ σ : Equiv.Perm (Fin N),
      (if m = fun i => m (σ.symm i) then (1 : ℂ) else 0) =
        (fixed.card : ℂ) := by
    calc
      _ = ∑ σ ∈ Finset.univ, if σ ∈ fixed then (1 : ℂ) else 0 := by
        apply Finset.sum_congr rfl
        intro σ hσ
        simp [fixed]
      _ = (fixed.card : ℂ) := by
        rw [Finset.sum_boole]
        simp [fixed]
  have hsumInner :
      ∑ σ : Equiv.Perm (Fin N),
        inner ℂ (fourierVecN L N m)
          (permutationL2 (volume : Measure (AddCircle L)) σ
            (fourierVecN L N m)) = (fixed.card : ℂ) := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin N),
          (if m = fun i => m (σ.symm i) then (1 : ℂ) else 0) := by
        apply Finset.sum_congr rfl
        intro σ hσ
        rw [permutationL2_fourierVecN, inner_fourierVecN]
      _ = _ := hsum
  have hcoef : inner ℂ (fourierVecN L N m)
      (symmetrizeL2 (volume : Measure (AddCircle L)) (fourierVecN L N m)) =
        (N.factorial : ℂ)⁻¹ * (fixed.card : ℂ) := by
    rw [symmetrizeL2_apply_fin, inner_smul_right, inner_sum, hsumInner]
  have hfact : (N.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero N
  have hcard : (fixed.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hfixed)
  have hcoef_ne : inner ℂ (fourierVecN L N m)
      (symmetrizeL2 (volume : Measure (AddCircle L)) (fourierVecN L N m)) ≠ 0 := by
    rw [hcoef]
    exact mul_ne_zero (inv_ne_zero hfact) hcard
  have hscale : (Real.sqrt L : ℂ) ^ N ≠ 0 := by
    apply pow_ne_zero
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Fact.out : 0 < L)).ne'
  have hpair : inner ℂ (fourierVecN L N m)
      (LLFPB4_B5_freeCircle L m : ProductL2
        (volume : Measure (AddCircle L)) (Fin N)) =
        (Real.sqrt L : ℂ) ^ N *
          inner ℂ (fourierVecN L N m)
            (symmetrizeL2 (volume : Measure (AddCircle L)) (fourierVecN L N m)) := by
    change inner ℂ (fourierVecN L N m)
      (((Real.sqrt L : ℂ) ^ N •
        symmetricSectorProjection (volume : Measure (AddCircle L)) N
          (fourierVecN L N m)) : SymmetricSector (volume : Measure (AddCircle L)) N) = _
    rw [Submodule.coe_smul, inner_smul_right, symmetricSectorProjection_coe]
  have hpair_ne : inner ℂ (fourierVecN L N m)
      (LLFPB4_B5_freeCircle L m : ProductL2
        (volume : Measure (AddCircle L)) (Fin N)) ≠ 0 := by
    rw [hpair]
    exact mul_ne_zero hscale hcoef_ne
  intro hzero
  have hzero' : (LLFPB4_B5_freeCircle L m : ProductL2
      (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
    exact congrArg (fun x : SymmetricSector (volume : Measure (AddCircle L)) N =>
      (x : ProductL2 (volume : Measure (AddCircle L)) (Fin N))) hzero
  apply hpair_ne
  rw [hzero']
  simp
-- AUX-END

theorem LLFPB4_B5_freeUnitVec_dense_span {N : ℕ}
    (L : ℝ) [Fact (0 < L)] :
    (Submodule.span ℂ
      (Set.range (fun m : {m : Fin N → ℤ // Monotone m} =>
        LLFPB4_B5_freeUnitVec L m.val))).topologicalClosure = ⊤ := by
  let S : Submodule ℂ (SymmetricSector (volume : Measure (AddCircle L)) N) :=
    Submodule.span ℂ (Set.range (fun m : {m : Fin N → ℤ // Monotone m} =>
      LLFPB4_B5_freeUnitVec L m.val))
  change S.topologicalClosure = ⊤
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  apply Subtype.ext
  have hunit : ∀ m : Fin N → ℤ,
      inner ℂ ψ (LLFPB4_B5_freeUnitVec L m) = 0 := by
    intro m
    have hsorted : Monotone (LLFPB4_B5_sortedModes m) := by
      simpa only [LLFPB4_B5_sortedModes] using Tuple.monotone_sort m
    have hmem : LLFPB4_B5_freeUnitVec L (LLFPB4_B5_sortedModes m) ∈ S :=
      Submodule.subset_span ⟨⟨LLFPB4_B5_sortedModes m, hsorted⟩, rfl⟩
    rw [← LLFPB4_B5_freeUnitVec_sort L m]
    exact S.inner_left_of_mem_orthogonal hmem hψ
  have hcoeff : ∀ m : Fin N → ℤ,
      inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (fourierVecN L N m) = 0 := by
    intro m
    have hfree := hunit m
    have hfreeProd : inner ℂ
        (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (LLFPB4_B5_freeUnitVec L m : ProductL2
          (volume : Measure (AddCircle L)) (Fin N)) = 0 := hfree
    have hcircle : LLFPB4_B5_freeCircle L m ≠ 0 :=
      LLFPB5_aux_E5P14_freeCircle_ne_zero L m
    have hnorm : ‖LLFPB4_B5_freeCircle L m‖ ≠ 0 :=
      norm_ne_zero_iff.mpr hcircle
    have hcircleInner : inner ℂ
        (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (LLFPB4_B5_freeCircle L m : ProductL2
          (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
      have hmul : (((‖LLFPB4_B5_freeCircle L m‖ : ℝ) : ℂ)⁻¹) *
          inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
            (LLFPB4_B5_freeCircle L m : ProductL2
              (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
        change inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
            (((‖LLFPB4_B5_freeCircle L m‖ : ℝ) : ℂ)⁻¹ •
              (LLFPB4_B5_freeCircle L m : ProductL2
                (volume : Measure (AddCircle L)) (Fin N))) = 0 at hfreeProd
        simpa only [inner_smul_right] using hfreeProd
      exact (mul_eq_zero.mp hmul).resolve_left
        (inv_ne_zero (Complex.ofReal_ne_zero.mpr hnorm))
    have hprojected : inner ℂ
        (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (symmetricSectorProjection (volume : Measure (AddCircle L)) N
          (fourierVecN L N m) : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
      have hscale : (Real.sqrt L : ℂ) ^ N ≠ 0 := by
        apply pow_ne_zero
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Fact.out : 0 < L)).ne'
      have hmul : (Real.sqrt L : ℂ) ^ N *
          inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
            (symmetricSectorProjection (volume : Measure (AddCircle L)) N
              (fourierVecN L N m) : ProductL2
                (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
        have hcircleInner' := hcircleInner
        change inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
            ((((Real.sqrt L : ℂ) ^ N •
              symmetricSectorProjection (volume : Measure (AddCircle L)) N
                (fourierVecN L N m)) : SymmetricSector (volume : Measure (AddCircle L)) N) :
              ProductL2 (volume : Measure (AddCircle L)) (Fin N)) = 0 at hcircleInner'
        simpa only [Submodule.coe_smul, inner_smul_right] using hcircleInner'
      exact (mul_eq_zero.mp hmul).resolve_left hscale
    have hsymm : inner ℂ (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (symmetrizeL2 (volume : Measure (AddCircle L))
        (fourierVecN L N m)) = 0 := by
      simpa only [symmetricSectorProjection_coe] using hprojected
    simpa only [inner_symmetricSector_symmetrize] using hsymm
  have hrepr : (fourierBasisN L N).repr
      (ψ : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) = 0 := by
    refine lp.ext (funext fun m => ?_)
    rw [HilbertBasis.repr_apply_apply, fourierBasisN_apply]
    simpa using congrArg conj (hcoeff m)
  exact (fourierBasisN L N).repr.injective (by simpa using hrepr)

-- B4-0013-348
-- NEW (name proposed)
noncomputable def LLFPB4_B5_freeEnergy {N : ℕ}
    (L : ℝ) (m : Fin N → ℤ) : ℝ :=
  ∑ a : Fin N, (LLFPB4_B5_modeFrequencies L m a) ^ 2

-- AUX-BEGIN LLFPB5_aux_E5P14_freeUnitVec_coef_zero
theorem LLFPB5_aux_E5P14_freeUnitVec_coef_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m q : Fin N → ℤ)
    (hq : q ∉ Finset.univ.image
      (fun σ : Equiv.Perm (Fin N) => fun i => m (σ i))) :
    LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
      (LLFPB4_B5_freeUnitVec L m) q = 0 := by
  classical
  have hsymm : inner ℂ (fourierVecN L N q)
      (symmetrizeL2 (volume : Measure (AddCircle L)) (fourierVecN L N m)) = 0 := by
    have hsum : ∑ σ : Equiv.Perm (Fin N),
        inner ℂ (fourierVecN L N q)
          (permutationL2 (volume : Measure (AddCircle L)) σ (fourierVecN L N m)) = 0 := by
      apply Finset.sum_eq_zero
      intro σ hσ
      rw [permutationL2_fourierVecN, inner_fourierVecN]
      have hneq : q ≠ fun i => m (σ.symm i) := by
        intro h
        apply hq
        exact Finset.mem_image.mpr ⟨σ.symm, Finset.mem_univ _, h.symm⟩
      simp [hneq]
    rw [symmetrizeL2_apply_fin, inner_smul_right, inner_sum, hsum]
    simp
  rw [LiebLiniger.FixedPeriod.EXT.HamN.coefSec,
    LiebLiniger.FixedPeriod.EXT.HamN.cSector_apply]
  change inner ℂ (fourierVecN L N q)
      (((‖LLFPB4_B5_freeCircle L m‖ : ℝ) : ℂ)⁻¹ •
        (LLFPB4_B5_freeCircle L m : ProductL2
          (volume : Measure (AddCircle L)) (Fin N))) = 0
  rw [inner_smul_right]
  unfold LLFPB4_B5_freeCircle
  change _ * inner ℂ (fourierVecN L N q)
    ((Real.sqrt L : ℂ) ^ N •
      (symmetricSectorProjection (volume : Measure (AddCircle L)) N
        (fourierVecN L N m) : ProductL2 (volume : Measure (AddCircle L)) (Fin N))) = 0
  rw [inner_smul_right]
  simp only [symmetricSectorProjection_coe, hsymm, mul_zero]
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P14_freeUnitVec_parseval
theorem LLFPB5_aux_E5P14_freeUnitVec_parseval {N : ℕ}
    (L : ℝ) [Fact (0 < L)]
    (v w : SymmetricSector (volume : Measure (AddCircle L)) N) :
    (∑' q, conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
      LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N w q) = inner ℂ v w := by
  calc
    _ = ∑' q, inner ℂ (v : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (fourierVecN L N q) *
        inner ℂ (fourierVecN L N q)
          (w : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) := by
      apply tsum_congr
      intro q
      simp [LiebLiniger.FixedPeriod.EXT.HamN.coefSec,
        LiebLiniger.FixedPeriod.EXT.HamN.cSector_apply, inner_conj_symm]
    _ = inner ℂ (v : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
        (w : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) := by
      simpa only [fourierBasisN_apply] using
        (fourierBasisN L N).tsum_inner_mul_inner
          (v : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
          (w : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
    _ = inner ℂ v w := rfl
-- AUX-END

-- NEW (names proposed)
theorem LLFPB4_B5_freeUnitVec_isH1 {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LiebLiniger.FixedPeriod.EXT.HamN.IsH1N L N
      (LLFPB4_B5_freeUnitVec L m) := by
  classical
  unfold LiebLiniger.FixedPeriod.EXT.HamN.IsH1N
  apply summable_of_ne_finset_zero
    (s := Finset.univ.image (fun σ : Equiv.Perm (Fin N) => fun i => m (σ i)))
  intro q hq
  rw [LLFPB5_aux_E5P14_freeUnitVec_coef_zero L m q hq]
  simp

theorem LLFPB4_B5_freeUnitVec_form_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ)
    (v : SymmetricSector (volume : Measure (AddCircle L)) N)
    (hv : LiebLiniger.FixedPeriod.EXT.HamN.IsH1N L N v) :
    LiebLiniger.FixedPeriod.EXT.HamN.formQN L N 0
      (LLFPB4_B5_freeUnitVec L m) v =
        inner ℂ v
          ((LLFPB4_B5_freeEnergy L m : ℂ) • LLFPB4_B5_freeUnitVec L m) := by
  classical
  let orbit : Finset (Fin N → ℤ) :=
    Finset.univ.image (fun σ : Equiv.Perm (Fin N) => fun i => m (σ i))
  have hweight (q : Fin N → ℤ) (hq : q ∈ orbit) :
      LiebLiniger.FixedPeriod.EXT.HamN.wtN L N q = LLFPB4_B5_freeEnergy L m := by
    rcases Finset.mem_image.mp hq with ⟨σ, hσ, hq⟩
    subst q
    simpa [LiebLiniger.FixedPeriod.EXT.HamN.wtN,
      LiebLiniger.FixedPeriod.EXT.HamN.waveNumber, LLFPB4_B5_freeEnergy,
      LLFPB4_B5_modeFrequencies] using
        (Equiv.sum_comp σ (fun i : Fin N =>
          (2 * Real.pi * (m i : ℝ) / L) ^ 2))
  have hterm (q : Fin N → ℤ) :
      ((LiebLiniger.FixedPeriod.EXT.HamN.wtN L N q : ℝ) : ℂ) *
          (conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
            LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
              (LLFPB4_B5_freeUnitVec L m) q) =
        (LLFPB4_B5_freeEnergy L m : ℂ) *
          (conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
            LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
              (LLFPB4_B5_freeUnitVec L m) q) := by
    by_cases hq : q ∈ orbit
    · rw [hweight q hq]
    · rw [LLFPB5_aux_E5P14_freeUnitVec_coef_zero L m q hq]
      simp
  have hcrossSummable :
      Summable (fun q =>
        conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
          LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
            (LLFPB4_B5_freeUnitVec L m) q) := by
    have hb := (fourierBasisN L N).summable_inner_mul_inner
      (v : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
      (LLFPB4_B5_freeUnitVec L m : ProductL2
        (volume : Measure (AddCircle L)) (Fin N))
    simpa only [fourierBasisN_apply,
      LiebLiniger.FixedPeriod.EXT.HamN.coefSec,
      LiebLiniger.FixedPeriod.EXT.HamN.cSector_apply, inner_conj_symm] using hb
  have hkinHasSum : HasSum (fun q =>
      ((LiebLiniger.FixedPeriod.EXT.HamN.wtN L N q : ℝ) : ℂ) *
        (conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
          LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
            (LLFPB4_B5_freeUnitVec L m) q))
      ((LLFPB4_B5_freeEnergy L m : ℂ) *
        ∑' q, conj (LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N v q) *
          LiebLiniger.FixedPeriod.EXT.HamN.coefSec L N
            (LLFPB4_B5_freeUnitVec L m) q) :=
    (hcrossSummable.hasSum.mul_left (LLFPB4_B5_freeEnergy L m : ℂ)).congr_fun
      (fun q => hterm q)
  have hkin := hkinHasSum.tsum_eq
  have hparseval := LLFPB5_aux_E5P14_freeUnitVec_parseval L v
    (LLFPB4_B5_freeUnitVec L m)
  simp [LiebLiniger.FixedPeriod.EXT.HamN.formQN]
  rw [hkin, hparseval]
  rfl

theorem LLFPB4_B5_freeUnitVec_domain_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LLFPB4_B5_freeUnitVec L m ∈
      (LiebLiniger.FixedPeriod.EXT.HamN.hamOpN L N 0
        (le_refl (0 : ℝ))).domain := by
  apply (LiebLiniger.FixedPeriod.EXT.HamN.kato_iff_domainN
    (L := L) (N := N) 0 (le_refl (0 : ℝ)) _).mp
  refine ⟨LLFPB4_B5_freeUnitVec_isH1 L m, ?_⟩
  refine ⟨(LLFPB4_B5_freeEnergy L m : ℂ) • LLFPB4_B5_freeUnitVec L m, ?_⟩
  intro v hv
  exact LLFPB4_B5_freeUnitVec_form_zero L m v hv

theorem LLFPB4_B5_freeUnitVec_ham_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LiebLiniger.FixedPeriod.EXT.HamN.hamOpN L N 0 (le_refl (0 : ℝ))
      ⟨LLFPB4_B5_freeUnitVec L m,
        LLFPB4_B5_freeUnitVec_domain_zero L m⟩ =
      (LLFPB4_B5_freeEnergy L m : ℂ) • LLFPB4_B5_freeUnitVec L m := by
  apply (LiebLiniger.FixedPeriod.EXT.HamN.hamOpN_eq_iff_form
    (L := L) (N := N) 0 (le_refl (0 : ℝ))
    ⟨LLFPB4_B5_freeUnitVec L m,
      LLFPB4_B5_freeUnitVec_domain_zero L m⟩
    ((LLFPB4_B5_freeEnergy L m : ℂ) • LLFPB4_B5_freeUnitVec L m)).mpr
  intro v hv
  exact LLFPB4_B5_freeUnitVec_form_zero L m v hv

end LiebLiniger.FixedPeriod.Quantum
