/-
Batch005 E5 helper lemmas that sit in no Pro piece (support-only, not rooted, no node credit).
Used inside the proofs of 0013-345/346 (H1, H2, H3), 0012-340/0013-350 (H4) and 0013-353 (H5).
Imports only Parts 3, 5, 12, 13 of E5 (no Part 14-16), so Parts 14, 15, 16 may import this file.
Auxiliary lemmas are named `LLFPB5_aux_E5H_*`.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part5
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part12
import LiebLiniger.FixedPeriod.Consultations.Batch005.E5Part13

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
universe u
namespace LiebLiniger.FixedPeriod.Quantum

-- H2: the free repeated-mode wave is the zero-coupling averaged wave
theorem LLFPB5_aux_E5H_freeWave_eq_averagedWave_zero {N : ℕ}
    (L : ℝ) (m : Fin N → ℤ) (x : Fin N → ℝ) :
    LLFPB4_B5_freeWave L m x =
      LLFPB4_B5_averagedWave 0 (LLFPB4_B5_modeFrequencies L m) x := by
  classical
  set p := LLFPB4_B5_modeFrequencies L m with hp
  set τ := Tuple.sort x with hτ
  unfold LLFPB4_B5_averagedWave LLFPB4_B5_averagedChamberWave LLFPB4_B5_freeWave
  have h0 : ∀ σ : Equiv.Perm (Fin N),
      (∏ a : Fin N, ∏ b ∈ Finset.univ.filter (fun b => a < b),
          (1 - Complex.I * ((0 : ℝ) : ℂ) / ((p (σ b) : ℂ) - (p (σ a) : ℂ)))) = 1 := by
    intro σ; simp
  simp only [h0, one_mul]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight τ) _ _ fun σ => ?_
  congr 2
  show ∑ a : Fin N, ((p (σ a) : ℝ) : ℂ) * (x a : ℂ) =
    ∑ a : Fin N, ((p ((σ * τ) a) : ℝ) : ℂ) * ((LLFPB4_sort x a : ℝ) : ℂ)
  exact (Equiv.sum_comp τ (fun b => ((p (σ b) : ℝ) : ℂ) * (x b : ℂ))).symm

-- H1: a uniform bound on the centered cube controls the circle-sector norm, with exact constant `sqrt (L ^ N)`
theorem LLFPB5_aux_E5H_transferCoordinateMeasure_univ_toReal (L : ℝ) (hL : 0 ≤ L) (N : ℕ) :
    (transferCoordinateMeasure L N Set.univ).toReal = L ^ N := by
  rw [Measure.pi_univ, ENNReal.toReal_prod]
  simp only [transferIntervalMeasure, Measure.restrict_apply_univ, Real.volume_Icc,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show L / 2 - -L / 2 = L by ring, ENNReal.toReal_ofReal hL]

theorem LLFPB5_aux_E5H_sector_norm_le_of_cube_bound {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (w : SymmetricSector (volume : Measure (AddCircle L)) N)
    (f : (Fin N → ℝ) → ℂ) (C : ℝ)
    (hrep : ((circleIntervalSymmetricSectorEquiv L N w :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] f)
    (hbound : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) → ‖f x‖ ≤ C) :
    ‖w‖ ≤ Real.sqrt (L ^ N) * C := by
  have hL : 0 < L := Fact.out
  have hC : 0 ≤ C :=
    (norm_nonneg _).trans (hbound 0 (fun a => by simpa [abs_of_pos hL] using by linarith))
  set F : ProductL2 (transferIntervalMeasure L) (Fin N) :=
    ((circleIntervalSymmetricSectorEquiv L N w : SymmetricSector (transferIntervalMeasure L) N) :
      ProductL2 (transferIntervalMeasure L) (Fin N)) with hF
  have hnorm : ‖w‖ = ‖F‖ := by
    rw [hF, ← (circleIntervalSymmetricSectorEquiv L N).norm_map w]
    rfl
  have hcube : ∀ᵐ x ∂(transferCoordinateMeasure L N),
      x ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (-L / 2) (L / 2)) := by
    rw [transferCoordinateMeasure_eq_restrict_closedCube]
    exact MeasureTheory.ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
  have hae : ∀ᵐ x ∂(transferCoordinateMeasure L N), ‖F x‖ ≤ C := by
    filter_upwards [hrep, hcube] with x hx hxc
    rw [hx]
    refine hbound x fun a => ?_
    have := hxc a (Set.mem_univ a)
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  have h := Lp.norm_le_of_ae_bound hC hae
  rw [hnorm]
  refine h.trans (le_of_eq ?_)
  congr 1
  have hu : ((measureUnivNNReal (transferCoordinateMeasure L N) : ℝ≥0) : ℝ) = L ^ N := by
    rw [measureUnivNNReal, ENNReal.coe_toNNReal_eq_toReal]
    exact LLFPB5_aux_E5H_transferCoordinateMeasure_univ_toReal L hL.le N
  rw [hu, Real.sqrt_eq_rpow]
  norm_num

theorem LLFPB5_aux_E5H_sector_sub_norm_le_of_cube_bound {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (u v : SymmetricSector (volume : Measure (AddCircle L)) N)
    (f g : (Fin N → ℝ) → ℂ) (C : ℝ)
    (hu : ((circleIntervalSymmetricSectorEquiv L N u :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] f)
    (hv : ((circleIntervalSymmetricSectorEquiv L N v :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] g)
    (hbound : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) → ‖f x - g x‖ ≤ C) :
    ‖u - v‖ ≤ Real.sqrt (L ^ N) * C := by
  refine LLFPB5_aux_E5H_sector_norm_le_of_cube_bound L (u - v) (fun x => f x - g x) C ?_ hbound
  have h1 : ((circleIntervalSymmetricSectorEquiv L N (u - v) :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N)) =
      ((circleIntervalSymmetricSectorEquiv L N u : SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N)) -
      ((circleIntervalSymmetricSectorEquiv L N v : SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N)) := by
    rw [map_sub]; rfl
  rw [h1]
  filter_upwards [Lp.coeFn_sub
    ((circleIntervalSymmetricSectorEquiv L N u : SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
    ((circleIntervalSymmetricSectorEquiv L N v : SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N)), hu, hv] with x hx hux hvx
  rw [hx, Pi.sub_apply, hux, hvx]

/-- The same bound with the symmetric `physicalTransferWavefunction` representatives. -/
theorem LLFPB5_aux_E5H_sector_sub_norm_le_of_cube_bound_phys {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (u v : SymmetricSector (volume : Measure (AddCircle L)) N)
    (f g : (Fin N → ℝ) → ℂ) (C : ℝ)
    (hu : physicalTransferWavefunction L N u =ᵐ[transferCoordinateMeasure L N] f)
    (hv : physicalTransferWavefunction L N v =ᵐ[transferCoordinateMeasure L N] g)
    (hbound : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) → ‖f x - g x‖ ≤ C) :
    ‖u - v‖ ≤ Real.sqrt (L ^ N) * C :=
  LLFPB5_aux_E5H_sector_sub_norm_le_of_cube_bound L u v f g C
    ((physicalTransferWavefunction_ae L N u).symm.trans hu)
    ((physicalTransferWavefunction_ae L N v).symm.trans hv) hbound

-- representative of the P1 circle vector
theorem LLFPB5_aux_E5H_circleChi_rep {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (K : Fin N → ℂ) :
    ((circleIntervalSymmetricSectorEquiv L N (LLFPB4_circleChi L ε K) :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] LLFPB4_wave (Complex.I * (ε : ℂ)) K := by
  unfold LLFPB4_circleChi
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact LLFPB4_intervalChi_coeFn L _ K

/-- 346 step 5/6: continuity estimate of the unnormalised circle vector from a uniform cube bound. -/
theorem LLFPB5_aux_E5H_circleChi_sub_norm_le {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε ε' : ℝ)
    (K K' : Fin N → ℂ) (C : ℝ)
    (hbound : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) →
      ‖LLFPB4_wave (Complex.I * (ε : ℂ)) K x - LLFPB4_wave (Complex.I * (ε' : ℂ)) K' x‖ ≤ C) :
    ‖LLFPB4_circleChi L ε K - LLFPB4_circleChi L ε' K'‖ ≤ Real.sqrt (L ^ N) * C :=
  LLFPB5_aux_E5H_sector_sub_norm_le_of_cube_bound L _ _ _ _ C
    (LLFPB5_aux_E5H_circleChi_rep L ε K) (LLFPB5_aux_E5H_circleChi_rep L ε' K') hbound

-- 345 step 2: the vector `averagedCircle` has representative `averagedWave`
theorem LLFPB5_aux_E5H_averagedCircle_rep {N : ℕ} (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (k : Fin N → ℝ) (hk : StrictMono k) :
    ((circleIntervalSymmetricSectorEquiv L N
        ((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
          LLFPB4_circleChi L t (fun a => (k a : ℂ))) :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] LLFPB4_B5_averagedWave t k := by
  have hc : (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ) ≠ 0 := by
    have hV := LLFPB4_B5_realVandermonde_pos k hk
    have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
    exact_mod_cast (mul_pos hf hV).ne'
  have h1 : ((circleIntervalSymmetricSectorEquiv L N
        ((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
          LLFPB4_circleChi L t (fun a => (k a : ℂ))) :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N)) =
      (((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
        ((circleIntervalSymmetricSectorEquiv L N
          (LLFPB4_circleChi L t (fun a => (k a : ℂ))) :
          SymmetricSector (transferIntervalMeasure L) N) :
            ProductL2 (transferIntervalMeasure L) (Fin N)) := by
    rw [map_smul]; rfl
  rw [h1]
  filter_upwards [Lp.coeFn_smul
      ((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹)
      ((circleIntervalSymmetricSectorEquiv L N
          (LLFPB4_circleChi L t (fun a => (k a : ℂ))) :
          SymmetricSector (transferIntervalMeasure L) N) :
            ProductL2 (transferIntervalMeasure L) (Fin N)),
    LLFPB5_aux_E5H_circleChi_rep L t (fun a => (k a : ℂ))] with x hx hxr
  rw [hx, Pi.smul_apply, hxr, smul_eq_mul, LLFPB4_B5_wave_averaged_factor t k hk x,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- 345 step 4: the quantitative L² estimate for `averagedCircle` against any vector with a
comparison representative; `C` is the uniform cube bound of 341. -/
theorem LLFPB5_aux_E5H_averagedCircle_sub_norm_le {N : ℕ} (L : ℝ) [Fact (0 < L)] (t : ℝ)
    (k : Fin N → ℝ) (hk : StrictMono k)
    (v : SymmetricSector (volume : Measure (AddCircle L)) N) (g : (Fin N → ℝ) → ℂ) (C : ℝ)
    (hv : ((circleIntervalSymmetricSectorEquiv L N v :
        SymmetricSector (transferIntervalMeasure L) N) :
          ProductL2 (transferIntervalMeasure L) (Fin N))
      =ᵐ[transferCoordinateMeasure L N] g)
    (hbound : ∀ x : Fin N → ℝ, (∀ a, |x a| ≤ L / 2) →
      ‖LLFPB4_B5_averagedWave t k x - g x‖ ≤ C) :
    ‖((((N.factorial : ℝ) * LLFPB4_B5_realVandermonde k : ℝ) : ℂ)⁻¹ •
        LLFPB4_circleChi L t (fun a => (k a : ℂ))) - v‖ ≤ Real.sqrt (L ^ N) * C :=
  LLFPB5_aux_E5H_sector_sub_norm_le_of_cube_bound L _ v _ g C
    (LLFPB5_aux_E5H_averagedCircle_rep L t k hk) hv hbound

-- H3: real-half-line continuity (positive branch + right limit at 0) gives `ℝ≥0`-continuity on `Iic T`
theorem LLFPB5_aux_E5H_continuousOn_nnreal_of_pos_and_limit {E : Type*} [TopologicalSpace E]
    (f : ℝ → E) (T : ℝ≥0)
    (hpos : ContinuousOn f (Set.Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0))) :
    ContinuousOn (fun t : ℝ≥0 => f (t : ℝ)) (Set.Iic T) := by
  intro t _
  by_cases ht : (t : ℝ) = 0
  · have h0 : ContinuousWithinAt f (Set.Ici (0 : ℝ)) (t : ℝ) := by
      rw [ht]
      exact continuousWithinAt_Ioi_iff_Ici.1 hzero
    exact h0.comp (NNReal.continuous_coe.continuousWithinAt)
      (fun s _ => Set.mem_Ici.2 s.2)
  · have htp : (0 : ℝ) < t := lt_of_le_of_ne t.2 (Ne.symm ht)
    exact ((hpos.continuousAt (Ioi_mem_nhds htp)).comp
      NNReal.continuous_coe.continuousAt).continuousWithinAt

/-- Same, with the limit vector given separately (345 + 346 + `continuationVec_zero`). -/
theorem LLFPB5_aux_E5H_continuousOn_nnreal_of_pos_and_limit' {E : Type*} [TopologicalSpace E]
    (f : ℝ → E) (v : E) (T : ℝ≥0) (hf0 : f 0 = v)
    (hpos : ContinuousOn f (Set.Ioi 0))
    (hzero : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v)) :
    ContinuousOn (fun t : ℝ≥0 => f (t : ℝ)) (Set.Iic T) :=
  LLFPB5_aux_E5H_continuousOn_nnreal_of_pos_and_limit f T hpos (hf0 ▸ hzero)

/-- 345 step 9: a `C √t` bound valid while `G √t ≤ 1` gives the right limit. -/
theorem LLFPB5_aux_E5H_tendsto_of_sqrt_bound {E : Type*} [NormedAddCommGroup E]
    (f : ℝ → E) (v : E) (G C : ℝ)
    (hbound : ∀ t : ℝ, 0 < t → G * Real.sqrt t ≤ 1 → ‖f t - v‖ ≤ C * Real.sqrt t) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 v) := by
  have hsq : Tendsto (fun t : ℝ => Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa using this
  have hG : ∀ᶠ t in 𝓝[>] (0 : ℝ), G * Real.sqrt t ≤ 1 := by
    have h := (hsq.const_mul G)
    rw [mul_zero] at h
    exact (h.eventually (ge_mem_nhds zero_lt_one)).mono fun t ht => ht
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hC : Tendsto (fun t : ℝ => C * Real.sqrt t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsq.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ hC
  filter_upwards [hG, hpos] with t h1 h2 using hbound t h2 h1

-- H4: LogBethe / source residual => exponential Bethe equations (the hypothesis `BetheEq L ε k` of
-- E1 head B4-0012-340, i.e. `LLFPB4_B5_BetheEq`, which unfolds to exactly the displayed conclusion)
theorem LLFPB5_aux_E5H_betheEq_of_logBethe {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : Fin N → ℝ) (hI : BetheQuantumParity I ∧ StrictMono I)
    (k : Fin N → ℝ) (hk : StrictMono k) (hlog : LogBethe L ε I k) :
    ∀ j : Fin N, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
         ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ))) := by
  obtain ⟨m, hm, rfl⟩ := (bethe_strict_quantum_labels_iff_integer_occupations I).1 hI
  have hres := (logarithmic_bethe_iff_existing_residual hL hε _ hk).1 hlog
  have hfreq : betheOccupationFrequency L (betheQuantumOfIntegerLabels m) =
      fun a => 2 * Real.pi * (m a : ℝ) / L := by
    funext a
    exact betheOccupationFrequency_quantumOfIntegerLabels L m a
  rw [hfreq] at hres
  exact LLFPB4_aux_P_mult_bethe L ε hL k hk.injective m hres

/-- The same for the canonical mode roots of E5 piece 333 at positive coupling `t`. -/
theorem LLFPB5_aux_E5H_betheEq_of_modeRoots {N : ℕ} (L : ℝ) (hL : 0 < L)
    (m : Fin N → ℤ) (hm : Monotone m) (t : ℝ) (ht : 0 < t) :
    ∀ j : Fin N,
      Complex.exp (Complex.I * (LLFPB4_B5_modeRoots L hL m hm t j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((LLFPB4_B5_modeRoots L hL m hm t j : ℂ) -
            (LLFPB4_B5_modeRoots L hL m hm t a : ℂ) + Complex.I * (t : ℂ)) /
         ((LLFPB4_B5_modeRoots L hL m hm t j : ℂ) -
            (LLFPB4_B5_modeRoots L hL m hm t a : ℂ) - Complex.I * (t : ℂ))) := by
  obtain ⟨hmono, hres⟩ := LLFPB5_aux_E5P3_residual L hL m hm t ht
  exact LLFPB4_aux_P_mult_bethe L t hL _ hmono.injective m hres

-- H5: sector-level reindexing between admissible Bethe labels and sorted occupation modes
section Reindex

theorem LLFPB5_aux_E5H_orthonormal_reindex_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {κ ι : Type*} (v : ι → H) (e : κ ≃ ι) :
    Orthonormal ℂ (v ∘ e) ↔ Orthonormal ℂ v := by
  refine ⟨fun h => ?_, fun h => h.comp e e.injective⟩
  have := h.comp e.symm e.symm.injective
  have hc : (v ∘ e) ∘ e.symm = v := by
    funext i; simp
  rwa [hc] at this

theorem LLFPB5_aux_E5H_dense_span_reindex_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {κ ι : Type*} (v : ι → H) (e : κ ≃ ι) :
    (Submodule.span ℂ (Set.range (v ∘ e))).topologicalClosure = ⊤ ↔
      (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ := by
  rw [e.surjective.range_comp]


/-- The sorted-mode Bethe family; verbatim the body of `LLFPB4_B5_sectorBetheVector` (353). -/
noncomputable def LLFPB5_aux_E5H_sortedBetheVector {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (m : SortedOccupationModes N) : SymmetricSector (volume : Measure (AddCircle L)) N :=
  LLFPB4_betheVec L ε
    (fun a => (LLFPB4_B5_modeRoots L (Fact.out : 0 < L) m.val m.property ε a : ℂ))

/-- Roots attached to an admissible Bethe quantum-number vector: the canonical roots (E5 piece 333)
of its recovered sorted integer modes. -/
noncomputable def LLFPB5_aux_E5H_allowedRoots {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (I : AllowedBetheQuantumNumbers N) : Fin N → ℝ :=
  LLFPB4_B5_modeRoots L (Fact.out : 0 < L)
    ((sortedModesBetheQuantumEquiv N).symm I).val ((sortedModesBetheQuantumEquiv N).symm I).property ε

/-- The Bethe vector attached to an admissible label. -/
noncomputable def LLFPB5_aux_E5H_allowedBetheVector {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (I : AllowedBetheQuantumNumbers N) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  LLFPB4_betheVec L ε (fun a => (LLFPB5_aux_E5H_allowedRoots L ε I a : ℂ))

/-- The Bethe family over admissible labels is the sorted-mode family reindexed by the inverse of the
accepted equivalence. -/
theorem LLFPB5_aux_E5H_allowedBetheVector_eq_comp {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) :
    LLFPB5_aux_E5H_allowedBetheVector (N := N) L ε =
      LLFPB5_aux_E5H_sortedBetheVector L ε ∘ (sortedModesBetheQuantumEquiv N).symm :=
  rfl

/-- Each member solves the logarithmic Bethe equations with exactly its own admissible label. -/
theorem LLFPB5_aux_E5H_allowedRoots_spec {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (I : AllowedBetheQuantumNumbers N) :
    StrictMono (LLFPB5_aux_E5H_allowedRoots L ε I) ∧
      LogBethe L ε I.val (LLFPB5_aux_E5H_allowedRoots L ε I) := by
  have hI : betheQuantumOfIntegerLabels ((sortedModesBetheQuantumEquiv N).symm I).val = I.val :=
    congrArg Subtype.val ((sortedModesBetheQuantumEquiv N).apply_symm_apply I)
  obtain ⟨h1, h2⟩ := LLFPB4_B5_modeRoots_spec L (Fact.out : 0 < L)
    ((sortedModesBetheQuantumEquiv N).symm I).val ((sortedModesBetheQuantumEquiv N).symm I).property
    ε hε
  rw [hI] at h2
  exact ⟨h1, h2⟩

/-- Transport of the two Hilbert-basis hypotheses of 353 between the sorted and the admissible index. -/
theorem LLFPB5_aux_E5H_allowed_orthonormal_iff {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) :
    Orthonormal ℂ (LLFPB5_aux_E5H_allowedBetheVector (N := N) L ε) ↔
      Orthonormal ℂ (LLFPB5_aux_E5H_sortedBetheVector (N := N) L ε) :=
  LLFPB5_aux_E5H_orthonormal_reindex_iff
    (H := SymmetricSector (volume : Measure (AddCircle L)) N)
    (LLFPB5_aux_E5H_sortedBetheVector (N := N) L ε) (sortedModesBetheQuantumEquiv N).symm

theorem LLFPB5_aux_E5H_allowed_dense_iff {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) :
    (Submodule.span ℂ (Set.range (LLFPB5_aux_E5H_allowedBetheVector (N := N) L ε))).topologicalClosure
        = ⊤ ↔
      (Submodule.span ℂ (Set.range (LLFPB5_aux_E5H_sortedBetheVector (N := N) L ε))).topologicalClosure
        = ⊤ :=
  LLFPB5_aux_E5H_dense_span_reindex_iff
    (H := SymmetricSector (volume : Measure (AddCircle L)) N)
    (LLFPB5_aux_E5H_sortedBetheVector (N := N) L ε) (sortedModesBetheQuantumEquiv N).symm

/-- A Hilbert basis over the sorted modes with the Bethe vectors, reindexed by 377. -/
theorem LLFPB5_aux_E5H_reindexBasis_allowed_apply {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ)
    (b : HilbertBasis (SortedOccupationModes N) ℂ
      (SymmetricSector (volume : Measure (AddCircle L)) N))
    (hb : ∀ m : SortedOccupationModes N, b m = LLFPB5_aux_E5H_sortedBetheVector L ε m)
    (I : AllowedBetheQuantumNumbers N) :
    LLFPB4_B5_reindexBasis b (sortedModesBetheQuantumEquiv N).symm I =
      LLFPB5_aux_E5H_allowedBetheVector L ε I := by
  rw [LLFPB4_B5_reindexBasis_apply, hb]
  rfl

end Reindex
