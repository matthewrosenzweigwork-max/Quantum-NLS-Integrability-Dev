/-
Batch005 E5 (completeness) statement skeleton, Part 13 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-342, 0013-343, 0013-375, 0013-376.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P13_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-342
-- NEW (names proposed)
noncomputable def LLFPB4_B5_modeMultiplicityFactor {N : ℕ}
    (m : Fin N → ℤ) : ℕ :=
  ∏ v ∈ (Finset.univ : Finset (Fin N)).image m,
    ((Finset.univ.filter (fun a : Fin N => m a = v)).card).factorial

noncomputable def LLFPB4_B5_modePermutationFibre {N : ℕ}
    (m q : Fin N → ℤ) : Finset (Equiv.Perm (Fin N)) :=
  Finset.univ.filter (fun σ => ∀ a : Fin N, m (σ a) = q a)

noncomputable def LLFPB4_B5_modeFibreEquiv {N : ℕ}
    (m q : Fin N → ℤ) (σ₀ : Equiv.Perm (Fin N))
    (hσ₀ : ∀ a : Fin N, m (σ₀ a) = q a) :
    {τ : Equiv.Perm (Fin N) // ∀ a, m (τ a) = m a} ≃
      {σ : Equiv.Perm (Fin N) // ∀ a, m (σ a) = q a} where
  toFun := fun τ => ⟨τ.val * σ₀,
    fun a => (τ.property (σ₀ a)).trans (hσ₀ a)⟩
  invFun := fun σ => ⟨σ.val * σ₀.symm,
    fun a => (σ.property (σ₀.symm a)).trans
      ((hσ₀ (σ₀.symm a)).symm.trans
        (congrArg m (σ₀.apply_symm_apply a)))⟩
  left_inv := fun τ => Subtype.ext
    (Equiv.ext (fun a => congrArg τ.val (σ₀.apply_symm_apply a)))
  right_inv := fun σ => Subtype.ext
    (Equiv.ext (fun a => congrArg σ.val (σ₀.symm_apply_apply a)))

-- NEW (names proposed); explicit block restriction and patching functions
noncomputable def LLFPB4_B5_restrictModeStabilizer {N : ℕ}
    (m : Fin N → ℤ)
    (τ : {τ : Equiv.Perm (Fin N) // ∀ a, m (τ a) = m a})
    (v : {v : ℤ // v ∈ (Finset.univ : Finset (Fin N)).image m}) :
    Equiv.Perm {a : Fin N // m a = v.val} where
  toFun := fun a => ⟨τ.val a.val, (τ.property a.val).trans a.property⟩
  invFun := fun a => ⟨τ.val.symm a.val,
    (τ.property (τ.val.symm a.val)).symm.trans
      ((congrArg m (τ.val.apply_symm_apply a.val)).trans a.property)⟩
  left_inv := fun a => Subtype.ext (τ.val.symm_apply_apply a.val)
  right_inv := fun a => Subtype.ext (τ.val.apply_symm_apply a.val)

noncomputable def LLFPB4_B5_patchModePermutations {N : ℕ}
    (m : Fin N → ℤ)
    (ρ : (v : {v : ℤ //
      v ∈ (Finset.univ : Finset (Fin N)).image m}) →
        Equiv.Perm {a : Fin N // m a = v.val})
    (a : Fin N) : Fin N :=
  (ρ ⟨m a, Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩⟩
    ⟨a, rfl⟩).val

noncomputable def LLFPB4_B5_unpatchModePermutations {N : ℕ}
    (m : Fin N → ℤ)
    (ρ : (v : {v : ℤ //
      v ∈ (Finset.univ : Finset (Fin N)).image m}) →
        Equiv.Perm {a : Fin N // m a = v.val}) : Fin N → Fin N :=
  LLFPB4_B5_patchModePermutations m (fun v => (ρ v).symm)


-- NEW (names proposed)
theorem LLFPB4_B5_mode_stabilizer_card {N : ℕ}
    (m : Fin N → ℤ) :
    (LLFPB4_B5_modePermutationFibre m m).card =
      LLFPB4_B5_modeMultiplicityFactor m := by
  classical
  have h := DomMulAct.stabilizer_card' m
  have e : LLFPB4_B5_modePermutationFibre m m =
      Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => m ∘ σ = m) := by
    ext σ
    simp [LLFPB4_B5_modePermutationFibre, funext_iff]
  rw [e, ← Fintype.card_subtype, h]
  unfold LLFPB4_B5_modeMultiplicityFactor
  refine Finset.prod_congr rfl (fun v _ => ?_)
  rw [Fintype.card_subtype]

theorem LLFPB4_B5_mode_fibre_card {N : ℕ}
    (m q : Fin N → ℤ) (σ₀ : Equiv.Perm (Fin N))
    (hσ₀ : ∀ a : Fin N, m (σ₀ a) = q a) :
    (LLFPB4_B5_modePermutationFibre m q).card =
      LLFPB4_B5_modeMultiplicityFactor m := by
  classical
  rw [← LLFPB4_B5_mode_stabilizer_card m]
  have hq : (LLFPB4_B5_modePermutationFibre m q).card =
      Fintype.card {σ : Equiv.Perm (Fin N) // ∀ a : Fin N, m (σ a) = q a} := by
    rw [Fintype.card_subtype]
    rfl
  have hm : (LLFPB4_B5_modePermutationFibre m m).card =
      Fintype.card {τ : Equiv.Perm (Fin N) // ∀ a : Fin N, m (τ a) = m a} := by
    rw [Fintype.card_subtype]
    rfl
  rw [hq, hm]
  exact (Fintype.card_congr (LLFPB4_B5_modeFibreEquiv m q σ₀ hσ₀)).symm

theorem LLFPB4_B5_monotone_modes_eq_of_perm {N : ℕ}
    (m q : Fin N → ℤ) (hm : Monotone m) (hq : Monotone q)
    (σ : Equiv.Perm (Fin N))
    (hσ : ∀ a : Fin N, m (σ a) = q a) :
    m = q := by
  have hq' : (m ∘ σ) = q := funext hσ
  have hsq : Tuple.sort (m ∘ σ) = Equiv.refl _ := by
    rw [hq']; exact Tuple.sort_eq_refl_iff_monotone.2 hq
  have hsm : Tuple.sort m = Equiv.refl _ := Tuple.sort_eq_refl_iff_monotone.2 hm
  have h2 : (m ∘ σ) ∘ Tuple.sort (m ∘ σ) = m ∘ Tuple.sort m :=
    Tuple.comp_perm_comp_sort_eq_comp_sort
  rw [hsq, hsm] at h2
  funext a
  have := congrFun h2 a
  simp only [Function.comp_apply, Equiv.refl_apply] at this
  rw [← hq']
  exact this.symm.trans rfl

-- B4-0013-343
-- NEW (names proposed)
noncomputable def LLFPB4_B5_freeWave {N : ℕ}
    (L : ℝ) (m : Fin N → ℤ) (x : Fin N → ℝ) : ℂ :=
  (N.factorial : ℂ)⁻¹ *
    ∑ σ : Equiv.Perm (Fin N),
      Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ a) : ℝ) / L : ℝ) : ℂ) *
          (x a : ℂ))

noncomputable def LLFPB4_B5_freeCircle {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  (Real.sqrt L : ℂ) ^ N •
    symmetricSectorProjection (volume : Measure (AddCircle L)) N
      (mixedTensorL2 (volume : Measure (AddCircle L))
        (fun a : Fin N => physicalFourierMode L (m a)))

noncomputable def LLFPB4_B5_freeUnitVec {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    SymmetricSector (volume : Measure (AddCircle L)) N :=
  ((‖LLFPB4_B5_freeCircle L m‖ : ℝ) : ℂ)⁻¹ •
    LLFPB4_B5_freeCircle L m

-- AUX-BEGIN LLFPB5_aux_E5P13_inner_symm_mixed
theorem LLFPB5_aux_E5P13_inner_symm_mixed {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (u w : Fin N → ℤ) :
    inner ℂ (symmetrizeL2 (volume : Measure (AddCircle L))
        (mixedTensorL2 (volume : Measure (AddCircle L))
          (fun a : Fin N => physicalFourierMode L (u a))))
      (symmetrizeL2 (volume : Measure (AddCircle L))
        (mixedTensorL2 (volume : Measure (AddCircle L))
          (fun a : Fin N => physicalFourierMode L (w a)))) =
      (N.factorial : ℂ)⁻¹ * ((LLFPB4_B5_modePermutationFibre u w).card : ℂ) := by
  classical
  have hs : ∀ x y : ProductL2 (volume : Measure (AddCircle L)) (Fin N),
      inner ℂ (symmetrizeL2 (volume : Measure (AddCircle L)) x) y = inner ℂ x (symmetrizeL2 (volume : Measure (AddCircle L)) y) :=
    fun x y => symmetrizeL2_isSymmetric (volume : Measure (AddCircle L)) x y
  rw [hs, symmetrizeL2_idempotent, symmetrizeL2_apply_fin, inner_smul_right, inner_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin N),
      inner ℂ (mixedTensorL2 (volume : Measure (AddCircle L)) (fun a : Fin N => physicalFourierMode L (u a)))
        (permutationL2 (volume : Measure (AddCircle L)) σ (mixedTensorL2 (volume : Measure (AddCircle L)) (fun a : Fin N => physicalFourierMode L (w a)))) =
      if (∀ a : Fin N, u (σ a) = w a) then 1 else 0 := by
    intro σ
    rw [permutationL2_mixedTensorL2, inner_mixedTensorL2]
    simp_rw [orthonormal_iff_ite.mp (orthonormal_physicalFourierMode L)]
    by_cases hc : ∀ a : Fin N, u (σ a) = w a
    · rw [if_pos hc]
      refine Finset.prod_eq_one (fun i _ => ?_)
      have := hc (σ.symm i)
      rw [Equiv.apply_symm_apply] at this
      rw [if_pos this]
    · rw [if_neg hc]
      push_neg at hc
      obtain ⟨a, ha⟩ := hc
      refine Finset.prod_eq_zero (Finset.mem_univ (σ a)) ?_
      rw [if_neg]
      simpa using ha
  simp_rw [hterm]
  rw [Finset.sum_boole]
  rfl
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P13_inner_sector_smul
theorem LLFPB5_aux_E5P13_inner_sector_smul {N : ℕ} (L : ℝ) [Fact (0 < L)] (c d : ℂ)
    (x y : SymmetricSector (volume : Measure (AddCircle L)) N) :
    inner ℂ (c • x) (d • y) = (starRingEnd ℂ) c * d * inner ℂ x y := by
  change inner ℂ (c • (x : ProductL2 (volume : Measure (AddCircle L)) (Fin N)))
    (d • (y : ProductL2 (volume : Measure (AddCircle L)) (Fin N))) = _
  rw [inner_smul_left, inner_smul_right]
  change _ = _ * _ * inner ℂ (x : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
    (y : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
  ring

-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P13_inner_self_sector
theorem LLFPB5_aux_E5P13_inner_self_sector {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (x : SymmetricSector (volume : Measure (AddCircle L)) N) :
    inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
  change inner ℂ (x : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
    (x : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) = _
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl
-- AUX-END

-- AUX-BEGIN LLFPB5_aux_E5P13_inner_freeCircle
theorem LLFPB5_aux_E5P13_inner_freeCircle {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (u w : Fin N → ℤ) :
    inner ℂ (LLFPB4_B5_freeCircle L u) (LLFPB4_B5_freeCircle L w) =
      (L : ℂ) ^ N * ((N.factorial : ℂ)⁻¹ *
        ((LLFPB4_B5_modePermutationFibre u w).card : ℂ)) := by
  unfold LLFPB4_B5_freeCircle
  change inner ℂ ((Real.sqrt L : ℂ) ^ N • symmetrizeL2 (volume : Measure (AddCircle L))
      (mixedTensorL2 (volume : Measure (AddCircle L))
        (fun a : Fin N => physicalFourierMode L (u a))))
    ((Real.sqrt L : ℂ) ^ N • symmetrizeL2 (volume : Measure (AddCircle L))
      (mixedTensorL2 (volume : Measure (AddCircle L))
        (fun a : Fin N => physicalFourierMode L (w a)))) = _
  rw [inner_smul_left, inner_smul_right, LLFPB5_aux_E5P13_inner_symm_mixed, map_pow,
    Complex.conj_ofReal, ← mul_assoc, ← mul_pow, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Fact.out : 0 < L).le]
-- AUX-END

-- NEW (names proposed)
theorem LLFPB4_B5_freeCircle_representative {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    physicalTransferWavefunction L N (LLFPB4_B5_freeCircle L m) =ᵐ[transferCoordinateMeasure L N] LLFPB4_B5_freeWave L m := by
  classical
  have h0 := physicalTransferWavefunction_ae L N (LLFPB4_B5_freeCircle L m)
  have hco : ((LLFPB4_B5_freeCircle L m : SymmetricSector (volume : Measure (AddCircle L)) N) :
      ProductL2 (volume : Measure (AddCircle L)) (Fin N)) =
      (Real.sqrt L : ℂ) ^ N • symmetrizeL2 (volume : Measure (AddCircle L))
        (mixedTensorL2 (volume : Measure (AddCircle L))
          (fun a : Fin N => physicalFourierMode L (m a))) := rfl
  have hvec : (circleIntervalSymmetricSectorEquiv L N (LLFPB4_B5_freeCircle L m) :
      ProductL2 (transferIntervalMeasure L) (Fin N)) =
      (Real.sqrt L : ℂ) ^ N • ((N.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin N),
        mixedTensorL2 (transferIntervalMeasure L)
          (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))) := by
    rw [circleIntervalSymmetricSectorEquiv_coe, hco, map_smul]
    congr 1
    rw [circleIntervalProductL2Equiv_apply, circleToIntervalProductL2_symmetrize,
      ← circleIntervalProductL2Equiv_apply, circleIntervalProductL2Equiv_mixedTensor,
      symmetrizeL2_apply_fin]
    simp only [permutationL2_mixedTensorL2]
  have h1 : ((circleIntervalSymmetricSectorEquiv L N (LLFPB4_B5_freeCircle L m) :
      ProductL2 (transferIntervalMeasure L) (Fin N)) : (Fin N → ℝ) → ℂ) =ᵐ[transferCoordinateMeasure L N]
      fun x => (Real.sqrt L : ℂ) ^ N * ((N.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin N),
        (mixedTensorL2 (transferIntervalMeasure L)
          (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))) x) := by
    rw [hvec]
    filter_upwards [Lp.coeFn_smul ((Real.sqrt L : ℂ) ^ N)
        ((N.factorial : ℂ)⁻¹ • ∑ σ : Equiv.Perm (Fin N),
          mixedTensorL2 (transferIntervalMeasure L)
            (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))),
      Lp.coeFn_smul ((N.factorial : ℂ)⁻¹) (∑ σ : Equiv.Perm (Fin N),
          mixedTensorL2 (transferIntervalMeasure L)
            (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))),
      Lp.coeFn_finsetSum Finset.univ (fun σ : Equiv.Perm (Fin N) =>
          mixedTensorL2 (transferIntervalMeasure L)
            (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i)))))]
      with x hx1 hx2 hx3
    rw [hx1, Pi.smul_apply, hx2, Pi.smul_apply, hx3, Finset.sum_apply]
    rfl
  have hsum : ∀ᵐ x ∂transferCoordinateMeasure L N, ∀ σ : Equiv.Perm (Fin N),
      (mixedTensorL2 (transferIntervalMeasure L)
        (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))) x =
      ∏ i : Fin N, ((Real.sqrt L : ℂ)⁻¹ *
        fourier (T := L) (m (σ.symm i)) ((x i : ℝ) : AddCircle L)) := by
    rw [ae_all_iff]
    intro σ
    have hf : (fun x : Fin N → ℝ => fun i => circleIntervalL2Equiv L
          (physicalFourierMode L (m (σ.symm i))) (x i))
        =ᵐ[transferCoordinateMeasure L N]
        fun x => fun i => (Real.sqrt L : ℂ)⁻¹ *
          fourier (T := L) (m (σ.symm i)) ((x i : ℝ) : AddCircle L) := by
      refine Measure.ae_eq_pi (μ := fun _ : Fin N => transferIntervalMeasure L)
        (f := fun i x => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))) x)
        (f' := fun i x => (Real.sqrt L : ℂ)⁻¹ *
          fourier (T := L) (m (σ.symm i)) ((x : ℝ) : AddCircle L)) (fun i => ?_)
      have e1 := circleToIntervalL2_coeFn L (physicalFourierMode L (m (σ.symm i)))
      have e2 := (intervalToCircle_measurePreserving L).quasiMeasurePreserving.ae_eq_comp
        (physicalFourierMode_coeFn L (m (σ.symm i)))
      exact e1.trans e2
    filter_upwards [coeFn_mixedTensorL2 (transferIntervalMeasure L)
        (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i)))), hf]
      with x hx hfx
    rw [hx]
    exact congrArg (fun v : Fin N → ℂ => ∏ i, v i) hfx
  have hsq : (Real.sqrt L : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  have hcancel : (Real.sqrt L : ℂ) ^ N * ((Real.sqrt L : ℂ)⁻¹) ^ N = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hsq, one_pow]
  filter_upwards [h0, h1, hsum] with x hx0 hx1 hx2
  have key : ∀ σ : Equiv.Perm (Fin N),
      ∏ i : Fin N, ((Real.sqrt L : ℂ)⁻¹ *
        fourier (T := L) (m (σ.symm i)) ((x i : ℝ) : AddCircle L)) =
      ((Real.sqrt L : ℂ)⁻¹) ^ N * Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ.symm a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ)) := by
    intro σ
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    simp_rw [fourier_coe_apply]
    rw [← Complex.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  have hreidx : ∑ σ : Equiv.Perm (Fin N), Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ.symm a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ)) =
      ∑ σ : Equiv.Perm (Fin N), Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ)) :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) (fun σ : Equiv.Perm (Fin N) =>
      Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ)))
  have hS : ∑ σ : Equiv.Perm (Fin N),
      (mixedTensorL2 (transferIntervalMeasure L)
        (fun i => circleIntervalL2Equiv L (physicalFourierMode L (m (σ.symm i))))) x =
      ((Real.sqrt L : ℂ)⁻¹) ^ N * ∑ σ : Equiv.Perm (Fin N), Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ)) := by
    rw [Finset.sum_congr rfl (fun σ _ => (hx2 σ).trans (key σ)), ← Finset.mul_sum, hreidx]
  rw [hx0, hx1, hS]
  unfold LLFPB4_B5_freeWave
  generalize (∑ σ : Equiv.Perm (Fin N), Complex.exp (Complex.I *
        ∑ a : Fin N, ((2 * Real.pi * (m (σ a) : ℝ) / L : ℝ) : ℂ) * (x a : ℂ))) = S
  linear_combination ((N.factorial : ℂ)⁻¹ * S) * hcancel

theorem LLFPB4_B5_freeCircle_norm_sq {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    ‖LLFPB4_B5_freeCircle L m‖ ^ 2 =
      L ^ N * (LLFPB4_B5_modeMultiplicityFactor m : ℝ) /
        (N.factorial : ℝ) := by
  have h := LLFPB5_aux_E5P13_inner_freeCircle L m m
  rw [LLFPB4_B5_mode_stabilizer_card, LLFPB5_aux_E5P13_inner_self_sector] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  rw [h]
  ring

theorem LLFPB4_B5_freeCircle_ne_zero {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    LLFPB4_B5_freeCircle L m ≠ 0 := by
  intro h0
  have h := LLFPB4_B5_freeCircle_norm_sq L m
  rw [h0, norm_zero] at h
  have hL : (0 : ℝ) < L := Fact.out
  have hD : (0 : ℝ) < (LLFPB4_B5_modeMultiplicityFactor m : ℝ) := by
    apply Nat.cast_pos.mpr
    unfold LLFPB4_B5_modeMultiplicityFactor
    exact Finset.prod_pos (fun v _ => Nat.factorial_pos _)
  have hF : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have : (0 : ℝ) < L ^ N * (LLFPB4_B5_modeMultiplicityFactor m : ℝ) / (N.factorial : ℝ) :=
    div_pos (mul_pos (pow_pos hL N) hD) hF
  rw [← h] at this
  norm_num at this

theorem LLFPB4_B5_freeUnitVec_norm {N : ℕ}
    (L : ℝ) [Fact (0 < L)] (m : Fin N → ℤ) :
    ‖LLFPB4_B5_freeUnitVec L m‖ = 1 := by
  have hne : ‖LLFPB4_B5_freeCircle L m‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (LLFPB4_B5_freeCircle_ne_zero L m)
  unfold LLFPB4_B5_freeUnitVec
  rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ hne]

-- B4-0013-375
-- NEW (name proposed)
theorem LLFPB4_B5_freeUnitVec_orthonormal {N : ℕ}
    (L : ℝ) [Fact (0 < L)] :
    Orthonormal ℂ
      (fun m : {m : Fin N → ℤ // Monotone m} =>
        LLFPB4_B5_freeUnitVec L m.val) := by
  rw [orthonormal_iff_ite]
  intro m q
  by_cases h : m = q
  · subst h
    rw [if_pos rfl, LLFPB5_aux_E5P13_inner_self_sector, LLFPB4_B5_freeUnitVec_norm]
    norm_num
  · rw [if_neg h]
    have hfib : LLFPB4_B5_modePermutationFibre m.val q.val = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro σ hσ
      have hσ' : ∀ a : Fin N, m.val (σ a) = q.val a := by
        simpa [LLFPB4_B5_modePermutationFibre] using hσ
      exact h (Subtype.ext
        (LLFPB4_B5_monotone_modes_eq_of_perm m.val q.val m.property q.property σ hσ'))
    unfold LLFPB4_B5_freeUnitVec
    rw [LLFPB5_aux_E5P13_inner_sector_smul, LLFPB5_aux_E5P13_inner_freeCircle, hfib]
    simp

-- B4-0013-376
-- NEW (name proposed)
def LLFPB4_B5_constantModes (N : ℕ) (q : ℤ) :
    {m : Fin N → ℤ // Monotone m} :=
  ⟨fun _ => q, fun _ _ _ => le_refl q⟩

-- NEW (names proposed)
theorem LLFPB4_B5_constantModes_injective (N : ℕ) (hN : 0 < N) :
    Function.Injective (LLFPB4_B5_constantModes N) := by
  intro q q' h
  have h1 := congrArg (fun x : {m : Fin N → ℤ // Monotone m} => x.val ⟨0, hN⟩) h
  simpa [LLFPB4_B5_constantModes] using h1

theorem LLFPB4_B5_sector_not_finiteDimensional
    (N : ℕ) (hN : 0 < N) (L : ℝ) [Fact (0 < L)] :
    ¬ FiniteDimensional ℂ
      (SymmetricSector (volume : Measure (AddCircle L)) N) := by
  intro hfd
  have hon : Orthonormal ℂ
      (fun q : ℤ => LLFPB4_B5_freeUnitVec L (fun _ : Fin N => q)) :=
    (LLFPB4_B5_freeUnitVec_orthonormal (N := N) L).comp
      (fun q : ℤ => LLFPB4_B5_constantModes N q) (LLFPB4_B5_constantModes_injective N hN)
  have hfin : Finite ℤ := hon.linearIndependent.finite
  exact not_finite ℤ

end LiebLiniger.FixedPeriod.Quantum
