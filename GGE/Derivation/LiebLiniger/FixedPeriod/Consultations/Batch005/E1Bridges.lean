/-
Batch005 E1, bridge lemmas for the Part-5 heads B4-0012-328 and B4-0012-335 (support-only, not rooted, no node credit).
Supplies the unlisted bridges of `E1Statements.FLAGS.md` B.6 so that 328 and 335 can use head 325 as a black box:
(a) the continuous periodic lift of the box representative and `coeFn (circleChi) =ᵐ F`;
(b) circle <-> closed-box integral transport;
(c) `MemLp 2` and measurability of the lift of `boxGrad`;
(d) the smooth test map `φ_m = charN m ∘ lift` with `Dφ_m(e_p) = i k_{m_p} φ_m` and the box-periodicity hypothesis of 325;
plus the Parseval/kinetic identity and conditional consumers `E1B_328_of_325`, `E1B_335_of_325_332_348`.
Auxiliary names: `LLFPB5_aux_E1B_*`. Statements of the E1Part heads are not touched.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNRestrictForm
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part2
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part3
import LiebLiniger.FixedPeriod.Consultations.Batch005.E1Part4

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal
open MeasureTheory
open LiebLiniger.FixedPeriod.EXT
namespace LiebLiniger.FixedPeriod.Quantum

-- AUX-BEGIN E1Bridges_coordinates
/-- The cell `{x | Tuple.sort x = σ}` is measurable. -/
theorem LLFPB5_aux_E1B_sort_cell_measurable (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    MeasurableSet {x : Fin N → ℝ | Tuple.sort x = σ} := by
  have h : {x : Fin N → ℝ | Tuple.sort x = σ} =
      (⋂ i, ⋂ j, {x : Fin N → ℝ | i ≤ j → x (σ i) ≤ x (σ j)}) ∩
      (⋂ i, ⋂ j, {x : Fin N → ℝ | i < j → x (σ i) = x (σ j) → σ i < σ j}) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [eq_comm, Tuple.eq_sort_iff]
    exact Iff.rfl
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
  · by_cases hij : i ≤ j
    · simp only [hij, true_imp_iff]
      exact measurableSet_le (measurable_pi_apply _) (measurable_pi_apply _)
    · simp [hij]
  · by_cases hij : i < j
    · by_cases hs : σ i < σ j
      · simp [hs]
      · simp only [hij, true_imp_iff, hs, imp_false]
        exact (measurableSet_eq_fun (measurable_pi_apply (σ i)) (measurable_pi_apply (σ j))).compl
    · simp [hij]

theorem LLFPB5_aux_E1B_dChi_continuous {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (q : Fin N) :
    Continuous (LLFPB4_B5_dChi h K q) := by
  unfold LLFPB4_B5_dChi
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => ?_))
  exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply a))

theorem LLFPB5_aux_E1B_dChi_bound {N : ℕ} (h : ℂ) (k : Fin N → ℝ) (q : Fin N) :
    ∃ C : ℝ, ∀ x : Fin N → ℝ, ‖LLFPB4_B5_dChi h (fun j => (k j : ℂ)) q x‖ ≤ C := by
  refine ⟨∑ σ : Equiv.Perm (Fin N), ‖Complex.I * (k (σ q) : ℂ)‖ * ‖LLFPB4_amp h (fun j => (k j : ℂ)) σ‖,
    fun x => ?_⟩
  unfold LLFPB4_B5_dChi
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  rw [norm_mul, norm_mul]
  have hexp : ‖Complex.exp (Complex.I * ∑ a, (k (σ a) : ℂ) * (x a : ℂ))‖ = 1 := by
    have : ∑ a, (k (σ a) : ℂ) * (x a : ℂ) = ((∑ a, k (σ a) * x a : ℝ) : ℂ) := by push_cast; rfl
    rw [this]
    exact Complex.norm_exp_I_mul_ofReal _
  rw [hexp, mul_one]

theorem LLFPB5_aux_E1B_boxGrad_eq_sum {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N)
    (x : Fin N → ℝ) :
    LLFPB4_B5_boxGrad h K p x =
      ∑ σ : Equiv.Perm (Fin N), {x : Fin N → ℝ | Tuple.sort x = σ}.indicator
        (fun x => LLFPB4_B5_dChi h K (σ.symm p) (x ∘ σ)) x := by
  rw [Finset.sum_eq_single (Tuple.sort x)]
  · simp [LLFPB4_B5_boxGrad, LLFPB4_sort]
  · intro σ _ hσ
    exact Set.indicator_of_notMem (fun hx => hσ hx.symm) _
  · exact fun h => absurd (Finset.mem_univ _) h

theorem LLFPB5_aux_E1B_boxGrad_measurable {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N) :
    Measurable (LLFPB4_B5_boxGrad h K p) := by
  have : LLFPB4_B5_boxGrad h K p = fun x => ∑ σ : Equiv.Perm (Fin N),
      {x : Fin N → ℝ | Tuple.sort x = σ}.indicator
        (fun x => LLFPB4_B5_dChi h K (σ.symm p) (x ∘ σ)) x :=
    funext (LLFPB5_aux_E1B_boxGrad_eq_sum h K p)
  rw [this]
  refine Finset.measurable_sum _ fun σ _ => Measurable.indicator ?_
    (LLFPB5_aux_E1B_sort_cell_measurable N σ)
  refine (LLFPB5_aux_E1B_dChi_continuous h K _).measurable.comp ?_
  exact measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)

theorem LLFPB5_aux_E1B_boxGrad_bound {N : ℕ} (h : ℂ) (k : Fin N → ℝ) (p : Fin N) :
    ∃ C : ℝ, ∀ x : Fin N → ℝ, ‖LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x‖ ≤ C := by
  choose C hC using LLFPB5_aux_E1B_dChi_bound h k
  refine ⟨∑ q, |C q|, fun x => ?_⟩
  unfold LLFPB4_B5_boxGrad
  refine (hC _ _).trans ((le_abs_self _).trans ?_)
  exact Finset.single_le_sum (f := fun q => |C q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
-- AUX-END E1Bridges_coordinates

-- AUX-BEGIN E1Bridges_transport
theorem LLFPB5_aux_E1B_box_eq (L : ℝ) (N : ℕ) :
    LLFPB4_B5_box L N = Set.univ.pi fun _ : Fin N => Set.Icc (-L / 2) (L / 2) := by
  ext x
  simp only [LLFPB4_B5_box, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]

theorem LLFPB5_aux_E1B_tcm_eq (L : ℝ) (N : ℕ) :
    transferCoordinateMeasure L N =
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict (LLFPB4_B5_box L N) := by
  rw [LLFPB5_aux_E1B_box_eq]
  exact transferCoordinateMeasure_eq_restrict_closedCube L N

theorem LLFPB5_aux_E1B_box_measurable (L : ℝ) (N : ℕ) : MeasurableSet (LLFPB4_B5_box L N) := by
  rw [LLFPB5_aux_E1B_box_eq]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Icc

/-- (b) Transport of a box integral to the circle product. -/
theorem LLFPB5_aux_E1B_integral_box_to_circle {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (f : (Fin N → ℝ) → ℂ)
    (hf : AEStronglyMeasurable f
      ((Measure.pi fun _ : Fin N => (volume : Measure ℝ)).restrict (LLFPB4_B5_box L N))) :
    (∫ x in LLFPB4_B5_box L N, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∫ z, f (circleToIntervalCoordinates L N z)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  have h := circleToIntervalCoordinates_measurePreserving L N
  rw [← LLFPB5_aux_E1B_tcm_eq] at hf ⊢
  rw [← h.map_eq] at hf
  rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hf

/-- (b) Transport of a circle-product integral to the closed box. -/
theorem LLFPB5_aux_E1B_integral_circle_to_box {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (G : (Fin N → AddCircle L) → ℂ)
    (hG : AEStronglyMeasurable G (Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) :
    (∫ z, G z ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) =
      ∫ x in LLFPB4_B5_box L N, G (intervalToCircleCoordinates L N x)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have h := intervalToCircleCoordinates_measurePreserving L N
  rw [← LLFPB5_aux_E1B_tcm_eq]
  rw [← h.map_eq] at hG
  conv_lhs => rw [← h.map_eq]
  exact integral_map h.measurable.aemeasurable hG

theorem LLFPB5_aux_E1B_lift_cti {N : ℕ} (L : ℝ) [Fact (0 < L)] (z : Fin N → AddCircle L) :
    intervalToCircleCoordinates L N (circleToIntervalCoordinates L N z) = z := by
  funext i
  exact AddCircle.coe_equivIoc

/-- (a) The continuous periodic lift of the box representative, and `coeFn circleChi =ᵐ F`. -/
theorem LLFPB5_aux_E1B_circleChi_lift {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    ∃ F : (Fin N → AddCircle L) → ℂ, Continuous F ∧
      (∀ x ∈ LLFPB4_B5_box L N,
        F (intervalToCircleCoordinates L N x) =
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) ∧
      ((LLFPB4_circleChi L ε (fun j => (k j : ℂ)) : HamN.SymSec L N) :
          (Fin N → AddCircle L) → ℂ) =ᵐ[
        Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))] F := by
  have hL : 0 < L := Fact.out
  have hcont := (LLFPB4_wave_continuous_symmetric (N := N) (Complex.I * (ε : ℂ))
    (fun j => (k j : ℂ))).1
  have hface : ∀ (a : Fin N) (x : Fin N → ℝ), (∀ j, -L / 2 ≤ x j ∧ x j ≤ L / 2) →
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Function.update x a (-L / 2)) =
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Function.update x a (L / 2)) := by
    intro a x hx
    cases N with
    | zero => exact a.elim0
    | succ n => exact LLFPB4_B5_sorted_box_face_values n L ε hL hε k hB a x hx
  obtain ⟨F, hFc, hF⟩ := LLFPB4_B5_periodic_continuous_descent L _ hcont hface
  refine ⟨F, hFc, hF, ?_⟩
  set u := LLFPB4_circleChi L ε (fun j => (k j : ℂ)) with hu
  have h1 : circleToIntervalProductL2 L N (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) =
      (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) :
        ProductL2 (transferIntervalMeasure L) (Fin N)) := by
    have := congrArg (fun v : SymmetricSector (transferIntervalMeasure L) N =>
      (v : ProductL2 (transferIntervalMeasure L) (Fin N)))
      ((circleIntervalSymmetricSectorEquiv L N).apply_symm_apply
        (LLFPB4_intervalChi L (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))))
    exact this
  have h2 := circleToIntervalProductL2_coeFn L N (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
  rw [h1] at h2
  have h3 := LLFPB4_intervalChi_coeFn L (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
  have h4 : (fun x => F (intervalToCircleCoordinates L N x)) =ᵐ[transferCoordinateMeasure L N]
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) := by
    rw [LLFPB5_aux_E1B_tcm_eq]
    filter_upwards [ae_restrict_mem (LLFPB5_aux_E1B_box_measurable L N)] with x hx using hF x hx
  have h5 : (fun x => (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
      (intervalToCircleCoordinates L N x)) =ᵐ[transferCoordinateMeasure L N]
        fun x => F (intervalToCircleCoordinates L N x) :=
    h2.symm.trans (h3.trans h4.symm)
  have h6 := (circleToIntervalCoordinates_measurePreserving L N).quasiMeasurePreserving.ae_eq_comp h5
  simp only [Function.comp_def, LLFPB5_aux_E1B_lift_cti] at h6
  exact h6
-- AUX-END E1Bridges_transport

-- AUX-BEGIN E1Bridges_testmap
/-- (d) The smooth test map `φ_m = charN m ∘ lift : ℝ^N → ℂ`. -/
def LLFPB5_E1B_testMap (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ) (x : Fin N → ℝ) : ℂ :=
  HamN.charN L N m (intervalToCircleCoordinates L N x)

/-- The real-linear exponent `x ↦ i Σ_j k_{m_j} x_j` of the test map. -/
def LLFPB5_E1B_testLin (L : ℝ) {N : ℕ} (m : Fin N → ℤ) : (Fin N → ℝ) →L[ℝ] ℂ :=
  ∑ j, (Complex.I * (HamN.waveNumber L (m j) : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj j))

/-- The Fréchet derivative `Dφ_m x = φ_m x • (x ↦ i Σ_j k_{m_j} x_j)`. -/
def LLFPB5_E1B_testMapD (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ) (x : Fin N → ℝ) :
    (Fin N → ℝ) →L[ℝ] ℂ :=
  LLFPB5_E1B_testMap L m x • LLFPB5_E1B_testLin L m

theorem LLFPB5_aux_E1B_testLin_apply (L : ℝ) {N : ℕ} (m : Fin N → ℤ) (x : Fin N → ℝ) :
    LLFPB5_E1B_testLin L m x = ∑ j, Complex.I * (HamN.waveNumber L (m j) : ℂ) * (x j : ℂ) := by
  simp [LLFPB5_E1B_testLin]

theorem LLFPB5_aux_E1B_testMap_eq (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ) (x : Fin N → ℝ) :
    LLFPB5_E1B_testMap L m x =
      ((Real.sqrt L : ℂ)⁻¹) ^ N * Complex.exp (LLFPB5_E1B_testLin L m x) := by
  unfold LLFPB5_E1B_testMap HamN.charN HamN.charE intervalToCircleCoordinates
  simp only [fourier_coe_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.exp_sum, LLFPB5_aux_E1B_testLin_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hL : (L : ℂ) ≠ 0 := by
    have : (0 : ℝ) < L := Fact.out
    exact_mod_cast this.ne'
  simp only [HamN.waveNumber]
  push_cast
  field_simp

theorem LLFPB5_aux_E1B_testMap_continuous (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ) :
    Continuous (LLFPB5_E1B_testMap L m) := by
  have : LLFPB5_E1B_testMap L m = fun x => ((Real.sqrt L : ℂ)⁻¹) ^ N *
      Complex.exp (LLFPB5_E1B_testLin L m x) := funext (LLFPB5_aux_E1B_testMap_eq L m)
  rw [this]
  exact continuous_const.mul (Complex.continuous_exp.comp (LLFPB5_E1B_testLin L m).continuous)

theorem LLFPB5_aux_E1B_testMap_hasFDerivAt (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ)
    (x : Fin N → ℝ) :
    HasFDerivAt (LLFPB5_E1B_testMap L m) (LLFPB5_E1B_testMapD L m x) x := by
  have : LLFPB5_E1B_testMap L m = fun x => ((Real.sqrt L : ℂ)⁻¹) ^ N *
      Complex.exp (LLFPB5_E1B_testLin L m x) := funext (LLFPB5_aux_E1B_testMap_eq L m)
  rw [this]
  have h := (((LLFPB5_E1B_testLin L m).hasFDerivAt (x := x)).cexp).const_mul
    (((Real.sqrt L : ℂ)⁻¹) ^ N)
  convert h using 1
  unfold LLFPB5_E1B_testMapD
  rw [LLFPB5_aux_E1B_testMap_eq, smul_smul]

theorem LLFPB5_aux_E1B_testMapD_continuous (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ) :
    Continuous (LLFPB5_E1B_testMapD L m) :=
  (LLFPB5_aux_E1B_testMap_continuous L m).smul continuous_const

theorem LLFPB5_aux_E1B_testMapD_single (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ)
    (p : Fin N) (x : Fin N → ℝ) :
    LLFPB5_E1B_testMapD L m x (Pi.single p 1) =
      Complex.I * (HamN.waveNumber L (m p) : ℂ) * LLFPB5_E1B_testMap L m x := by
  unfold LLFPB5_E1B_testMapD
  rw [smul_apply, LLFPB5_aux_E1B_testLin_apply]
  have : ∀ j, Complex.I * (HamN.waveNumber L (m j) : ℂ) * ((Pi.single p (1 : ℝ) : Fin N → ℝ) j : ℂ) =
      if j = p then Complex.I * (HamN.waveNumber L (m j) : ℂ) else 0 := by
    intro j
    by_cases hj : j = p
    · subst hj; simp
    · simp [hj]
  simp_rw [this]
  rw [Finset.sum_ite_eq' Finset.univ p, if_pos (Finset.mem_univ p), smul_eq_mul, mul_comm]

/-- The box-periodicity hypothesis of head 325 holds for `φ_m` (even off the box). -/
theorem LLFPB5_aux_E1B_testMap_periodic (L : ℝ) [Fact (0 < L)] {N : ℕ} (m : Fin N → ℤ)
    (a : Fin N) (x : Fin N → ℝ) :
    LLFPB5_E1B_testMap L m (Function.update x a (-L / 2)) =
      LLFPB5_E1B_testMap L m (Function.update x a (L / 2)) := by
  have h : ((-L / 2 : ℝ) : AddCircle L) = ((L / 2 : ℝ) : AddCircle L) := by
    have := AddCircle.coe_add_period L (-L / 2)
    rw [← this]
    congr 1
    ring
  have e : ∀ t : ℝ, intervalToCircleCoordinates L N (Function.update x a t) =
      Function.update (intervalToCircleCoordinates L N x) a (t : AddCircle L) := by
    intro t
    funext i
    by_cases hi : i = a
    · subst hi; simp [intervalToCircleCoordinates]
    · simp [intervalToCircleCoordinates, hi]
  unfold LLFPB5_E1B_testMap
  rw [e, e, h]
-- AUX-END E1Bridges_testmap

-- AUX-BEGIN E1Bridges_coefficients
theorem LLFPB5_aux_E1B_repr_eq_integral (L : ℝ) [Fact (0 < L)] {N : ℕ}
    (g : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) (m : Fin N → ℤ) :
    (HamN.fourierBasisN L N).repr g m =
      ∫ z, conj (HamN.charN L N m z) * g z
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  rw [HamN.coefN_eq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [HamN.fourierVecN_ae (L := L) (N := N) m] with z hz
  rw [hz]
  simp [mul_comm]

/-- The Fourier coefficients of the explicit circle vector are box integrals against `conj φ_m`. -/
theorem LLFPB5_aux_E1B_coefSec_circleChi {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (m : Fin N → ℤ) :
    HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m =
      ∫ x in LLFPB4_B5_box L N, conj (LLFPB5_E1B_testMap L m x) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  obtain ⟨F, hFc, hFb, hae⟩ := LLFPB5_aux_E1B_circleChi_lift L ε hε k hB
  have h1 : HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m =
      ∫ z, conj (HamN.charN L N m z) * F z
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    show (HamN.fourierBasisN L N).repr
      (LLFPB4_circleChi L ε (fun j => (k j : ℂ)) : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) m = _
    rw [LLFPB5_aux_E1B_repr_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hae] with z hz
    rw [hz]
  have hcont : Continuous (fun z : Fin N → AddCircle L => conj (HamN.charN L N m z) * F z) :=
    (Complex.continuous_conj.comp (LLFPB5_aux_E1P4_charN_continuous L m)).mul hFc
  rw [h1, LLFPB5_aux_E1B_integral_circle_to_box L _ hcont.aestronglyMeasurable]
  refine setIntegral_congr_fun (LLFPB5_aux_E1B_box_measurable L N) fun x hx => ?_
  show conj (HamN.charN L N m (intervalToCircleCoordinates L N x)) *
    F (intervalToCircleCoordinates L N x) = _
  rw [hFb x hx]
  rfl

/-- (c) The lift of `boxGrad` to the circle product. -/
def LLFPB5_E1B_gradFun (L : ℝ) [Fact (0 < L)] {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (p : Fin N)
    (z : Fin N → AddCircle L) : ℂ :=
  LLFPB4_B5_boxGrad h K p (circleToIntervalCoordinates L N z)

theorem LLFPB5_aux_E1B_gradFun_measurable (L : ℝ) [Fact (0 < L)] {N : ℕ} (h : ℂ) (K : Fin N → ℂ)
    (p : Fin N) : Measurable (LLFPB5_E1B_gradFun L h K p) :=
  (LLFPB5_aux_E1B_boxGrad_measurable h K p).comp
    (circleToIntervalCoordinates_measurePreserving L N).measurable

/-- (c) `MemLp 2` of the lift of `boxGrad` (real roots). -/
theorem LLFPB5_E1B_gradFun_memLp (L : ℝ) [Fact (0 < L)] {N : ℕ} (h : ℂ) (k : Fin N → ℝ)
    (p : Fin N) :
    MemLp (LLFPB5_E1B_gradFun L h (fun j => (k j : ℂ)) p) 2
      (Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
  obtain ⟨C, hC⟩ := LLFPB5_aux_E1B_boxGrad_bound h k p
  exact MemLp.of_bound (LLFPB5_aux_E1B_gradFun_measurable L h _ p).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun z => hC _)

/-- (c) The L² class of the lift of `boxGrad`. -/
def LLFPB5_E1B_gradL2 (L : ℝ) [Fact (0 < L)] {N : ℕ} (h : ℂ) (k : Fin N → ℝ) (p : Fin N) :
    ProductL2 (volume : Measure (AddCircle L)) (Fin N) :=
  (LLFPB5_E1B_gradFun_memLp L h k p).toLp _

theorem LLFPB5_aux_E1B_repr_gradL2 (L : ℝ) [Fact (0 < L)] {N : ℕ} (h : ℂ) (k : Fin N → ℝ)
    (p : Fin N) (m : Fin N → ℤ) :
    (HamN.fourierBasisN L N).repr (LLFPB5_E1B_gradL2 L h k p) m =
      ∫ x in LLFPB4_B5_box L N, conj (LLFPB5_E1B_testMap L m x) *
        LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  rw [LLFPB5_aux_E1B_repr_eq_integral]
  have hm : Measurable (fun x : Fin N → ℝ => conj (LLFPB5_E1B_testMap L m x) *
      LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x) :=
    (Complex.continuous_conj.comp (LLFPB5_aux_E1B_testMap_continuous L m)).measurable.mul
      (LLFPB5_aux_E1B_boxGrad_measurable h _ p)
  rw [LLFPB5_aux_E1B_integral_box_to_circle L _ hm.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (LLFPB5_E1B_gradFun_memLp L h k p)] with z hz
  simp only [LLFPB5_E1B_testMap, LLFPB5_aux_E1B_lift_cti]
  show _ * (LLFPB5_E1B_gradL2 L h k p) z = _
  unfold LLFPB5_E1B_gradL2
  rw [hz]
  rfl

/-- Statement of head B4-0012-325 for fixed data `(L, ε, k)`, used as the hypothesis of the
conditional consumers below (the head has the extra arguments `hL hε hB` in front). -/
def LLFPB5_E1B_H325 {N : ℕ} (L ε : ℝ) (k : Fin N → ℝ) : Prop :=
  ∀ (p : Fin N) (φ : (Fin N → ℝ) → ℂ)
    (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ))
    (_ : Continuous φ) (_ : Continuous Dφ)
    (_ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (_ : ∀ (a : Fin N) (x : Fin N → ℝ), x ∈ LLFPB4_B5_box L N →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2))),
    (∫ x in LLFPB4_B5_box L N,
      conj (Dφ x (Pi.single p 1)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
    -(∫ x in LLFPB4_B5_box L N,
      conj (φ x) * LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ))
        (fun j => (k j : ℂ)) p x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)))

/-- The key coefficient identity: `∫_box conj φ_m ∂_p χ = i k_{m_p} ĉ_m`, from head 325 with `φ = φ_m`. -/
theorem LLFPB5_E1B_coeff_gradient_of_325 {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k)
    (m : Fin N → ℤ) (p : Fin N) :
    (∫ x in LLFPB4_B5_box L N, conj (LLFPB5_E1B_testMap L m x) *
        LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      Complex.I * (HamN.waveNumber L (m p) : ℂ) *
        HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m := by
  have h := h325 p (LLFPB5_E1B_testMap L m) (LLFPB5_E1B_testMapD L m)
    (LLFPB5_aux_E1B_testMap_continuous L m) (LLFPB5_aux_E1B_testMapD_continuous L m)
    (LLFPB5_aux_E1B_testMap_hasFDerivAt L m) (fun a x _ => LLFPB5_aux_E1B_testMap_periodic L m a x)
  have e : ∀ x, conj (LLFPB5_E1B_testMapD L m x (Pi.single p 1)) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x =
      (-(Complex.I * (HamN.waveNumber L (m p) : ℂ))) *
        (conj (LLFPB5_E1B_testMap L m x) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) := by
    intro x
    rw [LLFPB5_aux_E1B_testMapD_single]
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  simp_rw [e] at h
  rw [integral_const_mul, ← LLFPB5_aux_E1B_coefSec_circleChi L ε hε k hB m] at h
  linear_combination h
-- AUX-END E1Bridges_coefficients

/-- Conditional consumer: head 328 from head 325 (bridges (a)-(d) + 327). -/
theorem LLFPB5_E1B_328_of_325 {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k) :
    HamN.IsH1N L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) := by
  refine LLFPB4_B5_coeff_derivatives_imply_H1 L _
    (fun p => LLFPB5_E1B_gradL2 L (Complex.I * (ε : ℂ)) k p) (fun p m => ?_)
  rw [LLFPB5_aux_E1B_repr_gradL2, LLFPB5_E1B_coeff_gradient_of_325 L ε hε k hB h325]

-- AUX-BEGIN E1Bridges_parseval
theorem LLFPB5_aux_E1B_trigPoly_continuous (L : ℝ) [Fact (0 < L)] {N : ℕ}
    (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    Continuous (HamN.trigPoly (L := L) S c) := by
  unfold HamN.trigPoly
  exact continuous_finsetSum _ fun m _ => continuous_const.mul (LLFPB5_aux_E1P4_charN_continuous L m)

theorem LLFPB5_aux_E1B_cti_mem_box {N : ℕ} (L : ℝ) [Fact (0 < L)] (z : Fin N → AddCircle L) :
    circleToIntervalCoordinates L N z ∈ LLFPB4_B5_box L N := by
  intro i
  have h := (AddCircle.equivIoc L (-L / 2) (z i)).2
  have h' : -L / 2 < ((AddCircle.equivIoc L (-L / 2) (z i) : ℝ)) ∧
      ((AddCircle.equivIoc L (-L / 2) (z i) : ℝ)) ≤ -L / 2 + L := h
  show -L / 2 ≤ ((AddCircle.equivIoc L (-L / 2) (z i) : ℝ)) ∧
    ((AddCircle.equivIoc L (-L / 2) (z i) : ℝ)) ≤ L / 2
  constructor
  · exact h'.1.le
  · have := h'.2; linarith

/-- `coeFn circleChi =ᵐ wave ∘ cti` on the circle product. -/
theorem LLFPB5_aux_E1B_circleChi_ae_wave {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) :
    ((LLFPB4_circleChi L ε (fun j => (k j : ℂ)) : HamN.SymSec L N) :
        (Fin N → AddCircle L) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))]
      fun z => LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
        (circleToIntervalCoordinates L N z) := by
  obtain ⟨F, hFc, hFb, hae⟩ := LLFPB5_aux_E1B_circleChi_lift L ε hε k hB
  filter_upwards [hae] with z hz
  rw [hz, ← hFb _ (LLFPB5_aux_E1B_cti_mem_box L z), LLFPB5_aux_E1B_lift_cti]

/-- Pairing of a box function against a finite trigonometric polynomial, through the L² class. -/
theorem LLFPB5_aux_E1B_box_trig_pairing {N : ℕ} (L : ℝ) [Fact (0 < L)]
    (S : Finset (Fin N → ℤ)) (a : (Fin N → ℤ) → ℂ)
    (g : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) (G : (Fin N → ℝ) → ℂ)
    (hG : Measurable G)
    (hgG : (g : (Fin N → AddCircle L) → ℂ) =ᵐ[
      Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))]
      fun z => G (circleToIntervalCoordinates L N z)) :
    (∫ x in LLFPB4_B5_box L N,
      conj (HamN.trigPoly (L := L) S a (intervalToCircleCoordinates L N x)) * G x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ m ∈ S, conj (a m) * (HamN.fourierBasisN L N).repr g m := by
  have hm : Measurable (fun x : Fin N → ℝ =>
      conj (HamN.trigPoly (L := L) S a (intervalToCircleCoordinates L N x)) * G x) :=
    (Complex.continuous_conj.measurable.comp
      ((LLFPB5_aux_E1B_trigPoly_continuous L S a).measurable.comp
        (intervalToCircleCoordinates_measurePreserving L N).measurable)).mul hG
  rw [LLFPB5_aux_E1B_integral_box_to_circle L _ hm.aestronglyMeasurable]
  have h2 : (∫ z, conj (HamN.trigPoly (L := L) S a (intervalToCircleCoordinates L N
        (circleToIntervalCoordinates L N z))) * G (circleToIntervalCoordinates L N z)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L)))) =
      ∫ z, conj (HamN.trigPoly (L := L) S a z) * g z
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    refine integral_congr_ae ?_
    filter_upwards [hgG] with z hz
    rw [LLFPB5_aux_E1B_lift_cti, hz]
  rw [h2]
  have h3 : ⟪HamN.trigVec (L := L) S a, g⟫_ℂ = ∫ z, conj (HamN.trigPoly (L := L) S a z) * g z
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [HamN.trigVec_ae (L := L) (N := N) S a] with z hz
    rw [hz]
    simp [mul_comm]
  rw [← h3]
  unfold HamN.trigVec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, HamN.coefN_eq]

/-- Box pairing of `wave` against a trigonometric polynomial: Fourier coefficients of `circleChi`. -/
theorem LLFPB5_E1B_box_trig_wave {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (S : Finset (Fin N → ℤ)) (a : (Fin N → ℤ) → ℂ) :
    (∫ x in LLFPB4_B5_box L N,
      conj (HamN.trigPoly (L := L) S a (intervalToCircleCoordinates L N x)) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ m ∈ S, conj (a m) * HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m :=
  LLFPB5_aux_E1B_box_trig_pairing L S a _ _
    (LLFPB4_wave_continuous_symmetric (N := N) _ _).1.measurable
    (LLFPB5_aux_E1B_circleChi_ae_wave L ε hε k hB)

/-- Box pairing of `boxGrad` against a trigonometric polynomial. -/
theorem LLFPB5_E1B_box_trig_boxGrad {N : ℕ} (L : ℝ) [Fact (0 < L)] (h : ℂ) (k : Fin N → ℝ)
    (S : Finset (Fin N → ℤ)) (a : (Fin N → ℤ) → ℂ) (p : Fin N) :
    (∫ x in LLFPB4_B5_box L N,
      conj (HamN.trigPoly (L := L) S a (intervalToCircleCoordinates L N x)) *
        LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ m ∈ S, conj (a m) * (HamN.fourierBasisN L N).repr (LLFPB5_E1B_gradL2 L h k p) m := by
  refine LLFPB5_aux_E1B_box_trig_pairing L S a _ _ (LLFPB5_aux_E1B_boxGrad_measurable h _ p) ?_
  unfold LLFPB5_E1B_gradL2
  exact MemLp.coeFn_toLp (LLFPB5_E1B_gradFun_memLp L h k p)
-- AUX-END E1Bridges_parseval

-- AUX-BEGIN E1Bridges_kinetic
/-- The trigonometric test function on `ℝ^N`, `φ = (Σ_{m∈S} c_m charN m) ∘ lift`. -/
def LLFPB5_E1B_trigMap (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (x : Fin N → ℝ) : ℂ :=
  HamN.trigPoly (L := L) S c (intervalToCircleCoordinates L N x)

/-- Its Fréchet derivative `Σ_{m∈S} c_m • Dφ_m x`. -/
def LLFPB5_E1B_trigMapD (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (x : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] ℂ :=
  ∑ m ∈ S, c m • LLFPB5_E1B_testMapD L m x

theorem LLFPB5_aux_E1B_trigMap_eq_sum (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (x : Fin N → ℝ) :
    LLFPB5_E1B_trigMap L S c x = ∑ m ∈ S, c m * LLFPB5_E1B_testMap L m x := rfl

theorem LLFPB5_aux_E1B_trigMap_continuous (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) : Continuous (LLFPB5_E1B_trigMap L S c) := by
  have : LLFPB5_E1B_trigMap L S c = fun x => ∑ m ∈ S, c m * LLFPB5_E1B_testMap L m x :=
    funext (LLFPB5_aux_E1B_trigMap_eq_sum L S c)
  rw [this]
  exact continuous_finsetSum _ fun m _ =>
    continuous_const.mul (LLFPB5_aux_E1B_testMap_continuous L m)

theorem LLFPB5_aux_E1B_trigMapD_continuous (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) : Continuous (LLFPB5_E1B_trigMapD L S c) := by
  unfold LLFPB5_E1B_trigMapD
  exact continuous_finsetSum _ fun m _ =>
    (LLFPB5_aux_E1B_testMapD_continuous L m).const_smul (c m)

theorem LLFPB5_aux_E1B_trigMap_hasFDerivAt (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (x : Fin N → ℝ) :
    HasFDerivAt (LLFPB5_E1B_trigMap L S c) (LLFPB5_E1B_trigMapD L S c x) x := by
  have : LLFPB5_E1B_trigMap L S c = fun x => ∑ m ∈ S, c m * LLFPB5_E1B_testMap L m x :=
    funext (LLFPB5_aux_E1B_trigMap_eq_sum L S c)
  rw [this]
  exact HasFDerivAt.fun_sum fun m _ => (LLFPB5_aux_E1B_testMap_hasFDerivAt L m x).const_mul (c m)

theorem LLFPB5_aux_E1B_trigMap_periodic (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (a : Fin N) (x : Fin N → ℝ) :
    LLFPB5_E1B_trigMap L S c (Function.update x a (-L / 2)) =
      LLFPB5_E1B_trigMap L S c (Function.update x a (L / 2)) := by
  rw [LLFPB5_aux_E1B_trigMap_eq_sum, LLFPB5_aux_E1B_trigMap_eq_sum]
  exact Finset.sum_congr rfl fun m _ => by rw [LLFPB5_aux_E1B_testMap_periodic]

/-- `Dφ(e_p)` is the trigonometric polynomial with coefficients `i k_{m_p} c_m` (cf. head 326). -/
theorem LLFPB5_aux_E1B_trigMapD_single (L : ℝ) [Fact (0 < L)] {N : ℕ} (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (p : Fin N) (x : Fin N → ℝ) :
    LLFPB5_E1B_trigMapD L S c x (Pi.single p 1) =
      LLFPB5_E1B_trigMap L S (fun m => Complex.I * (HamN.waveNumber L (m p) : ℂ) * c m) x := by
  unfold LLFPB5_E1B_trigMapD
  rw [sum_apply, LLFPB5_aux_E1B_trigMap_eq_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [smul_apply, LLFPB5_aux_E1B_testMapD_single, smul_eq_mul]
  ring

/-- The Parseval / kinetic identity for a finite trigonometric test: the weighted coefficient pairing
`Σ_m wt(m) conj(c_m) û_m` equals `Σ_p ∫_box conj(∂_p φ) ∂_p χ` (uses head 325 only through the coefficient identity). -/
theorem LLFPB5_E1B_kinetic_pairing {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k)
    (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    ∑ m ∈ S, (HamN.wtN L N m : ℂ) *
        (conj (c m) * HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m) =
      ∑ p : Fin N, ∫ x in LLFPB4_B5_box L N,
        conj (LLFPB5_E1B_trigMapD L S c x (Pi.single p 1)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have e : ∀ p : Fin N, (∫ x in LLFPB4_B5_box L N,
        conj (LLFPB5_E1B_trigMapD L S c x (Pi.single p 1)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ m ∈ S, conj (Complex.I * (HamN.waveNumber L (m p) : ℂ) * c m) *
        (Complex.I * (HamN.waveNumber L (m p) : ℂ) *
          HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m) := by
    intro p
    simp_rw [LLFPB5_aux_E1B_trigMapD_single]
    unfold LLFPB5_E1B_trigMap
    rw [LLFPB5_E1B_box_trig_boxGrad L _ k S _ p]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [LLFPB5_aux_E1B_repr_gradL2, LLFPB5_E1B_coeff_gradient_of_325 L ε hε k hB h325]
  simp_rw [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [HamN.wtN, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  linear_combination ((HamN.waveNumber L (m p) : ℂ) ^ 2 * conj (c m) *
    HamN.coefSec L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) m) * Complex.I_sq
-- AUX-END E1Bridges_kinetic

-- AUX-BEGIN E1Bridges_contact
theorem LLFPB5_aux_E1B_lift_update {N : ℕ} (L : ℝ) [Fact (0 < L)] (x : Fin N → ℝ) (a : Fin N)
    (t : ℝ) : intervalToCircleCoordinates L N (Function.update x a t) =
      Function.update (intervalToCircleCoordinates L N x) a (t : AddCircle L) := by
  funext i
  by_cases hi : i = a
  · subst hi; simp [intervalToCircleCoordinates]
  · simp [intervalToCircleCoordinates, hi]

theorem LLFPB5_aux_E1B_diagSubst_lift {N : ℕ} (L : ℝ) [Fact (0 < L)] (a b : Fin N)
    (x : Fin N → ℝ) :
    HamN.diagSubst a b (intervalToCircleCoordinates L N x) =
      intervalToCircleCoordinates L N (Function.update x b (x a)) := by
  rw [LLFPB5_aux_E1B_lift_update]
  rfl

theorem LLFPB5_aux_E1B_realDiag_mem_box {N : ℕ} (L : ℝ) (p : HamN.PairIdx N) (x : Fin N → ℝ)
    (hx : x ∈ LLFPB4_B5_box L N) : LLFPB4_B5_realDiag p x ∈ LLFPB4_B5_box L N := by
  intro j
  unfold LLFPB4_B5_realDiag
  by_cases hj : j = p.1.2
  · subst hj; rw [Function.update_self]; exact hx _
  · rw [Function.update_of_ne hj]; exact hx j

theorem LLFPB5_aux_E1B_diagSubst_continuous {N : ℕ} (L : ℝ) (a b : Fin N) :
    Continuous (HamN.diagSubst (L := L) a b) := by
  unfold HamN.diagSubst
  exact continuous_pi fun i => by
    by_cases hi : i = b
    · subst hi
      simp only [Function.update_self]
      exact continuous_apply a
    · simp only [Function.update_of_ne hi]
      exact continuous_apply i

/-- The contact (trace) pairing of a finite trigonometric test against `circleChi` is a diagonal box integral. -/
theorem LLFPB5_E1B_contact_pairing {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (hu : HamN.IsH1N L N (LLFPB4_circleChi L ε (fun j => (k j : ℂ))))
    (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) (w : HamN.SymSec L N)
    (hw : ∀ m, HamN.coefSec L N w m = if m ∈ S then c m else 0) (p : HamN.PairIdx N) :
    ∑' r : HamN.PairLat N p.1.2,
        conj (HamN.diagTraceN L N p w r) *
          HamN.diagTraceN L N p (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) r =
      ∫ x in LLFPB4_B5_box L N,
        conj (LLFPB5_E1B_trigMap L S c (LLFPB4_B5_realDiag p x)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_realDiag p x)
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  classical
  obtain ⟨F, hFc, hFb, hae⟩ := LLFPB5_aux_E1B_circleChi_lift L ε hε k hB
  obtain ⟨⟨a, b⟩, hlt⟩ := p
  have hab : a ≠ b := ne_of_lt hlt
  have htw : ∀ r : HamN.PairLat N b, HamN.diagTraceN L N ⟨(a, b), hlt⟩ w r =
      HamN.fibreSum a b S c r.1 := by
    intro r
    unfold HamN.diagTraceN
    simp_rw [hw]
    exact HamN.tsum_pairSplit_eq_fibreSum a b hab S c r
  have h330 := fun r : HamN.PairLat N b => LLFPB4_B5_classical_diagonal_coefficient L ⟨(a, b), hlt⟩
    (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) hu F hFc hae r
  have step1 : ∑' r : HamN.PairLat N b, conj (HamN.diagTraceN L N ⟨(a, b), hlt⟩ w r) *
        HamN.diagTraceN L N ⟨(a, b), hlt⟩ (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) r =
      ∑' r : HamN.PairLat N b, conj (HamN.fibreSum a b S c r.1) *
        ∫ x, conj (HamN.charN L N r.1 x) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    refine tsum_congr fun r => ?_
    rw [htw r, h330 r]
  set T' := S.image (HamN.mergeMode a b) with hT'
  have hzeroT : ∀ r : Fin N → ℤ, r ∉ T' → HamN.fibreSum a b S c r = 0 := by
    intro r hr
    unfold HamN.fibreSum
    have : (S.filter fun m => HamN.mergeMode a b m = r) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro m hm
      rw [Finset.mem_filter] at hm
      exact hr (by rw [hT', Finset.mem_image]; exact ⟨m, hm.1, hm.2⟩)
    rw [this, Finset.sum_empty]
  have step2 : ∑' r : HamN.PairLat N b, conj (HamN.fibreSum a b S c r.1) *
        ∫ x, conj (HamN.charN L N r.1 x) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∑ r ∈ T', conj (HamN.fibreSum a b S c r) *
        ∫ x, conj (HamN.charN L N r x) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    have hz : ∀ r : HamN.PairLat N b,
        r ∉ T'.subtype (fun r : Fin N → ℤ => r b = 0) →
        conj (HamN.fibreSum a b S c r.1) *
          ∫ x, conj (HamN.charN L N r.1 x) * F (HamN.diagSubst a b x)
            ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) = 0 := by
      intro r hr
      have hrU : r.1 ∉ T' := fun h => hr (Finset.mem_subtype.2 h)
      rw [hzeroT r.1 hrU]
      simp
    rw [tsum_eq_sum hz]
    exact Finset.sum_subtype_of_mem (s := T') (p := fun r : Fin N → ℤ => r b = 0)
      (fun r => conj (HamN.fibreSum a b S c r) *
        ∫ x, conj (HamN.charN L N r x) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))))
      (fun r hr => by
        obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hr
        exact HamN.mergeMode_b a b m)
  have hdc : Continuous (fun z : Fin N → AddCircle L => F (HamN.diagSubst a b z)) :=
    hFc.comp (LLFPB5_aux_E1B_diagSubst_continuous L a b)
  have step3 : ∑ r ∈ T', conj (HamN.fibreSum a b S c r) *
        ∫ x, conj (HamN.charN L N r x) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∫ x, conj (HamN.trigPoly (L := L) S c (HamN.diagSubst a b x)) * F (HamN.diagSubst a b x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
    have hint : ∀ r ∈ T', Integrable (fun x : Fin N → AddCircle L =>
        conj (HamN.fibreSum a b S c r) * (conj (HamN.charN L N r x) * F (HamN.diagSubst a b x)))
        (Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) := by
      intro r _
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      exact continuous_const.mul
        ((Complex.continuous_conj.comp (LLFPB5_aux_E1P4_charN_continuous L r)).mul hdc)
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [HamN.trigPoly_diagSubst a b hab S c x, HamN.trigPoly, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul]
    ring
  rw [show (∑' r : HamN.PairLat N (⟨(a, b), hlt⟩ : HamN.PairIdx N).1.2,
        conj (HamN.diagTraceN L N ⟨(a, b), hlt⟩ w r) *
          HamN.diagTraceN L N ⟨(a, b), hlt⟩ (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) r) = _ from
      step1.trans (step2.trans step3)]
  have hcont : Continuous (fun z : Fin N → AddCircle L =>
      conj (HamN.trigPoly (L := L) S c (HamN.diagSubst a b z)) * F (HamN.diagSubst a b z)) :=
    (Complex.continuous_conj.comp ((LLFPB5_aux_E1B_trigPoly_continuous L S c).comp
      (LLFPB5_aux_E1B_diagSubst_continuous L a b))).mul hdc
  rw [LLFPB5_aux_E1B_integral_circle_to_box L _ hcont.aestronglyMeasurable]
  refine setIntegral_congr_fun (LLFPB5_aux_E1B_box_measurable L N) fun x hx => ?_
  show conj (HamN.trigPoly (L := L) S c (HamN.diagSubst a b (intervalToCircleCoordinates L N x))) *
    F (HamN.diagSubst a b (intervalToCircleCoordinates L N x)) = _
  have hm : F (intervalToCircleCoordinates L N (Function.update x b (x a))) =
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Function.update x b (x a)) :=
    hFb _ (LLFPB5_aux_E1B_realDiag_mem_box L ⟨(a, b), hlt⟩ x hx)
  rw [LLFPB5_aux_E1B_diagSubst_lift, hm]
  rfl
-- AUX-END E1Bridges_contact

-- AUX-BEGIN E1Bridges_assembly
theorem LLFPB5_aux_E1B_inner_trigVec {N : ℕ} (L : ℝ) [Fact (0 < L)] (S : Finset (Fin N → ℤ))
    (a : (Fin N → ℤ) → ℂ) (g : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) :
    ⟪HamN.trigVec (L := L) S a, g⟫_ℂ =
      ∑ m ∈ S, conj (a m) * (HamN.fourierBasisN L N).repr g m := by
  unfold HamN.trigVec
  rw [sum_inner]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [inner_smul_left, HamN.coefN_eq]

theorem LLFPB5_aux_E1B_repr_trigVec {N : ℕ} (L : ℝ) [Fact (0 < L)] (S : Finset (Fin N → ℤ))
    (a : (Fin N → ℤ) → ℂ) (m : Fin N → ℤ) :
    (HamN.fourierBasisN L N).repr (HamN.trigVec (L := L) S a) m = if m ∈ S then a m else 0 := by
  classical
  rw [HamN.coefN_eq]
  unfold HamN.trigVec
  rw [inner_sum]
  simp only [inner_smul_right, HamN.inner_fourierVecN, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]

theorem LLFPB5_aux_E1B_charN_perm {N : ℕ} (L : ℝ) [Fact (0 < L)] (σ : Equiv.Perm (Fin N))
    (m : Fin N → ℤ) (z : Fin N → AddCircle L) :
    HamN.charN L N m (z ∘ σ) = HamN.charN L N (m ∘ σ.symm) z := by
  unfold HamN.charN
  refine Fintype.prod_equiv σ _ _ fun i => ?_
  simp

theorem LLFPB5_aux_E1B_trigMap_symm {N : ℕ} (L : ℝ) [Fact (0 < L)] (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (hS : ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ), m ∈ S → m ∘ σ ∈ S)
    (hc : ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ), c (m ∘ σ) = c m)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    LLFPB5_E1B_trigMap L S c (x ∘ σ) = LLFPB5_E1B_trigMap L S c x := by
  unfold LLFPB5_E1B_trigMap HamN.trigPoly
  have : intervalToCircleCoordinates L N (x ∘ σ) = (intervalToCircleCoordinates L N x) ∘ σ := rfl
  rw [this]
  simp_rw [LLFPB5_aux_E1B_charN_perm]
  refine Finset.sum_nbij' (fun m => m ∘ σ.symm) (fun m => m ∘ σ) ?_ ?_ ?_ ?_ ?_
  · intro m hm; exact hS σ.symm m hm
  · intro m hm; exact hS σ m hm
  · intro m _; funext i; simp
  · intro m _; funext i; simp
  · intro m _; rw [hc σ.symm m]

/-- The geometric second-order identity of head 335 for a symmetric box-periodic `C¹` test `φ`:
`Σ_p ∫_box conj(∂_pφ) ∂_pχ = E ∫_box conj φ χ - ε (2/L) Σ_q ∫_box conj φ(diag_q) χ(diag_q)`.
This is what heads 332, 333/334, 344, 348 (chamber Gauss-Green with flux) must deliver; it is the
only input of `LLFPB5_E1B_form_identity_trig` that is not proved here. -/
def LLFPB5_E1B_GeomIdentity {N : ℕ} (L ε : ℝ) (k : Fin N → ℝ) : Prop :=
  ∀ (φ : (Fin N → ℝ) → ℂ) (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ))
    (_ : Continuous φ) (_ : Continuous Dφ)
    (_ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (_ : ∀ (a : Fin N) (x : Fin N → ℝ), x ∈ LLFPB4_B5_box L N →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2)))
    (_ : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x),
    ∑ p : Fin N, ∫ x in LLFPB4_B5_box L N,
        conj (Dφ x (Pi.single p 1)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) =
      ((∑ a, k a ^ 2 : ℝ) : ℂ) *
        (∫ x in LLFPB4_B5_box L N, conj (φ x) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) -
      (ε : ℂ) * (((2 / L : ℝ) : ℂ) * ∑ q : HamN.PairIdx N,
        ∫ x in LLFPB4_B5_box L N, conj (φ (LLFPB4_B5_realDiag q x)) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB4_B5_realDiag q x)
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)))

/-- Form identity for a finite symmetric trigonometric test, from head 325 (kinetic coefficient identity)
and the geometric identity `LLFPB5_E1B_GeomIdentity`. -/
theorem LLFPB5_E1B_form_identity_trig {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k)
    (hgeom : LLFPB5_E1B_GeomIdentity L ε k)
    (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ)
    (hS : ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ), m ∈ S → m ∘ σ ∈ S)
    (hc : ∀ (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ), c (m ∘ σ) = c m)
    (w : HamN.SymSec L N)
    (hw : (w : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) = HamN.trigVec (L := L) S c) :
    HamN.formQN L N ε (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) w =
      ⟪w, ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_circleChi L ε (fun j => (k j : ℂ))⟫_ℂ := by
  set u := LLFPB4_circleChi L ε (fun j => (k j : ℂ)) with hu_def
  have hu : HamN.IsH1N L N u := LLFPB5_E1B_328_of_325 L ε hε k hB h325
  have hcoef : ∀ m, HamN.coefSec L N w m = if m ∈ S then c m else 0 := by
    intro m
    show (HamN.fourierBasisN L N).repr (w : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) m = _
    rw [hw, LLFPB5_aux_E1B_repr_trigVec]
  have hkin : ∑' m, (HamN.wtN L N m : ℂ) * (conj (HamN.coefSec L N w m) * HamN.coefSec L N u m) =
      ∑ m ∈ S, (HamN.wtN L N m : ℂ) * (conj (c m) * HamN.coefSec L N u m) := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [hcoef, if_pos hm]
    · intro m hm
      rw [hcoef, if_neg hm]
      simp
  have hcon := fun q : HamN.PairIdx N => LLFPB5_E1B_contact_pairing L ε hε k hB hu S c w hcoef q
  have hG := hgeom (LLFPB5_E1B_trigMap L S c) (LLFPB5_E1B_trigMapD L S c)
    (LLFPB5_aux_E1B_trigMap_continuous L S c) (LLFPB5_aux_E1B_trigMapD_continuous L S c)
    (LLFPB5_aux_E1B_trigMap_hasFDerivAt L S c)
    (fun a x _ => LLFPB5_aux_E1B_trigMap_periodic L S c a x)
    (fun σ x => LLFPB5_aux_E1B_trigMap_symm L S c hS hc σ x)
  have hI := LLFPB5_E1B_box_trig_wave L ε hε k hB S c
  have hRI : ⟪w, u⟫_ℂ = ∑ m ∈ S, conj (c m) * HamN.coefSec L N u m := by
    have : ⟪w, u⟫_ℂ = ⟪(w : ProductL2 (volume : Measure (AddCircle L)) (Fin N)),
        (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))⟫_ℂ := rfl
    rw [this, hw, LLFPB5_aux_E1B_inner_trigVec]
    rfl
  unfold HamN.formQN
  rw [hkin, LLFPB5_E1B_kinetic_pairing L ε hε k hB h325 S c]
  rw [Finset.sum_congr rfl (fun q _ => congrArg (fun t => ((2 * ε / L : ℝ) : ℂ) * t) (hcon q))]
  have hin : ⟪w, ((∑ a, k a ^ 2 : ℝ) : ℂ) • u⟫_ℂ = ((∑ a, k a ^ 2 : ℝ) : ℂ) * ⟪w, u⟫_ℂ :=
    inner_smul_right w u _
  rw [hG, hin, hRI]
  have hI' : (∫ x in LLFPB4_B5_box L N, conj (LLFPB5_E1B_trigMap L S c x) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ m ∈ S, conj (c m) * HamN.coefSec L N u m := hI
  rw [hI', ← Finset.mul_sum]
  push_cast
  ring
-- AUX-END E1Bridges_assembly

/-- Conditional consumer: head 335 (with `w` the Fourier truncation `truncN v n`, i.e. `LLFPB4_B5_truncSec L v n`)
from head 325 and the geometric identity. -/
theorem LLFPB5_E1B_335_of_325_geom {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k)
    (hgeom : LLFPB5_E1B_GeomIdentity L ε k)
    (v : HamN.SymSec L N) (n : ℕ) (w : HamN.SymSec L N)
    (hw : w = ⟨HamN.truncN v n, HamN.truncN_mem v n⟩) :
    HamN.formQN L N ε (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) w =
      ⟪w, ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_circleChi L ε (fun j => (k j : ℂ))⟫_ℂ := by
  have hvsym := (HamN.mem_symmetricSectorSpace_iff_coefN L N _).1 v.2
  refine LLFPB5_E1B_form_identity_trig L ε hε k hB h325 hgeom (HamN.boxN N n)
    (fun m => HamN.coefSec L N v m) (fun σ m hm => (HamN.mem_boxN_comp N n σ m).2 hm)
    (fun σ m => hvsym σ m) w ?_
  rw [hw]
  rfl

-- AUX-BEGIN E1Bridges_cells
theorem LLFPB5_aux_E1B_piCongrLeft_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ) :
    MeasurableEquiv.piCongrLeft (fun _ : Fin N => ℝ) σ y = y ∘ σ.symm := by
  funext j
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin N => ℝ) σ y (σ.symm j)
  simpa using this

theorem LLFPB5_aux_E1B_cell_subset_box {N : ℕ} (L : ℝ) (σ : Equiv.Perm (Fin N)) :
    LLFPB4_B5_chamberCell L σ ⊆ LLFPB4_B5_box L N := by
  intro x hx j
  have h := hx.2 (σ.symm j)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
  exact ⟨h.1.le, h.2.le⟩

/-- Chamber decomposition of a box integral: `∫_box f = Σ_σ ∫_Σ f(y ∘ σ⁻¹)`. -/
theorem LLFPB5_aux_E1B_cells {N : ℕ} (L : ℝ) (hL : 0 < L) (f : (Fin N → ℝ) → ℂ)
    (hf : IntegrableOn f (LLFPB4_B5_box L N) (Measure.pi fun _ : Fin N => (volume : Measure ℝ))) :
    (∫ x in LLFPB4_B5_box L N, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ σ : Equiv.Perm (Fin N), ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
        f (y ∘ σ.symm) ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  classical
  obtain ⟨hdisj, hmeas, hcover⟩ := LLFPB4_B5_chamber_partition (N := N) L hL
  have hcell : ∀ σ : Equiv.Perm (Fin N),
      (∫ x in LLFPB4_B5_chamberCell L σ, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
        ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
          f (y ∘ σ.symm) ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
    intro σ
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin N => (volume : Measure ℝ)) σ
    rw [← integral_indicator (hmeas σ), ← integral_indicator (LLFPB5_aux_E1P3_simplex_meas _ _ _)]
    rw [← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [LLFPB5_aux_E1B_piCongrLeft_apply]
    have heq : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
    have hiff : y ∘ σ.symm ∈ LLFPB4_B5_chamberCell L σ ↔
        y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N := by
      show (y ∘ σ.symm) ∘ σ ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N ↔ _
      rw [heq]
    by_cases hy : y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N
    · rw [Set.indicator_of_mem (hiff.2 hy), Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem (fun h => hy (hiff.1 h)), Set.indicator_of_notMem hy]
  have hsplit : (∫ x in LLFPB4_B5_box L N, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ σ : Equiv.Perm (Fin N), ∫ x in LLFPB4_B5_chamberCell L σ, f x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
    have hae : ∀ᵐ x ∂transferCoordinateMeasure L N,
        f x = ∑ σ : Equiv.Perm (Fin N), (LLFPB4_B5_chamberCell L σ).indicator f x := by
      filter_upwards [hcover] with x hx
      obtain ⟨σ, hσ, huniq⟩ := hx
      rw [Finset.sum_eq_single σ]
      · rw [Set.indicator_of_mem hσ]
      · intro τ _ hτ
        exact Set.indicator_of_notMem (fun h => hτ (huniq τ h)) _
      · exact fun h => absurd (Finset.mem_univ _) h
    have hb : (∫ x in LLFPB4_B5_box L N, f x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
        ∫ x, f x ∂(transferCoordinateMeasure L N) := by rw [LLFPB5_aux_E1B_tcm_eq]
    rw [hb, integral_congr_ae hae, integral_finsetSum]
    · refine Finset.sum_congr rfl fun σ _ => ?_
      rw [integral_indicator (hmeas σ), LLFPB5_aux_E1B_tcm_eq, Measure.restrict_restrict (hmeas σ),
        Set.inter_eq_left.2 (LLFPB5_aux_E1B_cell_subset_box L σ)]
    · intro σ _
      rw [LLFPB5_aux_E1B_tcm_eq]
      exact (hf.integrable).indicator (hmeas σ)
  rw [hsplit]
  exact Finset.sum_congr rfl fun σ _ => hcell σ
-- AUX-END E1Bridges_cells

-- AUX-BEGIN E1Bridges_cellreduce
theorem LLFPB5_aux_E1B_Dphi_perm {N : ℕ} (φ : (Fin N → ℝ) → ℂ)
    (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ)) (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) (p : Fin N) :
    Dφ x (Pi.single p 1) = Dφ (x ∘ σ) (Pi.single (σ.symm p) 1) := by
  let P : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) (σ i)
  have hP : ∀ y, P y = y ∘ σ := fun y => rfl
  have h1 : HasFDerivAt (fun y => φ (y ∘ σ)) ((Dφ (x ∘ σ)).comp P) x := by
    have := (hdφ (P x)).comp x P.hasFDerivAt
    simpa [Function.comp_def, hP] using this
  have h2 : (fun y => φ (y ∘ σ)) = φ := funext fun y => hsym σ y
  rw [h2] at h1
  have h3 := (hdφ x).unique h1
  rw [h3]
  show Dφ (x ∘ σ) (P (Pi.single p 1)) = _
  congr 1
  funext j
  rw [hP]
  simp only [Function.comp_apply, Pi.single_apply]
  by_cases hj : j = σ.symm p
  · subst hj; simp
  · have : σ j ≠ p := fun h => hj (by rw [← h]; simp)
    simp [hj, this]

theorem LLFPB5_aux_E1B_sort_cell {N : ℕ} (L : ℝ) (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ)
    (hy : y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N) :
    Tuple.sort (y ∘ σ.symm) = σ := by
  symm
  rw [Tuple.eq_sort_iff]
  have heq : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
  refine ⟨?_, fun i j hij hxy => ?_⟩
  · rw [heq]; exact hy.1.monotone
  · simp only [Function.comp_apply, Equiv.symm_apply_apply] at hxy
    exact absurd hxy (ne_of_lt (hy.1 hij))

theorem LLFPB5_aux_E1B_boxGrad_cell {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (y : Fin N → ℝ) (hy : y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N) (p : Fin N) :
    LLFPB4_B5_boxGrad h K p (y ∘ σ.symm) = LLFPB4_B5_dChi h K (σ.symm p) y := by
  unfold LLFPB4_B5_boxGrad
  have hs := LLFPB5_aux_E1B_sort_cell L σ y hy
  have heq : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
  rw [hs]
  unfold LLFPB4_sort
  rw [hs, heq]

theorem LLFPB5_aux_E1B_wave_cell {N : ℕ} (L : ℝ) (h : ℂ) (K : Fin N → ℂ) (σ : Equiv.Perm (Fin N))
    (y : Fin N → ℝ) (hy : y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) N) :
    LLFPB4_wave h K (y ∘ σ.symm) = LLFPB4_chi h K y := by
  unfold LLFPB4_wave LLFPB4_sort
  have hs := LLFPB5_aux_E1B_sort_cell L σ y hy
  have heq : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
  rw [hs, heq]

theorem LLFPB5_aux_E1B_wave_monotone {N : ℕ} (h : ℂ) (K : Fin N → ℂ) (x : Fin N → ℝ)
    (hx : Monotone x) : LLFPB4_wave h K x = LLFPB4_chi h K x := by
  unfold LLFPB4_wave LLFPB4_sort
  rw [Tuple.sort_eq_refl_iff_monotone.2 hx]
  rfl

theorem LLFPB5_aux_E1B_box_isCompact (L : ℝ) (N : ℕ) : IsCompact (LLFPB4_B5_box L N) := by
  rw [LLFPB5_aux_E1B_box_eq]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem LLFPB5_aux_E1B_integrableOn_cont {N : ℕ} (L : ℝ) (f : (Fin N → ℝ) → ℂ) (hf : Continuous f) :
    IntegrableOn f (LLFPB4_B5_box L N) (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) :=
  hf.continuousOn.integrableOn_compact (LLFPB5_aux_E1B_box_isCompact L N)

theorem LLFPB5_aux_E1B_integrableOn_Psi {N : ℕ} (L : ℝ) (h : ℂ) (k : Fin N → ℝ) (p : Fin N)
    (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ)) (hDφ : Continuous Dφ) :
    IntegrableOn (fun x => conj (Dφ x (Pi.single p 1)) *
      LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x) (LLFPB4_B5_box L N)
      (Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have hc : Continuous fun x => Dφ x (Pi.single p 1) :=
    (ContinuousLinearMap.apply ℝ ℂ (Pi.single p (1 : ℝ) : Fin N → ℝ)).continuous.comp hDφ
  obtain ⟨B, hB⟩ := (LLFPB5_aux_E1B_box_isCompact L N).exists_bound_of_continuousOn
    (Complex.continuous_conj.comp hc).continuousOn
  obtain ⟨C, hC⟩ := LLFPB5_aux_E1B_boxGrad_bound h k p
  refine Measure.integrableOn_of_bounded (M := B * C) ?_ ?_ ?_
  · exact (LLFPB5_aux_E1B_box_isCompact L N).measure_lt_top.ne
  · exact ((Complex.continuous_conj.comp hc).measurable.mul
      (LLFPB5_aux_E1B_boxGrad_measurable h _ p)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (LLFPB5_aux_E1B_box_measurable L N)] with x hx
    rw [norm_mul]
    exact mul_le_mul (hB x hx) (hC x) (norm_nonneg _) ((norm_nonneg _).trans (hB x hx))

/-- Kinetic integrand on the box = `|S_N|` times the sorted-simplex integrand. -/
theorem LLFPB5_aux_E1B_kinetic_cells {N : ℕ} (L : ℝ) (hL : 0 < L) (h : ℂ) (k : Fin N → ℝ)
    (φ : (Fin N → ℝ) → ℂ) (Dφ : (Fin N → ℝ) → ((Fin N → ℝ) →L[ℝ] ℂ)) (hDφ : Continuous Dφ)
    (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), φ (x ∘ σ) = φ x) :
    ∑ p : Fin N, ∫ x in LLFPB4_B5_box L N,
        conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℂ) *
        ∑ q : Fin N, ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
          conj (Dφ y (Pi.single q 1)) * LLFPB4_B5_dChi h (fun j => (k j : ℂ)) q y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  have step : ∀ p : Fin N, (∫ x in LLFPB4_B5_box L N,
        conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ σ : Equiv.Perm (Fin N), ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
        conj (Dφ y (Pi.single (σ.symm p) 1)) *
          LLFPB4_B5_dChi h (fun j => (k j : ℂ)) (σ.symm p) y
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
    intro p
    rw [LLFPB5_aux_E1B_cells L hL _ (LLFPB5_aux_E1B_integrableOn_Psi L h k p Dφ hDφ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    refine setIntegral_congr_fun (LLFPB5_aux_E1P3_simplex_meas _ _ _) fun y hy => ?_
    show conj (Dφ (y ∘ σ.symm) (Pi.single p 1)) *
      LLFPB4_B5_boxGrad h (fun j => (k j : ℂ)) p (y ∘ σ.symm) = _
    rw [LLFPB5_aux_E1B_boxGrad_cell L h _ σ y hy,
      LLFPB5_aux_E1B_Dphi_perm φ Dφ hdφ hsym σ (y ∘ σ.symm) p]
    have heq : (y ∘ σ.symm) ∘ σ = y := by funext i; simp
    rw [heq]
  simp_rw [step]
  rw [Finset.sum_comm]
  have : ∀ σ : Equiv.Perm (Fin N), ∑ p : Fin N, (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
        conj (Dφ y (Pi.single (σ.symm p) 1)) *
          LLFPB4_B5_dChi h (fun j => (k j : ℂ)) (σ.symm p) y
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∑ q : Fin N, ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
          conj (Dφ y (Pi.single q 1)) * LLFPB4_B5_dChi h (fun j => (k j : ℂ)) q y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
    intro σ
    exact Equiv.sum_comp σ.symm (fun q => ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N,
          conj (Dφ y (Pi.single q 1)) * LLFPB4_B5_dChi h (fun j => (k j : ℂ)) q y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)))
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Symmetric continuous integrand on the box = `|S_N|` times its sorted-simplex integral. -/
theorem LLFPB5_aux_E1B_potential_cells {N : ℕ} (L : ℝ) (hL : 0 < L) (G : (Fin N → ℝ) → ℂ)
    (hG : Continuous G) (hsym : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), G (x ∘ σ) = G x) :
    (∫ x in LLFPB4_B5_box L N, G x ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℂ) *
        ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N, G y
          ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) := by
  rw [LLFPB5_aux_E1B_cells L hL G (LLFPB5_aux_E1B_integrableOn_cont L G hG)]
  have : ∀ σ : Equiv.Perm (Fin N), (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N, G (y ∘ σ.symm)
      ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ))) =
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) N, G y
        ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ)) :=
    fun σ => by simp_rw [hsym σ.symm]
  simp_rw [this]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
-- AUX-END E1Bridges_cellreduce

-- AUX-BEGIN E1Bridges_flux
theorem LLFPB5_aux_E1B_insert_continuous {n : ℕ} (p : Fin (n + 1)) :
    Continuous (fun yt : (Fin n → ℝ) × ℝ => LLFPB4_B5_insert p yt.1 yt.2) := by
  refine continuous_pi fun j => ?_
  unfold LLFPB4_B5_insert
  by_cases h : j.val < p.val
  · simp only [h, dif_pos]
    fun_prop
  · by_cases h' : j.val = p.val
    · simp only [dif_neg h, dif_pos h']
      fun_prop
    · simp only [dif_neg h, dif_neg h']
      fun_prop

theorem LLFPB5_aux_E1B_sliceHi_continuous {n : ℕ} (β : ℝ) (p : Fin (n + 1)) :
    Continuous (LLFPB4_B5_sliceHi β p : (Fin n → ℝ) → ℝ) := by
  unfold LLFPB4_B5_sliceHi
  by_cases h : p.val = n
  · simp only [h, dif_pos]; exact continuous_const
  · simp only [h, dif_neg, not_false_eq_true]; fun_prop

theorem LLFPB5_aux_E1B_sliceLo_continuous {n : ℕ} (α : ℝ) (p : Fin (n + 1)) :
    Continuous (LLFPB4_B5_sliceLo α p : (Fin n → ℝ) → ℝ) := by
  unfold LLFPB4_B5_sliceLo
  by_cases h : p.val = 0
  · simp only [h, dif_pos]; exact continuous_const
  · simp only [h, dif_neg, not_false_eq_true]; fun_prop

theorem LLFPB5_aux_E1B_insertHi_continuous {n : ℕ} (β : ℝ) (p : Fin (n + 1)) :
    Continuous (fun y : Fin n → ℝ => LLFPB4_B5_insert p y (LLFPB4_B5_sliceHi β p y)) :=
  (LLFPB5_aux_E1B_insert_continuous p).comp
    (continuous_id.prodMk (LLFPB5_aux_E1B_sliceHi_continuous β p))

theorem LLFPB5_aux_E1B_insertLo_continuous {n : ℕ} (α : ℝ) (p : Fin (n + 1)) :
    Continuous (fun y : Fin n → ℝ => LLFPB4_B5_insert p y (LLFPB4_B5_sliceLo α p y)) :=
  (LLFPB5_aux_E1B_insert_continuous p).comp
    (continuous_id.prodMk (LLFPB5_aux_E1B_sliceLo_continuous α p))

theorem LLFPB5_aux_E1B_simplex_subset_box (L : ℝ) (N : ℕ) :
    LLFPB4_B5_simplex (-L / 2) (L / 2) N ⊆ LLFPB4_B5_box L N :=
  fun _ hx j => ⟨(hx.2 j).1.le, (hx.2 j).2.le⟩

theorem LLFPB5_aux_E1B_integrableOn_simplex {n : ℕ} (L : ℝ) (g : (Fin n → ℝ) → ℂ)
    (hg : Continuous g) :
    IntegrableOn g (LLFPB4_B5_simplex (-L / 2) (L / 2) n)
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
  (LLFPB5_aux_E1B_integrableOn_cont L g hg).mono_set (LLFPB5_aux_E1B_simplex_subset_box L n)

/-- Splitting the simplex flux into inner (collision) faces and the two outer faces. -/
theorem LLFPB5_aux_E1B_flux_decomp (n : ℕ) (L : ℝ) (φ : (Fin (n + 1) → ℝ) → ℂ)
    (hφ : Continuous φ) (V : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℂ) (hV : ∀ p, Continuous (V p)) :
    LLFPB4_B5_simplexFlux n (-L / 2) (L / 2) φ V =
      ∑ p : Fin n,
        ((∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y))) *
            V p.castSucc (LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
        (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y))) *
            V p.succ (LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)))) +
      ((∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert (Fin.last n) y (LLFPB4_B5_sliceHi (L / 2) (Fin.last n) y))) *
            V (Fin.last n) (LLFPB4_B5_insert (Fin.last n) y
              (LLFPB4_B5_sliceHi (L / 2) (Fin.last n) y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
        (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert 0 y (LLFPB4_B5_sliceLo (-L / 2) 0 y))) *
            V 0 (LLFPB4_B5_insert 0 y (LLFPB4_B5_sliceLo (-L / 2) 0 y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)))) := by
  have hint : ∀ (q : Fin (n + 1)) (t : (Fin n → ℝ) → ℝ), Continuous (fun y => LLFPB4_B5_insert q y (t y)) →
      IntegrableOn (fun y => conj (φ (LLFPB4_B5_insert q y (t y))) *
        V q (LLFPB4_B5_insert q y (t y))) (LLFPB4_B5_simplex (-L / 2) (L / 2) n)
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    intro q t ht
    exact LLFPB5_aux_E1B_integrableOn_simplex L _
      ((Complex.continuous_conj.comp (hφ.comp ht)).mul ((hV q).comp ht))
  unfold LLFPB4_B5_simplexFlux
  have hsub : ∀ q : Fin (n + 1),
      (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        (conj (φ (LLFPB4_B5_insert q y (LLFPB4_B5_sliceHi (L / 2) q y))) *
          V q (LLFPB4_B5_insert q y (LLFPB4_B5_sliceHi (L / 2) q y)) -
        conj (φ (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y))) *
          V q (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y)))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) =
      (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB4_B5_insert q y (LLFPB4_B5_sliceHi (L / 2) q y))) *
          V q (LLFPB4_B5_insert q y (LLFPB4_B5_sliceHi (L / 2) q y))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
      (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y))) *
          V q (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) :=
    fun q => integral_sub (hint q _ (LLFPB5_aux_E1B_insertHi_continuous _ q))
      (hint q _ (LLFPB5_aux_E1B_insertLo_continuous _ q))
  simp_rw [hsub]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := n)
    (f := fun q => ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y))) *
          V q (LLFPB4_B5_insert q y (LLFPB4_B5_sliceLo (-L / 2) q y))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)))]
  rw [Finset.sum_sub_distrib]
  ring
-- AUX-END E1Bridges_flux

-- AUX-BEGIN E1Bridges_outer
theorem LLFPB5_aux_E1B_insert_zero {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert (0 : Fin (n + 1)) y t = Fin.cons t y := by
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [LLFPB4_B5_insert]
  · simp [LLFPB4_B5_insert]

theorem LLFPB5_aux_E1B_insert_last {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    LLFPB4_B5_insert (Fin.last n) y t = Fin.snoc y t := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [LLFPB4_B5_insert]
  · simp [LLFPB4_B5_insert]

theorem LLFPB5_aux_E1B_insert_cycle {n : ℕ} (y : Fin n → ℝ) (t : ℝ) :
    (LLFPB4_B5_insert (0 : Fin (n + 1)) y t) ∘ (LLFPB4_B5_cycle n) =
      LLFPB4_B5_insert (Fin.last n) y t := by
  rw [LLFPB5_aux_E1B_insert_zero, LLFPB5_aux_E1B_insert_last]
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp [LLFPB5_aux_E1P1_cycle_last]
  · simp [LLFPB5_aux_E1P1_cycle_castSucc]

theorem LLFPB5_aux_E1B_cons_monotone {n : ℕ} (a : ℝ) (y : Fin n → ℝ) (hy : Monotone y)
    (ha : ∀ i, a ≤ y i) : Monotone (Fin.cons a y : Fin (n + 1) → ℝ) := by
  intro i j hij
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact le_refl _
    | succ j' => simpa using ha j'
  | succ i' =>
    induction j using Fin.cases with
    | zero => exact absurd (Fin.le_zero_iff.1 hij) (Fin.succ_ne_zero _)
    | succ j' => simpa using hy (Fin.succ_le_succ_iff.1 hij)

theorem LLFPB5_aux_E1B_snoc_strictMono {n : ℕ} (b : ℝ) (y : Fin n → ℝ) (hy : StrictMono y)
    (hb : ∀ i, y i < b) : StrictMono (Fin.snoc y b : Fin (n + 1) → ℝ) := by
  intro i j hij
  revert hij
  refine Fin.lastCases ?_ (fun i' => ?_) i
  · intro hij
    exact absurd hij (not_lt.2 (Fin.le_last j))
  · refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro _
      simpa using hb i'
    · intro hij
      simpa using hy (Fin.castSucc_lt_castSucc_iff.1 hij)

/-- Outer faces: the two outer flux integrands agree pointwise on the open simplex. -/
theorem LLFPB5_aux_E1B_outer_pointwise (n : ℕ) (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (φ : (Fin (n + 1) → ℝ) → ℂ)
    (hperiod : ∀ (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ), x ∈ LLFPB4_B5_box L (n + 1) →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2)))
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ), φ (x ∘ σ) = φ x)
    (y : Fin n → ℝ) (hy : y ∈ LLFPB4_B5_simplex (-L / 2) (L / 2) n) :
    conj (φ (LLFPB4_B5_insert (Fin.last n) y (L / 2))) *
        LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Fin.last n)
          (LLFPB4_B5_insert (Fin.last n) y (L / 2)) =
      conj (φ (LLFPB4_B5_insert 0 y (-L / 2))) *
        LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) 0
          (LLFPB4_B5_insert 0 y (-L / 2)) := by
  obtain ⟨hmono, hbd⟩ := hy
  have hinj : Function.Injective y := hmono.injective
  set x0 := LLFPB4_B5_insert (0 : Fin (n + 1)) y 0 with hx0
  have hbox : x0 ∈ LLFPB4_B5_box L (n + 1) := by
    intro j
    by_cases hj : j = 0
    · rw [hj, hx0, LLFPB5_aux_E1P3_insert_self]
      constructor <;> linarith
    · obtain ⟨i, hi⟩ := LLFPB5_aux_E1P3_insert_mem (0 : Fin (n + 1)) y 0 j hj
      rw [hx0, hi]
      exact ⟨(hbd i).1.le, (hbd i).2.le⟩
  have hxL : LLFPB4_B5_insert (0 : Fin (n + 1)) y (-L / 2) = Function.update x0 0 (-L / 2) :=
    LLFPB5_aux_E1P3_insert_update _ _ _
  have hxR : LLFPB4_B5_insert (0 : Fin (n + 1)) y (L / 2) = Function.update x0 0 (L / 2) :=
    LLFPB5_aux_E1P3_insert_update _ _ _
  -- the φ part
  have hφ : φ (LLFPB4_B5_insert (Fin.last n) y (L / 2)) = φ (LLFPB4_B5_insert 0 y (-L / 2)) := by
    rw [hxL, hperiod 0 x0 hbox, ← hxR, ← LLFPB5_aux_E1B_insert_cycle y (L / 2)]
    exact hsym _ _
  -- the V part, via head 316
  have hx : ∀ j, j ≠ 0 → -L / 2 < x0 j ∧ x0 j < L / 2 := by
    intro j hj
    obtain ⟨i, hi⟩ := LLFPB5_aux_E1P3_insert_mem (0 : Fin (n + 1)) y 0 j hj
    rw [hx0, hi]
    exact hbd i
  have hd : ∀ i j, i ≠ 0 → j ≠ 0 → x0 i = x0 j → i = j :=
    fun i j hi hj h => LLFPB5_aux_E1P3_insert_inj 0 y 0 hinj i j hi hj h
  have h316 := LLFPB4_B5_sorted_box_face_gradients n L ε hL hε k hB 0 0 x0 hx hd
  rw [← hxL, ← hxR] at h316
  have hLmono : Monotone (LLFPB4_B5_insert (0 : Fin (n + 1)) y (-L / 2)) := by
    rw [LLFPB5_aux_E1B_insert_zero]
    exact LLFPB5_aux_E1B_cons_monotone _ y hmono.monotone (fun i => (hbd i).1.le)
  have hRmono : StrictMono (LLFPB4_B5_insert (Fin.last n) y (L / 2)) := by
    rw [LLFPB5_aux_E1B_insert_last]
    exact LLFPB5_aux_E1B_snoc_strictMono _ y hmono (fun i => (hbd i).2)
  have hLsort : Tuple.sort (LLFPB4_B5_insert (0 : Fin (n + 1)) y (-L / 2)) = Equiv.refl _ :=
    Tuple.sort_eq_refl_iff_monotone.2 hLmono
  have hRsort : Tuple.sort (LLFPB4_B5_insert (0 : Fin (n + 1)) y (L / 2)) = LLFPB4_B5_cycle n := by
    symm
    rw [Tuple.eq_sort_iff, LLFPB5_aux_E1B_insert_cycle]
    refine ⟨hRmono.monotone, fun i j hij hxy => ?_⟩
    have hc := fun i => congrFun (LLFPB5_aux_E1B_insert_cycle y (L / 2)) i
    simp only [Function.comp_apply] at hc
    rw [hc, hc] at hxy
    exact absurd hxy (ne_of_lt (hRmono hij))
  have hcyc0 : (LLFPB4_B5_cycle n).symm 0 = Fin.last n := by
    rw [Equiv.symm_apply_eq]
    exact (LLFPB5_aux_E1P1_cycle_last n).symm
  have hV : LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Fin.last n)
        (LLFPB4_B5_insert (Fin.last n) y (L / 2)) =
      LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) 0
        (LLFPB4_B5_insert 0 y (-L / 2)) := by
    unfold LLFPB4_B5_boxGrad LLFPB4_sort at h316
    rw [hLsort, hRsort, hcyc0, LLFPB5_aux_E1B_insert_cycle] at h316
    simpa using h316.symm
  rw [hφ, hV]
-- AUX-END E1Bridges_outer

-- AUX-BEGIN E1Bridges_inner
/-- Hypothesis type: head B4-0012-332 (chamber second IBP with flux), all arguments quantified. -/
def LLFPB5_E1B_H332 : Prop :=
  ∀ (n : ℕ) (α β : ℝ) (_ : α < β) (h : ℂ) (K : Fin (n + 1) → ℂ)
    (φ : (Fin (n + 1) → ℝ) → ℂ)
    (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (_ : Continuous φ) (_ : Continuous Dφ)
    (_ : ∀ x, HasFDerivAt φ (Dφ x) x),
    (∑ p : Fin (n + 1), ∫ x in LLFPB4_B5_simplex α β (n + 1),
      conj (Dφ x (Pi.single p 1)) * LLFPB4_B5_dChi h K p x
      ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    (∑ a, K a ^ 2) *
      (∫ x in LLFPB4_B5_simplex α β (n + 1), conj (φ x) * LLFPB4_chi h K x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) +
    LLFPB4_B5_simplexFlux n α β φ (LLFPB4_B5_dChi h K)

/-- The duplicated-coordinate chart `y ↦ (y_0,…,y_p,y_p,…,y_{n-1})` of the `p,p+1` collision face. -/
def LLFPB5_E1B_dup {n : ℕ} (p : Fin n) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  LLFPB4_B5_insert p.castSucc y (y p)

theorem LLFPB5_aux_E1B_dup_continuous {n : ℕ} (p : Fin n) :
    Continuous (LLFPB5_E1B_dup p : (Fin n → ℝ) → Fin (n + 1) → ℝ) :=
  (LLFPB5_aux_E1B_insert_continuous p.castSucc).comp
    (continuous_id.prodMk (continuous_apply p))

theorem LLFPB5_aux_E1B_inner_inserts {n : ℕ} (p : Fin n) (L : ℝ) (y : Fin n → ℝ) :
    LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y) = LLFPB5_E1B_dup p y ∧
    LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y) = LLFPB5_E1B_dup p y := by
  have hHi : LLFPB4_B5_sliceHi (L / 2) p.castSucc y = y p := by
    unfold LLFPB4_B5_sliceHi
    rw [dif_neg (by simp [Fin.val_castSucc]; omega)]
    rfl
  have hLo : LLFPB4_B5_sliceLo (-L / 2) p.succ y = y p := by
    unfold LLFPB4_B5_sliceLo
    rw [dif_neg (by simp)]
    rfl
  refine ⟨by rw [hHi]; rfl, ?_⟩
  rw [hLo]
  funext j
  unfold LLFPB5_E1B_dup LLFPB4_B5_insert
  simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases h1 : j.val < p.val + 1
  · by_cases h2 : j.val < p.val
    · simp [h1, h2]
    · have : j.val = p.val := by omega
      simp [h1, h2, this]
  · have h2 : ¬ j.val < p.val := by omega
    have h3 : j.val ≠ p.val := by omega
    have h4 : j.val ≠ p.val + 1 ∨ j.val = p.val + 1 := by omega
    simp only [h1, h2, h3, dif_neg, not_false_eq_true]
    rcases h4 with h4 | h4
    · simp [h4]
    · simp [h4]

/-- Inner (collision) faces: the two adjacent face integrals combine to `-ε ∫ conj φ χ` on the face. -/
theorem LLFPB5_aux_E1B_inner_face (n : ℕ) (L ε : ℝ) (k : Fin (n + 1) → ℝ)
    (φ : (Fin (n + 1) → ℝ) → ℂ) (hφ : Continuous φ) (p : Fin n) :
    ((∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y))) *
          LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p.castSucc
            (LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
      (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y))) *
          LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p.succ
            (LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y))
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)))) =
      -(ε : ℂ) * ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
        conj (φ (LLFPB5_E1B_dup p y)) *
          LLFPB4_chi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB5_E1B_dup p y)
        ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
  have hins : ∀ y, LLFPB4_B5_insert p.castSucc y (LLFPB4_B5_sliceHi (L / 2) p.castSucc y) =
      LLFPB5_E1B_dup p y := fun y => (LLFPB5_aux_E1B_inner_inserts p L y).1
  have hins' : ∀ y, LLFPB4_B5_insert p.succ y (LLFPB4_B5_sliceLo (-L / 2) p.succ y) =
      LLFPB5_E1B_dup p y := fun y => (LLFPB5_aux_E1B_inner_inserts p L y).2
  simp_rw [hins, hins']
  have hint : ∀ q : Fin (n + 1), IntegrableOn (fun y : Fin n → ℝ =>
      conj (φ (LLFPB5_E1B_dup p y)) *
        LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) q (LLFPB5_E1B_dup p y))
      (LLFPB4_B5_simplex (-L / 2) (L / 2) n) (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) :=
    fun q => LLFPB5_aux_E1B_integrableOn_simplex L _
      ((Complex.continuous_conj.comp (hφ.comp (LLFPB5_aux_E1B_dup_continuous p))).mul
        ((LLFPB5_aux_E1B_dChi_continuous _ _ q).comp (LLFPB5_aux_E1B_dup_continuous p)))
  rw [← integral_sub (hint _) (hint _), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have hp : p.castSucc.val + 1 < n + 1 := by simp [Fin.val_castSucc]
  have hx : LLFPB5_E1B_dup p y p.castSucc = LLFPB5_E1B_dup p y ⟨p.castSucc.val + 1, hp⟩ := by
    unfold LLFPB5_E1B_dup LLFPB4_B5_insert
    simp
  have h312 := LLFPB4_B5_contact_face ε (fun j => (k j : ℂ)) p.castSucc hp (LLFPB5_E1B_dup p y) hx
  have hs : (⟨p.castSucc.val + 1, hp⟩ : Fin (n + 1)) = p.succ := Fin.ext (by simp)
  rw [hs] at h312
  simp only
  linear_combination (-(conj (φ (LLFPB5_E1B_dup p y)))) * h312
-- AUX-END E1Bridges_inner

-- AUX-BEGIN E1Bridges_geomsucc
/-- The geometric identity for `N = n + 1`, with the collision-face term in sorted-simplex form. -/
theorem LLFPB5_aux_E1B_geom_succ (h332 : LLFPB5_E1B_H332) (n : ℕ) (L : ℝ) (hL : 0 < L)
    (ε : ℝ) (hε : 0 < ε) (k : Fin (n + 1) → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (φ : (Fin (n + 1) → ℝ) → ℂ) (Dφ : (Fin (n + 1) → ℝ) → ((Fin (n + 1) → ℝ) →L[ℝ] ℂ))
    (hφ : Continuous φ) (hDφ : Continuous Dφ) (hdφ : ∀ x, HasFDerivAt φ (Dφ x) x)
    (hperiod : ∀ (a : Fin (n + 1)) (x : Fin (n + 1) → ℝ), x ∈ LLFPB4_B5_box L (n + 1) →
      φ (Function.update x a (-L / 2)) = φ (Function.update x a (L / 2)))
    (hsym : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ), φ (x ∘ σ) = φ x) :
    ∑ p : Fin (n + 1), ∫ x in LLFPB4_B5_box L (n + 1),
        conj (Dφ x (Pi.single p 1)) *
          LLFPB4_B5_boxGrad (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) p x
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) =
      ((∑ a, k a ^ 2 : ℝ) : ℂ) *
        (∫ x in LLFPB4_B5_box L (n + 1), conj (φ x) *
          LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x
          ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) -
      (ε : ℂ) * ((Fintype.card (Equiv.Perm (Fin (n + 1))) : ℂ) *
        ∑ p : Fin n, ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB5_E1B_dup p y)) *
            LLFPB4_chi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB5_E1B_dup p y)
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) := by
  rw [LLFPB5_aux_E1B_kinetic_cells L hL _ k φ Dφ hDφ hdφ hsym]
  have h := h332 n (-L / 2) (L / 2) (by linarith) (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ))
    φ Dφ hφ hDφ hdφ
  rw [h, LLFPB5_aux_E1B_flux_decomp n L φ hφ _
    (fun p => LLFPB5_aux_E1B_dChi_continuous _ _ p)]
  have hout : ((∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert (Fin.last n) y (LLFPB4_B5_sliceHi (L / 2) (Fin.last n) y))) *
            LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (Fin.last n)
              (LLFPB4_B5_insert (Fin.last n) y (LLFPB4_B5_sliceHi (L / 2) (Fin.last n) y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ))) -
        (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) n,
          conj (φ (LLFPB4_B5_insert 0 y (LLFPB4_B5_sliceLo (-L / 2) 0 y))) *
            LLFPB4_B5_dChi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) 0
              (LLFPB4_B5_insert 0 y (LLFPB4_B5_sliceLo (-L / 2) 0 y))
          ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)))) = 0 := by
    rw [sub_eq_zero]
    have e1 : ∀ y : Fin n → ℝ, LLFPB4_B5_sliceHi (L / 2) (Fin.last n) y = L / 2 := fun y => by
      simp [LLFPB4_B5_sliceHi]
    have e2 : ∀ y : Fin n → ℝ, LLFPB4_B5_sliceLo (-L / 2) (0 : Fin (n + 1)) y = -L / 2 :=
      fun y => by simp [LLFPB4_B5_sliceLo]
    simp_rw [e1, e2]
    exact setIntegral_congr_fun (LLFPB5_aux_E1P3_simplex_meas _ _ _) fun y hy =>
      LLFPB5_aux_E1B_outer_pointwise n L ε hL hε k hB φ hperiod hsym y hy
  rw [hout, add_zero]
  simp_rw [LLFPB5_aux_E1B_inner_face n L ε k φ hφ]
  -- the potential term
  have hGc : Continuous (fun x : Fin (n + 1) → ℝ => conj (φ x) *
      LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x) :=
    (Complex.continuous_conj.comp hφ).mul
      (LLFPB4_wave_continuous_symmetric (N := n + 1) _ _).1
  have hGs : ∀ (σ : Equiv.Perm (Fin (n + 1))) (x : Fin (n + 1) → ℝ),
      conj (φ (x ∘ σ)) * LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (x ∘ σ) =
      conj (φ x) * LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x := by
    intro σ x
    rw [hsym σ x]
    congr 1
    exact (LLFPB4_wave_continuous_symmetric (N := n + 1) _ _).2 σ x
  have hpot := LLFPB5_aux_E1B_potential_cells L hL _ hGc hGs
  have hSig : (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1), conj (φ y) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) y
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1), conj (φ y) *
        LLFPB4_chi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) y
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ)) :=
    setIntegral_congr_fun (LLFPB5_aux_E1P3_simplex_meas _ _ _) fun y hy => by
      rw [LLFPB5_aux_E1B_wave_monotone (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) y
        hy.1.monotone]
  rw [hpot, hSig, ← Finset.mul_sum]
  push_cast
  ring
-- AUX-END E1Bridges_geomsucc

-- AUX-BEGIN E1Bridges_geom
/-- Hypothesis type: head B4-0012-348 (internal-face integral partition), all arguments quantified. -/
def LLFPB5_E1B_H348 : Prop :=
  ∀ (n : ℕ) (L : ℝ) (_ : 0 < L) (G : (Fin (n + 2) → ℝ) → ℂ) (_ : Continuous G),
    (∑ σ : Equiv.Perm (Fin (n + 2)), ∑ p : Fin (n + 1),
      ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n + 1),
        G (LLFPB4_B5_physicalFace n σ p y)
        ∂(Measure.pi fun _ : Fin (n + 1) => (volume : Measure ℝ))) =
    ((2 / L : ℝ) : ℂ) *
      ∑ q : HamN.PairIdx (n + 2),
        ∫ x, G (LLFPB4_B5_realDiag q x) ∂transferCoordinateMeasure L (n + 2)

theorem LLFPB5_aux_E1B_dup_monotone {n : ℕ} (p : Fin n) (y : Fin n → ℝ) (hy : Monotone y) :
    Monotone (LLFPB5_E1B_dup p y) := by
  let f : Fin (n + 1) → Fin n := fun j =>
    ⟨if j.val ≤ p.val then j.val else j.val - 1, by
      have := p.isLt; have := j.isLt; split_ifs <;> omega⟩
  have hf : Monotone f := by
    intro i j hij
    rw [Fin.le_def] at hij ⊢
    simp only [f]
    split_ifs <;> omega
  have : LLFPB5_E1B_dup p y = y ∘ f := by
    funext j
    simp only [LLFPB5_E1B_dup, LLFPB4_B5_insert, Function.comp_apply, f, Fin.val_castSucc]
    by_cases h1 : j.val < p.val
    · simp [h1, show j.val ≤ p.val by omega]
    · by_cases h2 : j.val = p.val
      · have : j.val ≤ p.val := by omega
        simp [h1, h2]
      · have : ¬ j.val ≤ p.val := by omega
        simp [h1, h2, this]
  rw [this]
  exact hy.comp hf

theorem LLFPB5_aux_E1B_physicalFace_eq {n : ℕ} (σ : Equiv.Perm (Fin (n + 2))) (p : Fin (n + 1))
    (y : Fin (n + 1) → ℝ) :
    LLFPB4_B5_physicalFace n σ p y = LLFPB5_E1B_dup p y ∘ σ.symm := rfl

/-- The geometric identity from heads 332 and 348 (and the proved 312, 316, 344, 347 inside). -/
theorem LLFPB5_E1B_geom_of_332_348 {N : ℕ} (L : ℝ) (hL : 0 < L) (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k)
    (h332 : LLFPB5_E1B_H332) (h348 : LLFPB5_E1B_H348) :
    LLFPB5_E1B_GeomIdentity L ε k := by
  intro φ Dφ hφ hDφ hdφ hperiod hsym
  cases N with
  | zero => simp
  | succ n =>
    rw [LLFPB5_aux_E1B_geom_succ h332 n L hL ε hε k hB φ Dφ hφ hDφ hdφ hperiod hsym]
    cases n with
    | zero =>
      have : IsEmpty (HamN.PairIdx 1) := by
        constructor
        rintro ⟨⟨a, b⟩, hab⟩
        have ha : a = 0 := Subsingleton.elim _ _
        have hb : b = 0 := Subsingleton.elim _ _
        simp [ha, hb] at hab
      simp [Finset.univ_eq_empty]
    | succ n' =>
      set G : (Fin (n' + 2) → ℝ) → ℂ := fun x => conj (φ x) *
        LLFPB4_wave (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) x with hG
      have hGc : Continuous G :=
        (Complex.continuous_conj.comp hφ).mul (LLFPB4_wave_continuous_symmetric (N := n' + 2) _ _).1
      have hGs : ∀ (σ : Equiv.Perm (Fin (n' + 2))) (x : Fin (n' + 2) → ℝ), G (x ∘ σ) = G x := by
        intro σ x
        simp only [hG]
        rw [hsym σ x]
        congr 1
        exact (LLFPB4_wave_continuous_symmetric (N := n' + 2) _ _).2 σ x
      have h := h348 n' L hL G hGc
      have hphys : ∀ (σ : Equiv.Perm (Fin (n' + 2))) (p : Fin (n' + 1)),
          (∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n' + 1),
            G (LLFPB4_B5_physicalFace n' σ p y)
            ∂(Measure.pi fun _ : Fin (n' + 1) => (volume : Measure ℝ))) =
          ∫ y in LLFPB4_B5_simplex (-L / 2) (L / 2) (n' + 1),
            conj (φ (LLFPB5_E1B_dup p y)) *
              LLFPB4_chi (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) (LLFPB5_E1B_dup p y)
            ∂(Measure.pi fun _ : Fin (n' + 1) => (volume : Measure ℝ)) := by
        intro σ p
        refine setIntegral_congr_fun (LLFPB5_aux_E1P3_simplex_meas _ _ _) fun y hy => ?_
        show G (LLFPB4_B5_physicalFace n' σ p y) = _
        rw [LLFPB5_aux_E1B_physicalFace_eq, hGs σ.symm]
        simp only [hG]
        rw [LLFPB5_aux_E1B_wave_monotone (Complex.I * (ε : ℂ)) (fun j => (k j : ℂ)) _
          (LLFPB5_aux_E1B_dup_monotone p y hy.1.monotone)]
      simp_rw [hphys] at h
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
      have hbox : ∀ q : HamN.PairIdx (n' + 2), (∫ x, G (LLFPB4_B5_realDiag q x)
            ∂transferCoordinateMeasure L (n' + 2)) =
          ∫ x in LLFPB4_B5_box L (n' + 2), G (LLFPB4_B5_realDiag q x)
            ∂(Measure.pi fun _ : Fin (n' + 2) => (volume : Measure ℝ)) := by
        intro q
        rw [LLFPB5_aux_E1B_tcm_eq]
      simp_rw [hbox] at h
      rw [h]
-- AUX-END E1Bridges_geom

/-- Conditional consumer: head 335 from heads 325, 332 and 348 (statements as hypotheses), with `w` the
Fourier truncation `truncN v n`, i.e. `LLFPB4_B5_truncSec L v n`. -/
theorem LLFPB5_E1B_335_of_325_332_348 {N : ℕ} (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)
    (k : Fin N → ℝ) (hB : LLFPB4_B5_BetheEq L ε k) (h325 : LLFPB5_E1B_H325 L ε k)
    (h332 : LLFPB5_E1B_H332) (h348 : LLFPB5_E1B_H348)
    (v : HamN.SymSec L N) (n : ℕ) (w : HamN.SymSec L N)
    (hw : w = ⟨HamN.truncN v n, HamN.truncN_mem v n⟩) :
    HamN.formQN L N ε (LLFPB4_circleChi L ε (fun j => (k j : ℂ))) w =
      ⟪w, ((∑ a, k a ^ 2 : ℝ) : ℂ) • LLFPB4_circleChi L ε (fun j => (k j : ℂ))⟫_ℂ :=
  LLFPB5_E1B_335_of_325_geom L ε hε k hB h325
    (LLFPB5_E1B_geom_of_332_348 L Fact.out ε hε k hB h332 h348) v n w hw

end LiebLiniger.FixedPeriod.Quantum
