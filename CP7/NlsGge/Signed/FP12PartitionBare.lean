import NlsGge.Signed.ExtensivePartitionClausesIII
import NlsGge.Signed.FourierPartialQuadraticPart
import NlsGge.Signed.IdentificationNormalizers
import NlsGge.Signed.EnsembleTransportGaussian
import NlsGge.Signed.FourierPartitionBoundPlane
import NlsGge.Measure.ActualCountableGaussianFiniteRestriction
import NlsGge.Measure.FiniteGaussian

/-! R46 (FP-12 partition piece, bare hypotheses `|σ_j| ≤ B_S ω_j`, `η F ≤ S`): coercivity `E ≥ η∑|z_n|²`, the
summability domain, positivity and finiteness of the finite Fourier partition, the identity
`E = V + ∑ S(ξ_n)|z_n|²`, and the Jensen-type lower bound `exp(-C L) ≤ Z^F/∏(π/S(ξ_n))` from the signed
remainder's integrability and `|E V| ≤ C L` (clause iii).  The constant `C` is an input chosen before σ, L, N. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open NlsGge.Signed NlsGge.Hierarchy.Positive

theorem energy_coercive_bare {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B_S η : ℝ)
    (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) (hη : 0 < η)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (c : ℤ → ℂ) :
    η * ∑ n ∈ NlsGge.Pilot.symmetricModes N, ‖c n‖ ^ 2 ≤
      ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N c) := by
  have hp0 : 0 < p := by linarith
  set u : SmoothPeriodic L := smoothPartial L hL N c with hu
  have hufun : u.val.toFun = fourierPartial L N c := rfl
  have hs : Summable fun j : ℕ => |σ j| * periodCharge j L u.val.toFun := by
    rw [hufun]; exact absolute_charge_summable hp hb σ B_S hc L hL N c
  obtain ⟨-, hInt, hEq⟩ := spectral_energy_of_summable hp hb L hL u σ B_S hc hs
  have hSη : ∀ r : ℝ, η ≤ evenSeries σ r := fun r => by
    have h1 := factorialSymbol_one_le (b := b) hp0 r
    have := hS r
    nlinarith
  obtain ⟨h0I, h0E⟩ := spectral_moments L hL u 0
  simp only [mul_zero, pow_zero] at h0I h0E
  have hm := integral_mono (h0I.const_mul η) hInt (fun r => by simpa using hSη r)
  rw [integral_const_mul, h0E] at hm
  have hQ0 : periodCharge 0 L u.val.toFun = ∑ n ∈ NlsGge.Pilot.symmetricModes N, ‖c n‖ ^ 2 := by
    rw [hufun, periodCharge_zero]
    have := fourierPartial_parseval_iteratedDeriv L hL N 0 c
    simpa [iteratedDeriv_zero] using this
  have hE : energyOf σ L u = ∑' j, σ j * periodCharge j L (fourierPartial L N c) := rfl
  rw [← hE, hEq, ← hQ0]; exact hm


theorem sum_symmetricModes_eq_fin (N : ℕ) (f : ℤ → ℝ) :
    ∑ n ∈ NlsGge.Pilot.symmetricModes N, f n =
      ∑ i : Fin (2 * N + 1), f (CP7PhysicalPeriodProbe.mode N i) := by
  refine (Finset.sum_bij (fun i _ => CP7PhysicalPeriodProbe.mode N i) (fun i _ => ?_)
    (fun i _ j _ h => ?_) (fun n hn => ?_) (fun i _ => rfl)).symm
  · simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc, CP7PhysicalPeriodProbe.mode]
    omega
  · simp only [CP7PhysicalPeriodProbe.mode] at h
    exact Fin.ext (by omega)
  · simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc] at hn
    exact ⟨⟨(n + N).toNat, by omega⟩, Finset.mem_univ _, by
      simp only [CP7PhysicalPeriodProbe.mode]; omega⟩

theorem mode_mem_symmetricModes (N : ℕ) (i : Fin (2 * N + 1)) :
    CP7PhysicalPeriodProbe.mode N i ∈ NlsGge.Pilot.symmetricModes N := by
  simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc, CP7PhysicalPeriodProbe.mode]
  have := i.2; omega

theorem extZero_planeToCoords (N : ℕ) (z : Fin (2 * N + 1) → ℂ) (i : Fin (2 * N + 1)) :
    FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) (CP7FP01Probe.planeToCoords N z)
      (CP7PhysicalPeriodProbe.mode N i) = z i := by
  unfold FiniteGap.extZeroFun
  rw [dif_pos (mode_mem_symmetricModes N i)]
  exact CP7FP01Probe.planeToCoords_apply N z i

theorem fourierPartial_extZero_planeToCoords (L : ℝ) (N : ℕ) (z : Fin (2 * N + 1) → ℂ) :
    fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N)
      (CP7FP01Probe.planeToCoords N z)) = CP7PhysicalPeriodProbe.planeField L N z := by
  rw [fourierPartial_eq_planeField]
  congr 1
  funext i
  exact extZero_planeToCoords N z i

/-- FP-12: summability domain, positivity and finiteness of the finite Fourier partition under the
bare hypotheses `|σ_j| ≤ B_S ω_j`, `η F ≤ S`. -/
theorem fourier_partition_bare {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B_S η : ℝ)
    (hη : 0 < η) (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r)
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    (∀ w : (NlsGge.Pilot.symmetricModes N) → ℂ, Summable (fun j : ℕ => σ j * periodCharge j L
      (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)))) ∧
    0 < ∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))))) ∧
    (∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)))))) < ⊤ := by
  have hsum : ∀ c : ℤ → ℂ, Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N c)) :=
    fun c => Summable.of_norm ((absolute_charge_summable hp hb σ B_S hc L hL N c).congr fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le _)])
  refine ⟨fun w => hsum _, ?_⟩
  let E : (Fin (2 * N + 1) → ℂ) → ℝ := fun z =>
    ∑' j : ℕ, σ j * periodCharge j L (CP7PhysicalPeriodProbe.planeField L N z)
  have hmeasE : Measurable E := measurable_planeEnergy σ L hL N
  have hcoer : ∀ z : Fin (2 * N + 1) → ℂ, η * ∑ i : Fin (2 * N + 1), ‖z i‖ ^ 2 - 0 ≤ E z := by
    intro z
    have h := energy_coercive_bare hp hb σ B_S η hc hS hη L hL N
      (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) (CP7FP01Probe.planeToCoords N z))
    rw [sum_symmetricModes_eq_fin N (fun n => ‖FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N)
      (CP7FP01Probe.planeToCoords N z) n‖ ^ 2)] at h
    simp only [extZero_planeToCoords, fourierPartial_extZero_planeToCoords] at h
    simpa using h
  have hL' := NlsGge.Signed.EnsembleAux.lintegral_exp_neg_pos_lt_top_of_coercive N E η 0 hη
    hmeasE.aestronglyMeasurable hcoer
  have key : ∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))))) =
      ∫⁻ z : Fin (2 * N + 1) → ℂ, ENNReal.ofReal (Real.exp (-E z)) ∂(NlsGge.Pilot.planeVolume N) := by
    have h := (CP7FP01Probe.measurePreserving_planeToCoords N).lintegral_comp_emb
      (CP7FP01Probe.planeToCoords N).measurableEmbedding
      (fun w : CP7FP01Probe.FourierCoordinates N => ENNReal.ofReal (Real.exp
        (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))))))
    refine Eq.trans h.symm ?_
    refine lintegral_congr fun z => ?_
    simp only [NlsGge.Signed.chargeEnergy, fourierPartial_extZero_planeToCoords, E]
  rw [key]
  exact hL'


/-- The remainder functional `V(z) = ∑' s_j (Q_{2j}(P_N z) − ∫₀ᴸ‖∂ʲP_N z‖²)` (literal body of FP-12's `nonlinearRemainderV`). -/
def remainderVz (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (z : ℤ → ℂ) : ℝ :=
  ∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
    ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)

theorem fourierPartial_extZero_restrict (L : ℝ) (N : ℕ) (z : ℤ → ℂ) :
    fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N)
      ((NlsGge.Pilot.symmetricModes N).restrict z)) = fourierPartial L N z := by
  funext x
  unfold fourierPartial
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N)
      ((NlsGge.Pilot.symmetricModes N).restrict z) n = z n := by
    unfold FiniteGap.extZeroFun
    rw [dif_pos hn]
    rfl
  rw [h]

theorem summable_sym_series {p b : ℝ} (hp : 2 < p) (σ : ℕ → ℝ) (B_S : ℝ)
    (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) (r : ℝ) :
    Summable (fun j : ℕ => σ j * r ^ (2 * j)) := by
  have h := NlsGge.Signed.summable_abs_mul_pow_of_bound (b := b) (by linarith : 0 < p) σ hc r
  refine Summable.of_norm (h.congr fun j => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_mul]

/-- `E(w) = V(w) + ∑ S(ξ_n)|w_n|²` on every Fourier-plane coordinate. -/
theorem energy_eq_remainder_add_quadratic {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B_S : ℝ)
    (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (c : ℤ → ℂ) :
    ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N c) =
      remainderVz σ L N c + ∑ n ∈ NlsGge.Pilot.symmetricModes N,
        evenSeries σ (physicalFrequency L n) * ‖c n‖ ^ 2 := by
  have hq := quadraticPart_tsum σ L hL N c (fun n _ => summable_sym_series hp σ B_S hc _)
  have hsumQ : Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N c)) :=
    Summable.of_norm ((absolute_charge_summable hp hb σ B_S hc L hL N c).congr fun j => by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (NlsGge.Hierarchy.Positive.periodCharge_nonneg j L hL.le _)])
  unfold remainderVz
  simp only [mul_sub]
  rw [hsumQ.tsum_sub hq.1, hq.2]
  unfold evenSeries
  ring


theorem evenSeries_pos_bare {p b : ℝ} (hp : 2 < p) (σ : ℕ → ℝ) (η : ℝ) (hη : 0 < η)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) (r : ℝ) : 0 < evenSeries σ r := by
  have h1 := factorialSymbol_one_le (b := b) (by linarith : 0 < p) r
  have := hS r
  nlinarith

theorem measurable_energy_coords (σ : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun w : (NlsGge.Pilot.symmetricModes N) → ℂ => ∑' j : ℕ, σ j * periodCharge j L
      (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))) := by
  have hm := (measurable_planeEnergy σ L hL N).comp (CP7FP01Probe.planeToCoords N).symm.measurable
  have hfun : (fun w : (NlsGge.Pilot.symmetricModes N) → ℂ => ∑' j : ℕ, σ j * periodCharge j L
      (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))) =
      (fun z : Fin (2 * N + 1) → ℂ => ∑' j : ℕ, σ j * periodCharge j L
        (CP7PhysicalPeriodProbe.planeField L N z)) ∘ (CP7FP01Probe.planeToCoords N).symm := by
    funext w
    simp only [Function.comp]
    have h : (CP7FP01Probe.planeToCoords N) ((CP7FP01Probe.planeToCoords N).symm w) = w :=
      (CP7FP01Probe.planeToCoords N).apply_symm_apply w
    rw [← fourierPartial_extZero_planeToCoords L N ((CP7FP01Probe.planeToCoords N).symm w), h]
  rw [hfun]
  exact hm

/-- Jensen-type lower bound for the relative normalizer: `exp(-C L) ≤ Z^F/∏(π/S(ξ_n))` once the signed
remainder `V` is Gaussian-integrable with `|E V| ≤ C L` (clause (iii)); finiteness of the partition
(`fourier_partition_bare`) is used internally. -/
theorem relnorm_lower_of_remainder {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B_S η : ℝ)
    (hη : 0 < η) (hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j)
    (hS : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r)
    (L : ℝ) (hL : 0 < L) (N : ℕ) (C : ℝ)
    (hVint : Integrable (remainderVz σ L N) (fourierCoordinateLaw (evenSeries σ) L))
    (hVle : |∫ z, remainderVz σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L) :
    Real.exp (-(C * L)) ≤
      (∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
        (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
          (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)))))).toReal /
        ∏ n ∈ NlsGge.Pilot.symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L)) := by
  classical
  have hSpos := evenSeries_pos_bare hp σ η hη hS
  let q : ℤ → ℝ := fun n => evenSeries σ (physicalFrequency L n)
  let a : (NlsGge.Pilot.symmetricModes N) → ℝ := fun i => q i.1
  have ha : ∀ i, 0 < a i := fun i => hSpos _
  haveI hprob : IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) := by
    unfold fourierCoordinateLaw; infer_instance
  have hmap : (fourierCoordinateLaw (evenSeries σ) L).map (NlsGge.Pilot.symmetricModes N).restrict =
      NlsGge.Measure.finiteComplexGaussian a := by
    unfold fourierCoordinateLaw
    exact NlsGge.Measure.countableComplexGaussian_map_finiteRestriction q (NlsGge.Pilot.symmetricModes N)
  let Vw : ((NlsGge.Pilot.symmetricModes N) → ℂ) → ℝ := fun w => remainderVz σ L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)
  have hVz : ∀ z, remainderVz σ L N z = Vw ((NlsGge.Pilot.symmetricModes N).restrict z) := by
    intro z; simp only [Vw, remainderVz, fourierPartial_extZero_restrict]
  have hEw : ∀ w : (NlsGge.Pilot.symmetricModes N) → ℂ, NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
      (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))) = Vw w + ∑ i : (NlsGge.Pilot.symmetricModes N), a i * ‖w i‖ ^ 2 := by
    intro w
    unfold NlsGge.Signed.chargeEnergy
    rw [energy_eq_remainder_add_quadratic hp hb σ B_S hc L hL N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)]
    congr 1
    rw [← Finset.sum_coe_sort (NlsGge.Pilot.symmetricModes N)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h : FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w i.1 = w i := by
      unfold FiniteGap.extZeroFun
      rw [dif_pos i.2]
    simp only [a, q, h]
  have hVwmeas : Measurable Vw := by
    have hfun : Vw = fun w => (∑' j : ℕ, σ j * periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w))) - ∑ i : (NlsGge.Pilot.symmetricModes N), a i * ‖w i‖ ^ 2 := by
      funext w
      have := hEw w
      unfold NlsGge.Signed.chargeEnergy at this
      linarith
    rw [hfun]
    exact (measurable_energy_coords σ L hL N).sub
      (Finset.measurable_sum _ fun i _ => measurable_const.mul
        ((measurable_pi_apply i).norm.pow_const 2))
  have hSpos' : ∀ i : (NlsGge.Pilot.symmetricModes N), 0 < a i := ha
  let κ : ℝ := ∏ i : (NlsGge.Pilot.symmetricModes N), Real.pi / a i
  have hκ : 0 < κ := Finset.prod_pos fun i _ => div_pos Real.pi_pos (ha i)
  let g : ((NlsGge.Pilot.symmetricModes N) → ℂ) → ℝ := fun w => ∏ i : (NlsGge.Pilot.symmetricModes N), (a i / Real.pi) * Real.exp (-a i * ‖w i‖ ^ 2)
  have hgcont : Continuous g := by
    unfold g; fun_prop
  have hgκ : ∀ w : (NlsGge.Pilot.symmetricModes N) → ℂ, Real.exp (-∑ i : (NlsGge.Pilot.symmetricModes N), a i * ‖w i‖ ^ 2) = κ * g w := by
    intro w
    unfold κ g
    rw [← Finset.prod_mul_distrib]
    have : ∀ i : (NlsGge.Pilot.symmetricModes N), Real.pi / a i * (a i / Real.pi * Real.exp (-a i * ‖w i‖ ^ 2)) =
        Real.exp (-a i * ‖w i‖ ^ 2) := fun i => by
      have h1 := (ha i).ne'
      have h2 := Real.pi_ne_zero
      field_simp
    rw [Finset.prod_congr rfl fun i _ => this i, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hdens := NlsGge.Measure.finiteComplexGaussian_density a ha
  -- the partition as κ times a Gaussian expectation of exp(-V)
  have hZ : (∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
      (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L
        (fourierPartial L N (FiniteGap.extZeroFun (NlsGge.Pilot.symmetricModes N) w)))))) =
      ENNReal.ofReal κ * ∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp (-Vw w))
        ∂(NlsGge.Measure.finiteComplexGaussian a) := by
    have hdens' : NlsGge.Measure.finiteComplexGaussian a =
        (NlsGge.Measure.finiteComplexVolume (NlsGge.Pilot.symmetricModes N)).withDensity
          (fun z : (NlsGge.Pilot.symmetricModes N) → ℂ => ENNReal.ofReal (g z)) := hdens
    have hf : Measurable (fun z : (NlsGge.Pilot.symmetricModes N) → ℂ => ENNReal.ofReal (g z)) :=
      ENNReal.measurable_ofReal.comp hgcont.measurable
    have hh : Measurable (fun w : (NlsGge.Pilot.symmetricModes N) → ℂ => ENNReal.ofReal (Real.exp (-Vw w))) :=
      ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hVwmeas.neg)
    have hwd := lintegral_withDensity_eq_lintegral_mul
      (NlsGge.Measure.finiteComplexVolume (NlsGge.Pilot.symmetricModes N)) hf hh
    rw [hdens', hwd, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    simp only [Pi.mul_apply]
    rw [hEw w, neg_add, Real.exp_add, hgκ w,
      ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_mul hκ.le]
    ring
  obtain ⟨-, -, hZfin⟩ := fourier_partition_bare hp hb σ B_S η hη hc hS L hL N
  haveI hFprob : IsProbabilityMeasure (NlsGge.Measure.finiteComplexGaussian a) := inferInstance
  set I := ∫⁻ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp (-Vw w))
    ∂(NlsGge.Measure.finiteComplexGaussian a) with hI
  have hIfin : I ≠ ⊤ := by
    intro h
    rw [hZ, h, ENNReal.mul_top (ENNReal.ofReal_pos.2 hκ).ne'] at hZfin
    exact (lt_irrefl _) hZfin
  have hrestr : Measurable ((NlsGge.Pilot.symmetricModes N).restrict : (ℤ → ℂ) → ((NlsGge.Pilot.symmetricModes N) → ℂ)) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hVwint : Integrable Vw (NlsGge.Measure.finiteComplexGaussian a) := by
    rw [← hmap]
    refine (integrable_map_measure hVwmeas.aestronglyMeasurable hrestr.aemeasurable).2 ?_
    have : Vw ∘ (NlsGge.Pilot.symmetricModes N).restrict = remainderVz σ L N := funext fun z => (hVz z).symm
    rw [this]; exact hVint
  have hm : ∫ w, Vw w ∂(NlsGge.Measure.finiteComplexGaussian a) =
      ∫ z, remainderVz σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L) := by
    rw [← hmap, integral_map hrestr.aemeasurable hVwmeas.aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hVz z).symm)
  have hexpint : Integrable (fun w : (NlsGge.Pilot.symmetricModes N) → ℂ => Real.exp (-Vw w))
      (NlsGge.Measure.finiteComplexGaussian a) := by
    refine ⟨(Real.measurable_exp.comp hVwmeas.neg).aestronglyMeasurable, ?_⟩
    have h1 : ∀ w : (NlsGge.Pilot.symmetricModes N) → ℂ, ‖Real.exp (-Vw w)‖ₑ = ENNReal.ofReal (Real.exp (-Vw w)) :=
      fun w => Real.enorm_eq_ofReal (Real.exp_pos _).le
    simp only [HasFiniteIntegral, h1]
    exact lt_top_iff_ne_top.2 hIfin
  have hItoReal : I.toReal = ∫ w, Real.exp (-Vw w) ∂(NlsGge.Measure.finiteComplexGaussian a) :=
    (integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun w => (Real.exp_pos _).le)
      hexpint.aestronglyMeasurable).symm
  set m := ∫ w, Vw w ∂(NlsGge.Measure.finiteComplexGaussian a) with hmdef
  have hpt : ∀ v : ℝ, Real.exp (-m) * (1 - (v - m)) ≤ Real.exp (-v) := by
    intro v
    have h := Real.add_one_le_exp (-(v - m))
    have e : Real.exp (-v) = Real.exp (-m) * Real.exp (-(v - m)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hint2 : Integrable (fun w => Real.exp (-m) * (1 - (Vw w - m)))
      (NlsGge.Measure.finiteComplexGaussian a) :=
    ((integrable_const (1 : ℝ)).sub (hVwint.sub (integrable_const m))).const_mul _
  have hlow : Real.exp (-m) ≤ ∫ w, Real.exp (-Vw w) ∂(NlsGge.Measure.finiteComplexGaussian a) := by
    have h := integral_mono hint2 hexpint (fun w => hpt (Vw w))
    have hc2 : ∫ w, Real.exp (-m) * (1 - (Vw w - m)) ∂(NlsGge.Measure.finiteComplexGaussian a) =
        Real.exp (-m) := by
      have hI3 : Integrable (fun a => Vw a - m) (NlsGge.Measure.finiteComplexGaussian a) :=
        hVwint.sub (integrable_const m)
      have hI4 : ∫ w, (1 - (Vw w - m)) ∂(NlsGge.Measure.finiteComplexGaussian a) = 1 := by
        rw [integral_sub (integrable_const (1 : ℝ)) hI3, integral_sub hVwint (integrable_const m)]
        simp [← hmdef]
      rw [integral_const_mul, hI4, mul_one]
    rw [hc2] at h; exact h
  have hκeq : κ = ∏ n ∈ (NlsGge.Pilot.symmetricModes N), (Real.pi / evenSeries σ (2 * Real.pi * n / L)) :=
    Finset.prod_coe_sort ((NlsGge.Pilot.symmetricModes N)) (fun n => Real.pi / evenSeries σ (2 * Real.pi * n / L))
  rw [hZ, ENNReal.toReal_mul, ENNReal.toReal_ofReal hκ.le, ← hκeq, mul_div_cancel_left₀ _ hκ.ne',
    hItoReal]
  refine le_trans (Real.exp_le_exp.2 ?_) hlow
  have habs : |m| ≤ C * L := by rw [hm]; exact hVle
  have := le_abs_self m
  linarith


end NlsGge.Signed.Periodic
