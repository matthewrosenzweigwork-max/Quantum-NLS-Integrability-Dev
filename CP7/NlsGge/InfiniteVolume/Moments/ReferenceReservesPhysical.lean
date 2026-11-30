import NlsGge.InfiniteVolume.Moments.ReferenceReserves
import NlsGge.Signed.EnsembleTransportMain
import NlsGge.Signed.FiniteGapChartDensity

/-!
# Physical finite-gap reserve identities

CP7 MO-13 / FP-11: exact full-charge partition identities at every finite
active set. FP-02 supplies the convergence domains and positive finite
partitions. These conclusions concern finite approximations; they assert no
cutoff-removed law, uniform partition bound, or physical convergence theorem.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- FP-02's finite-gap guards, for every finite real physical correction. -/
theorem finiteGap_partition_guards {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    ∃ hE : FiniteGap.FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ,
      0 < FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE ∧
      FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE < ⊤ :=
  (full_energy_partitions p b hp hb σ hσ P L hL).2.2.2.2.2.2 Λ

/-- A quarter-margin decrement has a genuine positive finite full-charge
partition at every finite active set, with no restriction on its index. -/
theorem finiteGap_decrement_guards {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ) :
    ∃ hE : FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ j (η / 4)) L hL Λ,
      0 < FiniteGap.finiteGapPartition (decrementSeq p b σ j (η / 4)) L hL Λ hE ∧
      FiniteGap.finiteGapPartition (decrementSeq p b σ j (η / 4)) L hL Λ hE < ⊤ := by
  have hdec : IsConvexReference p b (decrementSeq p b σ j (η / 4)) :=
    ⟨B + η / 4, 3 * η / 4, uniform_reference_decrement hp hb hσ j⟩
  simpa only [Finsupp.zero_apply, add_zero] using
    finiteGap_partition_guards hp hb _ hdec 0 L hL Λ

/-- The exact finite-dimensional reserve identity in nonnegative extended
reals. Both complete energies are guarded before either partition is used. -/
theorem finiteGap_lintegral_reserve (p b : ℝ) (σ : ℕ → ℝ) (ε : ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ)
    (hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ)
    (hEd : FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ j ε) L hL Λ)
    (hpos : 0 < FiniteGap.finiteGapPartition σ L hL Λ hE)
    (hfin : FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤) :
    (∫⁻ u, ENNReal.ofReal (Real.exp
      (ε * factorialWeight p b j * periodCharge j L u.val.toFun))
      ∂FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) =
      (FiniteGap.finiteGapPartition σ L hL Λ hE)⁻¹ *
        FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd := by
  have hQ : Measurable (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun) :=
    (FiniteGap.measurable_periodCharge_smoothLocal L j).comp measurable_subtype_coe
  have hi := FixedCharge.lintegral_exp_charge_map_withDensity volume
    (FiniteGap.finiteGapChart L hL Λ) (FiniteGap.measurable_finiteGapChart L hL Λ)
    (FiniteGap.finiteGapEnergy σ L hL Λ hE)
    (fun u : SmoothPeriodic L => periodCharge j L u.val.toFun)
    (FiniteGap.measurable_finiteGapEnergy σ L hL Λ hE) hQ
    (ε * factorialWeight p b j) (FiniteGap.finiteGapPartition σ L hL Λ hE)⁻¹
  unfold FiniteGap.finiteGapLaw FiniteGap.finiteGapCoordinateMeasure
    FiniteGap.finiteGapDensity
  rw [hi]
  congr 1
  apply lintegral_congr
  intro z
  have henergy := (FixedCharge.chargeEnergy_decrement p b σ
    (fun i => periodCharge i L (FiniteGap.finiteGapChart L hL Λ z).val.toFun)
    j ε (hE z)).2
  exact congrArg (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) henergy.symm

/-- Integrability and the real partition ratio follow from the positive finite
partition guards; finiteness is established before converting the integral. -/
theorem finiteGap_reserve_integrable (p b : ℝ) (σ : ℕ → ℝ) (ε : ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ)
    (hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ)
    (hEd : FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ j ε) L hL Λ)
    (hpos : 0 < FiniteGap.finiteGapPartition σ L hL Λ hE)
    (hfin : FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤)
    (hdpos : 0 < FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd)
    (hdfin : FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd < ⊤) :
    let μ := FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin
    let w := fun u : SmoothPeriodic L => Real.exp
      (ε * factorialWeight p b j * periodCharge j L u.val.toFun)
    Measurable w ∧ Integrable w μ ∧ (∫⁻ u, ENNReal.ofReal (w u) ∂μ) < ⊤ ∧
      0 < ∫ u, w u ∂μ ∧
      (∫ u, w u ∂μ) =
        (FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd).toReal /
          (FiniteGap.finiteGapPartition σ L hL Λ hE).toReal := by
  intro μ w
  have hw : Measurable w := Real.measurable_exp.comp
    (((FiniteGap.measurable_periodCharge_smoothLocal L j).comp
      measurable_subtype_coe).const_mul _)
  have heq := finiteGap_lintegral_reserve p b σ ε L hL Λ j hE hEd hpos hfin
  have hlt : (∫⁻ u, ENNReal.ofReal (w u) ∂μ) < ⊤ := by
    rw [heq]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hdfin
  have hi : Integrable w μ := ⟨hw.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun u => Real.exp_nonneg _))).mpr hlt⟩
  have hreal : (∫ u, w u ∂μ) =
      (FiniteGap.finiteGapPartition (decrementSeq p b σ j ε) L hL Λ hEd).toReal /
        (FiniteGap.finiteGapPartition σ L hL Λ hE).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun u => Real.exp_nonneg _))
      hw.aestronglyMeasurable, heq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv, mul_comm]
  refine ⟨hw, hi, hlt, ?_, hreal⟩
  rw [hreal]
  exact div_pos (ENNReal.toReal_pos hdpos.ne' hdfin.ne)
    (ENNReal.toReal_pos hpos.ne' hfin.ne)

/-- All quarter-margin physical finite-gap reserves are integrable, including
j=0 and the empty active set. The only premises are the source reference data. -/
theorem finiteGap_quarter_reserve {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} {B η : ℝ} (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) (j : ℕ) :
    ∃ (hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hEd : FiniteGap.FiniteGapEnergySummable (decrementSeq p b σ j (η / 4)) L hL Λ)
      (hpos : 0 < FiniteGap.finiteGapPartition σ L hL Λ hE)
      (hfin : FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤),
      IsProbabilityMeasure (FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) ∧
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun))
        (FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) ∧
      0 < (∫ u : SmoothPeriodic L,
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun)
        ∂FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) ∧
      (∫ u : SmoothPeriodic L,
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun)
        ∂FiniteGap.finiteGapLaw σ L hL Λ hE hpos hfin) =
        (FiniteGap.finiteGapPartition (decrementSeq p b σ j (η / 4)) L hL Λ hEd).toReal /
          (FiniteGap.finiteGapPartition σ L hL Λ hE).toReal := by
  have hbase : ∃ hE : FiniteGap.FiniteGapEnergySummable σ L hL Λ,
      0 < FiniteGap.finiteGapPartition σ L hL Λ hE ∧
      FiniteGap.finiteGapPartition σ L hL Λ hE < ⊤ := by
    simpa only [Finsupp.zero_apply, add_zero] using
      finiteGap_partition_guards hp hb σ ⟨B, η, hσ⟩ 0 L hL Λ
  obtain ⟨hE, hpos, hfin⟩ := hbase
  obtain ⟨hEd, hdpos, hdfin⟩ := finiteGap_decrement_guards hp hb hσ L hL Λ j
  have hi := finiteGap_reserve_integrable p b σ (η / 4) L hL Λ j
    hE hEd hpos hfin hdpos hdfin
  dsimp only at hi
  rw [show η / 4 * factorialWeight p b j = η * factorialWeight p b j / 4 by ring] at hi
  exact ⟨hE, hEd, hpos, hfin,
    FiniteGap.isProbabilityMeasure_finiteGapLaw σ L hL Λ hE hpos hfin,
    hi.2.1, hi.2.2.2.1, hi.2.2.2.2⟩

/-- Exact change of bare proper-complex Gaussian normalization on a finite
set: each coordinate contributes a full precision ratio, including zero. -/
theorem finite_free_partition_ratio {ι : Type*} (Λ : Finset ι)
    (a c : ι → ℝ) (ha : ∀ i ∈ Λ, 0 < a i) (hc : ∀ i ∈ Λ, 0 < c i) :
    (∏ i ∈ Λ, Real.pi / c i) / (∏ i ∈ Λ, Real.pi / a i) =
      ∏ i ∈ Λ, a i / c i := by
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  field_simp [Real.pi_ne_zero, (ha i hi).ne', (hc i hi).ne']

/-- Splitting a finite real polynomial off a summable full hierarchy. The
finite support belongs to the physical correction, never to the energy. -/
theorem chargeEnergy_sub_finsupp (β q : ℕ → ℝ) (R : ℕ →₀ ℝ)
    (hs : Summable (fun j => β j * q j)) :
    Summable (fun j => (β j - R j) * q j) ∧
      chargeEnergy (fun j => β j - R j) q =
        chargeEnergy β q - ∑ j ∈ R.support, R j * q j := by
  have hR : HasSum (fun j => R j * q j) (∑ j ∈ R.support, R j * q j) :=
    hasSum_sum_of_ne_finset_zero (fun j hj => by
      rw [Finsupp.notMem_support_iff.mp hj, zero_mul])
  have heq : (fun j => (β j - R j) * q j) =
      fun j => β j * q j - R j * q j := by funext j; ring
  refine ⟨heq ▸ hs.sub hR.summable, ?_⟩
  unfold chargeEnergy
  rw [heq, hs.tsum_sub hR.summable, hR.tsum_eq]

/-- The finite-gap expectation of any finite real charge exponential is a
positive finite partition ratio. This proves finite-approximation
integrability, without asserting any bound uniform in the active set. -/
theorem finiteGap_polynomial_exponential {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P R : ℕ →₀ ℝ)
    (L : ℝ) (hL : 0 < L) (Λ : Finset ℤ) :
    ∃ (hE : FiniteGap.FiniteGapEnergySummable (fun j => σ j + P j) L hL Λ)
      (hER : FiniteGap.FiniteGapEnergySummable (fun j => σ j + (P - R) j) L hL Λ)
      (hpos : 0 < FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE)
      (hfin : FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE < ⊤),
      let μ := FiniteGap.finiteGapLaw (fun j => σ j + P j) L hL Λ hE hpos hfin
      let w := fun u : SmoothPeriodic L =>
        Real.exp (∑ j ∈ R.support, R j * periodCharge j L u.val.toFun)
      Measurable w ∧ Integrable w μ ∧ (∫⁻ u, ENNReal.ofReal (w u) ∂μ) < ⊤ ∧
        0 < ∫ u, w u ∂μ ∧
        (∫ u, w u ∂μ) =
          (FiniteGap.finiteGapPartition (fun j => σ j + (P - R) j) L hL Λ hER).toReal /
            (FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE).toReal := by
  obtain ⟨hE, hpos, hfin⟩ := finiteGap_partition_guards hp hb σ hσ P L hL Λ
  obtain ⟨hER, hRpos, hRfin⟩ := finiteGap_partition_guards hp hb σ hσ (P - R) L hL Λ
  refine ⟨hE, hER, hpos, hfin, ?_⟩
  intro μ w
  let Q := fun u : SmoothPeriodic L => ∑ j ∈ R.support, R j * periodCharge j L u.val.toFun
  have hQ : Measurable Q := Finset.measurable_sum R.support (fun j _ =>
    ((FiniteGap.measurable_periodCharge_smoothLocal L j).comp
      measurable_subtype_coe).const_mul (R j))
  have hw : Measurable w := Real.measurable_exp.comp hQ
  have heq : (∫⁻ u, ENNReal.ofReal (w u) ∂μ) =
      (FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE)⁻¹ *
        FiniteGap.finiteGapPartition (fun j => σ j + (P - R) j) L hL Λ hER := by
    have hi := FixedCharge.lintegral_exp_charge_map_withDensity volume
      (FiniteGap.finiteGapChart L hL Λ) (FiniteGap.measurable_finiteGapChart L hL Λ)
      (FiniteGap.finiteGapEnergy (fun j => σ j + P j) L hL Λ hE) Q
      (FiniteGap.measurable_finiteGapEnergy _ L hL Λ hE) hQ 1
      (FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE)⁻¹
    simp only [one_mul] at hi
    change _ = _
    dsimp only [μ, FiniteGap.finiteGapLaw, FiniteGap.finiteGapCoordinateMeasure,
      FiniteGap.finiteGapDensity]
    rw [hi]
    congr 1
    apply lintegral_congr
    intro z
    have henergy := (chargeEnergy_sub_finsupp (fun j => σ j + P j)
      (fun j => periodCharge j L (FiniteGap.finiteGapChart L hL Λ z).val.toFun)
      R (hE z)).2
    have hc : (fun j => σ j + P j - R j) = (fun j => σ j + (P - R) j) := by
      funext j
      simp only [Finsupp.sub_apply]
      ring
    rw [hc] at henergy
    exact congrArg (fun t : ℝ => ENNReal.ofReal (Real.exp (-t))) henergy.symm
  have hlt : (∫⁻ u, ENNReal.ofReal (w u) ∂μ) < ⊤ := by
    rw [heq]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr hpos) hRfin
  have hwi : Integrable w μ := ⟨hw.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all μ (fun _ => Real.exp_nonneg _))).mpr hlt⟩
  have hreal : (∫ u, w u ∂μ) =
      (FiniteGap.finiteGapPartition (fun j => σ j + (P - R) j) L hL Λ hER).toReal /
        (FiniteGap.finiteGapPartition (fun j => σ j + P j) L hL Λ hE).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ (fun _ => Real.exp_nonneg _))
      hw.aestronglyMeasurable, heq, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_mul_inv, mul_comm]
  refine ⟨hw, hwi, hlt, ?_, hreal⟩
  rw [hreal]
  exact div_pos (ENNReal.toReal_pos hRpos.ne' hRfin.ne)
    (ENNReal.toReal_pos hpos.ne' hfin.ne)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
