import NlsGge.InfiniteVolume.Fields.LogGaussianSupportIntegralTest
import NlsGge.InfiniteVolume.Fields.LogGaussianSupportWeights
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! The physical logarithmic trace density and its integral/lattice tests.
The precision cancels exactly; no divergent real tsum is interpreted as an energy. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace NlsGge.Thermodynamic.LogLattice
open NlsGge.InfiniteVolume

/-- Literal coefficient of a standard complex Gaussian squared modulus. -/
def density (q r : ℝ) : ℝ :=
  (1 + r ^ 2) ^ (-(1 / 2 : ℝ)) * logWeightL r ^ (-q)

/-- A shifted logarithmic integral-test density, regular at zero. -/
def comparison (q r : ℝ) : ℝ :=
  (Real.exp 1 + |r|)⁻¹ * logWeightL r ^ (-q)

theorem density_pos (q r : ℝ) : 0 < density q r :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (logWeightL_pos r) _)

theorem comparison_pos (q r : ℝ) : 0 < comparison q r :=
  mul_pos (inv_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (logWeightL_pos r) _)

theorem density_continuous (q : ℝ) : Continuous (density q) := by
  apply Continuous.mul
  · exact (continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun r => Or.inl (ne_of_gt (by positivity : 0 < 1 + r ^ 2)))
  · exact ((continuous_const.add continuous_abs).log
      (fun r => ne_of_gt (by positivity : 0 < Real.exp 1 + |r|))).rpow_const
      (fun r => Or.inl (ne_of_gt (logWeightL_pos r)))

theorem comparison_continuous (q : ℝ) : Continuous (comparison q) := by
  apply Continuous.mul
  · exact (continuous_const.add continuous_abs).inv₀
      (fun r => ne_of_gt (by positivity : 0 < Real.exp 1 + |r|))
  · exact ((continuous_const.add continuous_abs).log
      (fun r => ne_of_gt (by positivity : 0 < Real.exp 1 + |r|))).rpow_const
      (fun r => Or.inl (ne_of_gt (logWeightL_pos r)))

/-- Global comparison with one shifted logarithmic integral, for every real q. -/
theorem comparison_bounds (q r : ℝ) :
    comparison q r ≤ density q r ∧
      density q r ≤ (Real.exp 1 + 1) * comparison q r := by
  have he : 1 ≤ Real.exp 1 := (Real.one_le_exp_iff).mpr (by norm_num)
  have hs : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs1 : 1 ≤ Real.sqrt (1 + r ^ 2) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + r ^ 2 from le_add_of_nonneg_right (sq_nonneg r))
  have hsr : |r| ≤ Real.sqrt (1 + r ^ 2) := by
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (show r ^ 2 ≤ 1 + r ^ 2 from le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
  have hsupper : Real.sqrt (1 + r ^ 2) ≤ Real.exp 1 + |r| := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [sq_abs r, abs_nonneg r]
  have hmul : Real.exp 1 + |r| ≤ (Real.exp 1 + 1) * Real.sqrt (1 + r ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left hs1 (Real.exp_pos 1).le]
  have hupper : (Real.sqrt (1 + r ^ 2))⁻¹ ≤
      (Real.exp 1 + 1) * (Real.exp 1 + |r|)⁻¹ := by
    rw [← one_div, ← div_eq_mul_inv]
    exact (div_le_div_iff₀ hs (by positivity)).mpr (by simpa only [one_mul] using hmul)
  change (Real.exp 1 + |r|)⁻¹ * logWeightL r ^ (-q) ≤ _ ∧ _
  dsimp only [density, comparison]
  rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + r ^ 2), ← Real.sqrt_eq_rpow]
  constructor
  · exact mul_le_mul_of_nonneg_right (inv_anti₀ hs hsupper)
      (Real.rpow_nonneg (logWeightL_pos r).le _)
  · simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hupper
      (Real.rpow_nonneg (logWeightL_pos r).le _)

/-- The shifted integral has the exact source threshold; the lower endpoint is e. -/
theorem comparison_integrableOn_iff (q : ℝ) :
    IntegrableOn (comparison q) (Ioi 0) ↔ 1 < q := by
  let g : ℝ → ℝ := fun x => x⁻¹ * (Real.log x) ^ (-q)
  have hshift := (measurePreserving_add_left volume (Real.exp 1)).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft (Real.exp 1)).measurableEmbedding
      (f := g) (s := Ioi (Real.exp 1))
  have hpre : (fun x : ℝ => Real.exp 1 + x) ⁻¹' Ioi (Real.exp 1) = Ioi 0 := by
    ext x
    simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_right]
  rw [hpre] at hshift
  have heq : IntegrableOn (comparison q) (Ioi 0) ↔
      IntegrableOn (g ∘ fun x => Real.exp 1 + x) (Ioi 0) := by
    apply integrableOn_congr_fun
    · intro x hx
      simp only [comparison, logWeightL, abs_of_pos (show 0 < x from hx), Function.comp_apply, g]
    · exact measurableSet_Ioi
  exact heq.trans (hshift.trans (LogIntegralTest.integrableOn_inv_mul_log_rpow_iff
    (Real.one_lt_exp_iff.mpr (by norm_num)) q))

/-- Integrability of the actual physical density, including the endpoint obstruction. -/
theorem density_integrableOn_iff (q : ℝ) :
    IntegrableOn (density q) (Ioi 0) ↔ 1 < q := by
  rw [← comparison_integrableOn_iff]
  constructor
  · intro hd
    exact hd.mono_nonneg (comparison_continuous q).aestronglyMeasurable
      (Eventually.of_forall fun r => (comparison_pos q r).le)
      (Eventually.of_forall fun r => (comparison_bounds q r).1)
  · intro hc
    exact (hc.const_mul (Real.exp 1 + 1)).mono_nonneg
      (density_continuous q).aestronglyMeasurable
      (Eventually.of_forall fun r => (density_pos q r).le)
      (Eventually.of_forall fun r => (comparison_bounds q r).2)

/-- Evenness preserves both sides of the physical Fourier lattice. -/
theorem density_neg (q r : ℝ) : density q (-r) = density q r := by
  simp only [density, neg_sq, logWeightL, abs_neg]

/-- The zero mode contributes exactly one. -/
theorem density_zero (q : ℝ) : density q 0 = 1 := by
  simp only [density, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    Real.one_rpow, one_mul, logWeightL, abs_zero, Real.log_exp]

theorem density_antitoneOn {q : ℝ} (hq : 0 ≤ q) :
    AntitoneOn (density q) (Ici 0) := by
  intro x hx y hy hxy
  apply mul_le_mul
  · apply Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + x ^ 2)
      (by nlinarith [show 0 ≤ x from hx, show 0 ≤ y from hy])
    norm_num
  · exact Real.rpow_le_rpow_of_nonpos (logWeightL_pos x)
      (LogWeightComparison.logWeightL_le_of_abs_le
        (by simpa only [abs_of_nonneg (show 0 ≤ x from hx),
          abs_of_nonneg (show 0 ≤ y from hy)] using hxy)) (neg_nonpos.mpr hq)
  · exact Real.rpow_nonneg (logWeightL_pos y).le _
  · exact Real.rpow_nonneg (by positivity) _

/-- Integral test on a positive physical mesh, without changing its spacing. -/
theorem summable_density_nat_iff {a : ℝ} (ha : 0 < a) (q : ℝ) :
    Summable (fun n : ℕ => density q (a * n)) ↔ 1 < q := by
  have hscaled (q : ℝ) : IntegrableOn (fun x : ℝ => density q (a * x)) (Ioi 0) ↔ 1 < q := by
    rw [integrableOn_Ioi_comp_mul_left_iff (density q) 0 ha, mul_zero]
    exact density_integrableOn_iff q
  have hanti (q : ℝ) (hq : 0 ≤ q) : AntitoneOn (fun x : ℝ => density q (a * x)) (Ici 0) := by
    intro x hx y hy hxy
    exact density_antitoneOn hq (mul_nonneg ha.le hx) (mul_nonneg ha.le hy)
      (mul_le_mul_of_nonneg_left hxy ha.le)
  have hnonneg (q : ℝ) (x : ℝ) (_hx : x ∈ Ioi 0) : 0 ≤ density q (a * x) :=
    (density_pos q _).le
  by_cases hq : 0 ≤ q
  · constructor
    · intro hs
      exact (hscaled q).mp ((hanti q hq).integrableOn_Ioi_zero_of_summable hs (hnonneg q))
    · intro h
      exact (hanti q hq).summable_of_integrableOn_Ioi_zero ((hscaled q).mpr h) (hnonneg q)
  · constructor
    · intro hs
      have hle (r : ℝ) : density 0 r ≤ density q r := by
        dsimp only [density]
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
        exact Real.rpow_le_rpow_of_exponent_le (one_le_logWeightL r) (by linarith)
      have hs0 : Summable (fun n : ℕ => density 0 (a * n)) :=
        hs.of_nonneg_of_le (fun _ => (density_pos 0 _).le) (fun n => hle _)
      have hi := (hscaled 0).mp ((hanti 0 le_rfl).integrableOn_Ioi_zero_of_summable hs0 (hnonneg 0))
      norm_num at hi
    · intro h
      exact False.elim (hq (by linarith))

/-- Exact physical-lattice summability threshold, including n=0. -/
theorem summable_density_freq_iff {T : ℝ} (hT : 0 < T) (q : ℝ) :
    Summable (fun n : ℤ => density q (freq T n)) ↔ 1 < q := by
  have ha : 0 < 2 * Real.pi / T := by positivity
  have hfreq (n : ℤ) : freq T n = (2 * Real.pi / T) * n := by
    dsimp only [freq]
    ring
  rw [summable_int_iff_summable_nat_and_neg]
  simp only [hfreq, Int.cast_natCast, Int.cast_neg, mul_neg, density_neg]
  exact and_self_iff.trans (summable_density_nat_iff ha q)

/-- The extended physical trace is finite exactly above the endpoint. -/
theorem tsum_ofReal_density_freq_lt_top_iff {T : ℝ} (hT : 0 < T) (q : ℝ) :
    (∑' n : ℤ, ENNReal.ofReal (density q (freq T n))) < ⊤ ↔ 1 < q := by
  rw [lt_top_iff_ne_top]
  have hiff := ENNReal.tsum_coe_ne_top_iff_summable_coe
    (f := fun n : ℤ => (density q (freq T n)).toNNReal)
  simp only [Real.coe_toNNReal _ (density_pos _ _).le] at hiff
  exact hiff.trans (summable_density_freq_iff hT q)

/-- A divergent physical trace is infinity in the nonnegative extended reals. -/
theorem tsum_ofReal_density_freq_eq_top {T q : ℝ} (hT : 0 < T) (hq : q ≤ 1) :
    (∑' n : ℤ, ENNReal.ofReal (density q (freq T n))) = ⊤ := by
  apply top_unique
  exact le_of_not_gt (fun h => (not_lt.mpr hq)
    ((tsum_ofReal_density_freq_lt_top_iff hT q).mp h))

/-- The two-sided mesh sum is bounded by its zero mode and the density integral. -/
theorem tsum_density_mesh_le {a q : ℝ} (ha : 0 < a) (hq : 1 < q) :
    (∑' n : ℤ, density q (a * n)) ≤
      1 + 2 * a⁻¹ * ∫ x in Ioi 0, density q x := by
  let f : ℝ → ℝ := fun x => density q (a * x)
  have hs : Summable (fun n : ℕ => f n) := (summable_density_nat_iff ha q).mpr hq
  have hs' : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℝ)) := (summable_nat_add_iff 1).mpr hs
  have hi : IntegrableOn f (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (density q) 0 ha, mul_zero]
    exact (density_integrableOn_iff q).mpr hq
  have ha' : AntitoneOn f (Ici 0) := by
    intro x hx y hy hxy
    exact density_antitoneOn (by linarith) (mul_nonneg ha.le hx) (mul_nonneg ha.le hy)
      (mul_le_mul_of_nonneg_left hxy ha.le)
  have htail := ha'.tsum_add_one_le_integral hi (fun x _ => (density_pos q (a * x)).le)
  have hneg : Summable (fun n : ℕ => density q (a * ((-(n + 1) : ℤ) : ℝ))) := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      mul_neg, density_neg, Nat.cast_add, Nat.cast_one] using hs'
  have heq := (HasSum.of_nat_of_neg_add_one (f := fun n : ℤ => density q (a * n))
    hs.hasSum hneg.hasSum).tsum_eq
  have hneg_eq : (∑' n : ℕ, density q (a * ((-(n + 1) : ℤ) : ℝ))) =
      ∑' n : ℕ, f ((n + 1 : ℕ) : ℝ) := by
    apply tsum_congr
    intro n
    simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      mul_neg, density_neg, Nat.cast_add, Nat.cast_one, f]
  rw [hneg_eq, hs.tsum_eq_zero_add] at heq
  have hf0 : f 0 = 1 := by simpa only [f, mul_zero] using density_zero q
  simp only [Nat.cast_zero, hf0] at heq
  rw [heq]
  have hint : (∫ x in Ioi 0, f x) = a⁻¹ * ∫ x in Ioi 0, density q x := by
    simpa only [mul_zero, smul_eq_mul] using integral_comp_mul_left_Ioi (density q) 0 ha
  rw [hint] at htail
  linarith only [htail]

/-- The trace-density bound is uniform in every physical period L≥1.
Its constant is chosen before L and depends only on q. -/
theorem uniform_density_freq_bound {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      L⁻¹ * (∑' n : ℤ, density q (freq L n)) ≤ C := by
  let I : ℝ := ∫ x in Ioi 0, density q x
  have hI : 0 ≤ I := integral_nonneg (fun _ => (density_pos q _).le)
  refine ⟨1 + Real.pi⁻¹ * I, by positivity, ?_⟩
  intro L hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have ha : 0 < 2 * Real.pi / L := by positivity
  have hfreq (n : ℤ) : freq L n = (2 * Real.pi / L) * n := by
    dsimp only [freq]
    ring
  simp_rw [hfreq]
  have hb := mul_le_mul_of_nonneg_left (tsum_density_mesh_le ha hq) (inv_nonneg.mpr hLpos.le)
  have halg : L⁻¹ * (1 + 2 * (2 * Real.pi / L)⁻¹ * I) = L⁻¹ + Real.pi⁻¹ * I := by
    field_simp [ne_of_gt hLpos, Real.pi_ne_zero]
  change L⁻¹ * (∑' n : ℤ, density q (2 * Real.pi / L * n)) ≤ _
  calc
    _ ≤ L⁻¹ * (1 + 2 * (2 * Real.pi / L)⁻¹ * I) := hb
    _ = L⁻¹ + Real.pi⁻¹ * I := halg
    _ ≤ 1 + Real.pi⁻¹ * I := by linarith only [inv_le_one_of_one_le₀ hL]

/-- Extended-nonnegative form of the uniform physical trace bound. -/
theorem uniform_tsum_ofReal_density_freq_bound {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      ENNReal.ofReal L⁻¹ * (∑' n : ℤ, ENNReal.ofReal (density q (freq L n))) ≤
        ENNReal.ofReal C := by
  obtain ⟨C, hC, hbound⟩ := uniform_density_freq_bound hq
  refine ⟨C, hC, fun L hL => ?_⟩
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (density_pos q _).le)
    ((summable_density_freq_iff hLpos q).mpr hq),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hLpos.le)]
  exact ENNReal.ofReal_le_ofReal (hbound L hL)

end NlsGge.Thermodynamic.LogLattice
