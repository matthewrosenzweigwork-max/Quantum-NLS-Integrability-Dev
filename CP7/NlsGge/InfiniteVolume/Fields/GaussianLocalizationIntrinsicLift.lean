import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLocalCutoff
import NlsGge.InfiniteVolume.Fields.GaussianLocalizationLiftChain
import NlsGge.InfiniteVolume.Fields.NestedGevreyCutoffs

/-! The finite commutator chain gives the source's intrinsic CM energy bound. -/
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed NlsGge.Probability

theorem intrinsic_energy_le_of_level_nonpos {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) {t T : ℝ} (ht : t ≤ 0)
    (f : ℝ → ℂ) (z : WeightedCircle (convexSobolevWeight hp hsc t) T)
    (hz : (z : ℤ → ℂ) = cellFourierCoeff T f) :
    intrinsicEnergy (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) T f ≤
      2 * ENNReal.ofReal (‖z‖ ^ 2) := by
  have hw (r : ℝ) :
      (sobolevWeight (evenSeries sc) (IsConvexReference.evenSeries_pos hp hsc) 0).toFun r ≤
      (convexSobolevWeight hp hsc t).toFun r := by
    change evenSeries sc r * (1 + r ^ 2) ^ (-(0 : ℝ)) ≤
      evenSeries sc r * (1 + r ^ 2) ^ (-t)
    rw [neg_zero, Real.rpow_zero, mul_one]
    exact le_mul_of_one_le_right (IsConvexReference.evenSeries_pos hp hsc r).le
      (Real.one_le_rpow (by nlinarith [sq_nonneg r]) (neg_nonneg.mpr ht))
  unfold intrinsicEnergy
  refine mul_le_mul_right ?_ 2
  rw [← coeffNormSq_eq]
  unfold cellWeightedNormSq coeffNormSq
  apply ENNReal.tsum_le_tsum
  intro n
  rw [hz]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw (freq T n))) _

/-- Exact source intrinsic harmonic-lift clause, with a fixed field-independent
constant and literal prescribed endpoints in the finite nested cutoff chain. -/
theorem intrinsic_harmonic_lift
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2)
    (sys : GevreyCutoffSystem σ) (s : ℝ) (_hs : (1 : ℝ) / 2 < s)
    (a c : ℝ) (_hac : a < c) (χ ζ : ℝ → ℝ)
    (hχ : CompactGevrey σ χ) (hζ : CompactGevrey σ ζ)
    (hχI : tsupport χ ⊆ Ioo a c) (hζI : tsupport ζ ⊆ Ioo a c)
    (hpad : ∃ V ∈ 𝓝ˢ (tsupport χ), ∀ x ∈ V, ζ x = 1)
    (T : ℝ) (hT : 0 < T) (hcell : ∃ e : ℝ, Icc a c ⊆ Ioo e (e + T)) :
    let hp₀ : 0 < p := lt_trans (by norm_num) hp
    let S := evenSeries sc
    let hS := IsConvexReference.evenSeries_pos hp₀ hsc
    let w := fun t => convexSobolevWeight hp₀ hsc t
    let d := 1 - 2 / p
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ m : LocalWeighted S hS s sys,
        GevreyHarmonic sc σ (Ioo a c) m.val.toFun →
        localizedEnergy (w s) T ζ 0 m.val.toFun < ⊤ ∧
        intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) < ⊤ ∧
        intrinsicEnergy S hS T (localizedField χ 0 m.val.toFun) ≤
          ENNReal.ofReal (C ^ 2) * localizedEnergy (w s) T ζ 0 m.val.toFun) ∧
      ∃ (N : ℕ) (κ : ℕ → ℝ → ℝ), s / d < (N : ℝ) ∧ κ 0 = χ ∧ κ N = ζ ∧
        (∀ i ≤ N, CompactGevrey σ (κ i) ∧ tsupport (κ i) ⊆ Ioo a c) ∧
        ∀ i < N, ∃ V ∈ 𝓝ˢ (tsupport (κ i)), ∀ x ∈ V, κ (i + 1) x = 1 := by
  let hp₀ : 0 < p := lt_trans (by norm_num) hp
  let d := 1 - 2 / p
  have hd : 0 < d := by dsimp only [d]; rw [sub_pos, div_lt_one hp₀]; exact hp
  obtain ⟨n, hn⟩ := exists_nat_gt (s / d)
  obtain ⟨κ, hκ0, hκN, hκ, hκnest⟩ := finite_gevrey_cutoff_chain hσ isOpen_Ioo n
    hχ.1 hχ.2 hχI hζ.1 hζ.2 hζI hpad
  let N := n + 1
  have hN : s / d < (N : ℝ) := hn.trans (by dsimp only [N]; push_cast; linarith)
  have hlevel : s - (N : ℝ) * d ≤ 0 := by
    have h := (div_lt_iff₀ hd).mp hN
    linarith
  obtain ⟨e, he⟩ := hcell
  obtain ⟨C₀, hC₀, hlift⟩ := Lift.lift_chain_bound hp hb hsc hσ.le hσp hT N κ
    (fun i hi => (hκ i hi).1)
    (fun i hi => (hκ i hi).2.1)
    (fun i hi => (hκ i hi).2.2.trans (Ioo_subset_Icc_self.trans he))
    (fun i hi x hx => by
      obtain ⟨V, hV, hV1⟩ := hκnest i hi
      exact hV1 x (subset_of_mem_nhdsSet hV hx))
    (Ioo a c) (fun i hi => (hκ i hi.le).2.2) s
  refine ⟨Real.sqrt 2 * C₀, mul_nonneg (Real.sqrt_nonneg _) hC₀, ?_, N, κ, hN, hκ0, hκN, (fun i hi => ⟨⟨(hκ i hi).1, (hκ i hi).2.1⟩, (hκ i hi).2.2⟩), hκnest⟩
  intro m hm
  have hloc (ψ : ℝ → ℝ) : localizedField ψ 0 m.val.toFun =
      fun x => (ψ x : ℂ) * m.val.toFun x := by
    unfold localizedField
    simp only [add_zero]
  have hfin : localizedEnergy (convexSobolevWeight hp₀ hsc s) T ζ 0 m.val.toFun < ⊤ := by
    simpa only [localizedEnergy, hloc] using
      localWeighted_cutoff_finite hp hb hsc (lt_trans (by norm_num) hσ) hσp sys s hζ.1 hζ.2 hT m
  let zN : WeightedCircle (convexSobolevWeight hp₀ hsc s) T :=
    (⟨cellFourierCoeff T (localizedField ζ 0 m.val.toFun),
      (NlsGge.Pilot.weightedCoordinates_mem_l2_iff _
        (fun k => (convexSobolevWeight hp₀ hsc s).nonneg _) _).mpr
          (summable_of_coeffNormSq_lt_top _ _ _ hfin)⟩ : NlsGge.Pilot.weightedSubmodule _)
  have hzN : (zN : ℤ → ℂ) = cellFourierCoeff T (fun x => (κ N x : ℂ) * m.val.toFun x) := by
    rw [hκN]
    simp only [zN, hloc]
  obtain ⟨z0, hz0, hnorm⟩ := hlift m.val.toFun (SmoothField.contDiff_toFun m.val).continuous hm zN hzN
  have hz0' : (z0 : ℤ → ℂ) = cellFourierCoeff T (localizedField χ 0 m.val.toFun) := by
    simpa only [hκ0, hloc] using hz0
  have he0 := intrinsic_energy_le_of_level_nonpos hp₀ hsc hlevel _ z0 hz0'
  have hnorm2 : ‖z0‖ ^ 2 ≤ C₀ ^ 2 * ‖zN‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have heN : localizedEnergy (convexSobolevWeight hp₀ hsc s) T ζ 0 m.val.toFun =
      ENNReal.ofReal (‖zN‖ ^ 2) := coeffNormSq_eq _ _ zN
  have hCeq : (Real.sqrt 2 * C₀) ^ 2 = 2 * C₀ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hbound : intrinsicEnergy (evenSeries sc) (IsConvexReference.evenSeries_pos hp₀ hsc) T
      (localizedField χ 0 m.val.toFun) ≤
      ENNReal.ofReal ((Real.sqrt 2 * C₀) ^ 2) *
        localizedEnergy (convexSobolevWeight hp₀ hsc s) T ζ 0 m.val.toFun := by
    calc _ ≤ 2 * ENNReal.ofReal (‖z0‖ ^ 2) := he0
      _ ≤ 2 * ENNReal.ofReal (C₀ ^ 2 * ‖zN‖ ^ 2) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal hnorm2) 2
      _ = _ := by
        rw [heN, hCeq, ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
        simp only [ENNReal.ofReal_ofNat, mul_assoc]
  refine ⟨hfin, ?_, hbound⟩
  exact lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)

end NlsGge.Thermodynamic.GaussianLocalization
