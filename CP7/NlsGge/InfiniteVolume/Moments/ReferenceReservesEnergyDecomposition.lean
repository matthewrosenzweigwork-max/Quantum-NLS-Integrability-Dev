import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderTransport
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderBound
import NlsGge.InfiniteVolume.Moments.ReferenceReservesRemainderContinuity

/-! General nonnegative spectral gap decomposition, without finite-gap or
smooth-field restrictions. The spectral energy stays in ENNReal until its
finiteness is proved. These generic supporting lemmas do not certify FP-03. -/
set_option autoImplicit false
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Topology
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.Signed NlsGge.Signed.Periodic

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Countable gap decomposition for any continuous nonnegative symbol, on
EVERY L² field and at every positive period. No energy finiteness premise. -/
theorem spectral_gap_decomposition (S : ℝ → ℝ) (hS : Continuous S)
    (hS0 : ∀ r, 0 ≤ S r) (L : ℝ) (hL : 0 < L) (u : PhysicalL2) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (S (2 * x / L) * actualGapHeightE02_38 u x)) =
    ∑' n : ℤ, ENNReal.ofReal ((2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        S (2 * x / L) * actualGapHeightE02_38 u x) := by
  let f : ℝ → ℝ := fun x => S (2 * x / L) * actualGapHeightE02_38 u x
  have hfc : Continuous f :=
    (hS.comp ((continuous_const.mul continuous_id).div_const L)).mul
      (continuous_actualGapHeightE02_38 u)
  have hf0 : ∀ x, 0 ≤ f x := fun x =>
    mul_nonneg (hS0 _) (actualGapHeightE02_38_nonneg u x)
  let G : ℤ → Set ℝ := fun n =>
    Ioo (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)
  have hlev (n : ℤ) (x : ℝ) (hx : x ∈ G n) :
      actualQuasimomentumRealPartE02_38 u x = (n : ℝ) * Real.pi := by
    have hmem : x ∈ Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n) :=
      ⟨hx.1.le, hx.2.le⟩
    rwa [← (actualGapLevelSet_eq_Icc_E02_38 u n).2] at hmem
  have hdisj : Pairwise (Function.onFun Disjoint G) := by
    intro n m hnm
    refine Set.disjoint_left.mpr fun x hn hm => hnm ?_
    have he : (n : ℝ) = m :=
      mul_right_cancel₀ Real.pi_ne_zero ((hlev n x hn).symm.trans (hlev m x hm))
    exact_mod_cast he
  have hsupp : (fun x => ENNReal.ofReal (f x)).support ⊆ ⋃ n, G n := by
    intro x hx
    have hv : actualGapHeightE02_38 u x ≠ 0 := by
      intro hv
      apply hx
      simp only [f, hv, mul_zero, ENNReal.ofReal_zero]
    obtain ⟨n, hn⟩ := actualGapHeight_mem_gap_of_ne_zero_E02_38 u x hv
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hdec : (∫⁻ x, ENNReal.ofReal (f x)) =
      ∑' n, ∫⁻ x in G n, ENNReal.ofReal (f x) := by
    rw [← setLIntegral_eq_of_support_subset hsupp,
      lintegral_iUnion (fun _ => measurableSet_Ioo) hdisj]
  have hterm (n : ℤ) : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x in G n, ENNReal.ofReal (f x)) =
      ENNReal.ofReal ((2 / (Real.pi * L)) *
        ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n), f x) := by
    have hi : IntegrableOn f (G n) :=
      hfc.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (actualGapLower_le_upper38' u n),
      ← ENNReal.ofReal_mul (by positivity)]
  change ENNReal.ofReal (2 / (Real.pi * L)) * (∫⁻ x, ENNReal.ofReal (f x)) = _
  rw [hdec, ← ENNReal.tsum_mul_left]
  exact tsum_congr hterm

/-- Finiteness is equivalent to real summability of the nonnegative gap
energies; a divergent real tsum is never used as the spectral energy. -/
theorem spectral_gap_summable_iff (S : ℝ → ℝ) (hS : Continuous S)
    (hS0 : ∀ r, 0 ≤ S r) (L : ℝ) (hL : 0 < L) (u : PhysicalL2) :
    (ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (S (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) ↔
    Summable (fun n : ℤ => (2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        S (2 * x / L) * actualGapHeightE02_38 u x) := by
  have hg0 (n : ℤ) : 0 ≤ (2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        S (2 * x / L) * actualGapHeightE02_38 u x := by
    apply mul_nonneg (by positivity)
    exact intervalIntegral.integral_nonneg (actualGapLower_le_upper38' u n)
      (fun x _ => mul_nonneg (hS0 _) (actualGapHeightE02_38_nonneg u x))
  rw [spectral_gap_decomposition S hS hS0 L hL u]
  constructor
  · intro h
    exact (ENNReal.summable_toReal h).congr (fun n => ENNReal.toReal_ofReal (hg0 n))
  · intro h
    rw [← ENNReal.ofReal_tsum_of_nonneg hg0 h]
    exact ENNReal.ofReal_ne_top

/-- Once the full spectral density is integrable, the genuine real gap
energies have the full integral as their sum, on an arbitrary L² field. -/
theorem spectral_gap_hasSum_of_integrable (S : ℝ → ℝ) (hS : Continuous S)
    (hS0 : ∀ r, 0 ≤ S r) (L : ℝ) (hL : 0 < L) (u : PhysicalL2)
    (hi : Integrable (fun x => S (2 * x / L) * actualGapHeightE02_38 u x)) :
    HasSum (fun n : ℤ => (2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        S (2 * x / L) * actualGapHeightE02_38 u x)
      ((2 / (Real.pi * L)) * ∫ x : ℝ, S (2 * x / L) * actualGapHeightE02_38 u x) := by
  have hf0 (x : ℝ) : 0 ≤ S (2 * x / L) * actualGapHeightE02_38 u x :=
    mul_nonneg (hS0 _) (actualGapHeightE02_38_nonneg u x)
  have hE : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (S (2 * x / L) * actualGapHeightE02_38 u x)) =
      ENNReal.ofReal ((2 / (Real.pi * L)) *
        ∫ x : ℝ, S (2 * x / L) * actualGapHeightE02_38 u x) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hf0),
      ← ENNReal.ofReal_mul (by positivity)]
  have hs := (spectral_gap_summable_iff S hS hS0 L hL u).mp
    (hE ▸ ENNReal.ofReal_ne_top)
  have hdec := spectral_gap_decomposition S hS hS0 L hL u
  have hg0 (n : ℤ) : 0 ≤ (2 / (Real.pi * L)) *
      ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
        S (2 * x / L) * actualGapHeightE02_38 u x :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (actualGapLower_le_upper38' u n) (fun x _ => hf0 x))
  rw [hE, ← ENNReal.ofReal_tsum_of_nonneg hg0 hs] at hdec
  have heq := congrArg ENNReal.toReal hdec
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (integral_nonneg hf0)),
    ENNReal.toReal_ofReal (tsum_nonneg hg0)] at heq
  rw [heq]
  exact hs.hasSum


/-- The source's LOWER gap comparison, with one positive constant before
all H¹ fields in the ball and every label, including zero and closed gaps. -/
theorem convex_reference_gap_lower_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (B : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (u : PhysicalL2)
      (hu : SobolevSquareSummable 1 (physicalFourier u)),
      ‖physicalSobolevL2 1 u hu‖ ≤ B → ∀ n : ℤ,
      c * (evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ≤
        (2 / Real.pi) * ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
          evenSeries σ (2 * x) * actualGapHeightE02_38 u x := by
  obtain ⟨BS, η, hσW⟩ := hσ
  obtain ⟨K, hK, hloc⟩ := actualGapLocalization_allU_E02_38 (max 1 B) (le_max_left _ _)
  obtain ⟨_, c, _, hc, hsymbol⟩ :=
    convex_symbol_localization_lattice hp hb hσW (2 * K) (by positivity)
  have hS : Continuous (evenSeries σ) :=
    continuous_evenSeries_convex (lt_trans zero_lt_two hp) ⟨BS, η, hσW⟩
  refine ⟨c, hc, fun u hu hB n => ?_⟩
  have hnear := hloc u hu (hB.trans (le_max_right _ _)) n
  have hsym (x : ℝ)
      (hx : x ∈ Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) :
      c * evenSeries σ (2 * Real.pi * n) ≤ evenSeries σ (2 * x) := by
    apply (hsymbol n (2 * x) ?_).2
    change |2 * x - 2 * Real.pi * n| ≤ (2 * K) / japaneseBracket n
    rw [show 2 * x - 2 * Real.pi * n = 2 * (x - (n : ℝ) * Real.pi) by ring,
      abs_mul, abs_two]
    calc
      2 * |x - (n : ℝ) * Real.pi| ≤ 2 * (K / japaneseBracket n) :=
        mul_le_mul_of_nonneg_left (hnear x hx) (by norm_num)
      _ = (2 * K) / japaneseBracket n := by ring
  have hh := continuous_actualGapHeightE02_38 u
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun x => (c * evenSeries σ (2 * Real.pi * n)) * actualGapHeightE02_38 u x)
    (g := fun x => evenSeries σ (2 * x) * actualGapHeightE02_38 u x)
    (actualGapLower_le_upper38' u n)
    ((continuous_const.mul hh).intervalIntegrable
      (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n))
    (((hS.comp (continuous_const.mul continuous_id)).mul hh).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_right (hsym x hx) (actualGapHeightE02_38_nonneg u x))
  have h := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / Real.pi)
  rw [intervalIntegral.integral_const_mul] at h
  unfold actualGapActionAllE02_38
  convert h using 1
  ring

/-- Finite spectral energy on an arbitrary H¹ field gives the weighted
ACTION sum, absolute remainder convergence and the exact identity. No
Birkhoff input, finite-gap support or smooth representative is assumed.
This does not assert that finite spectral energy alone implies H¹. -/
theorem convex_reference_energy_identity_h1 {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (u : PhysicalL2) (hu : SobolevSquareSummable 1 (physicalFourier u))
    (henergy : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) 1 u n|) ∧
    (ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) +
        remainderLFP (evenSeries σ) 1 u := by
  have hS := continuous_evenSeries_convex (lt_trans zero_lt_two hp) hσ
  have hS0 (x : ℝ) := (IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ x).le
  let g : ℤ → ℝ := fun n => (2 / Real.pi) *
    ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
      evenSeries σ (2 * x) * actualGapHeightE02_38 u x
  let A : ℤ → ℝ := fun n => evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n
  have hgs : Summable g := by
    simpa only [mul_one, div_one] using
      (spectral_gap_summable_iff (evenSeries σ) hS hS0 1 zero_lt_one u).mp
        (by simpa only [mul_one, div_one] using henergy)
  have hg0 (n : ℤ) : 0 ≤ g n :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (actualGapLower_le_upper38' u n)
      (fun x _ => mul_nonneg (hS0 _) (actualGapHeightE02_38_nonneg u x)))
  have hA0 (n : ℤ) : 0 ≤ A n := by
    apply mul_nonneg (hS0 _)
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (actualGapLower_le_upper38' u n) (fun x _ => actualGapHeightE02_38_nonneg u x))
  obtain ⟨c, hc, hcmp⟩ := convex_reference_gap_lower_bound hp hb hσ ‖physicalSobolevL2 1 u hu‖
  have hAs : Summable A := Summable.of_nonneg_of_le hA0
    (fun n => (le_div_iff₀ hc).mpr (by
      calc A n * c = c * A n := mul_comm _ _
           _ ≤ g n := hcmp u hu le_rfl n)) (hgs.div_const c)
  have hterm (n : ℤ) : remainderTermFP (evenSeries σ) 1 u n = g n - A n := by
    rw [remainderTerm_eq _ hS]
    simp only [mul_one, div_one, g, A, actualGapActionAllE02_38]
  have hrs : Summable (fun n => remainderTermFP (evenSeries σ) 1 u n) :=
    (hgs.sub hAs).congr (fun n => (hterm n).symm)
  refine ⟨hAs, hrs.abs, ?_⟩
  have hdec := spectral_gap_decomposition (evenSeries σ) hS hS0 1 zero_lt_one u
  simp only [mul_one, div_one] at hdec
  rw [hdec, ← ENNReal.ofReal_tsum_of_nonneg hg0 hgs,
    ENNReal.toReal_ofReal (tsum_nonneg hg0)]
  unfold remainderLFP
  rw [← hAs.tsum_add hrs]
  apply tsum_congr
  intro n
  rw [hterm n]
  dsimp only [A]
  ring


/-- Exact positive-period version on a general H¹ unit class. The physical
action is `L⁻¹ I_n`, the vacuum frequency is `2πn/L`, and the energy factor
is `2/(πL)`. No smooth representative or finite support is assumed. -/
theorem physical_convex_reference_energy_identity_h1 {p b : ℝ}
    (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (henergy : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      (L⁻¹ * actualGapActionAllE02_38 u n)) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L u n|) ∧
    (ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * actualGapActionAllE02_38 u n)) + remainderLFP (evenSeries σ) L u := by
  obtain ⟨B, η, hσW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hσW⟩
  let σ₁ := CP7PhysicalPeriodProbe.scaledCoefficients L σ
  have hscale := convexReference_physical_period L hL p b hp hb σ B η hσW
  have hσ₁ : IsConvexReference p (b / L) σ₁ := ⟨B / L, η / L, hscale.2.1⟩
  have he (r : ℝ) : evenSeries σ₁ r = L⁻¹ * evenSeries σ (r / L) := hscale.1 r
  have hENN : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ₁ (2 * x) * actualGapHeightE02_38 u x)) =
      ENNReal.ofReal (2 / (Real.pi * L)) *
        (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) := by
    simp_rw [he, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have hA : (fun n : ℤ => evenSeries σ₁ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) =
      fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * actualGapActionAllE02_38 u n) := by
    funext n
    rw [he]
    ring
  have h := convex_reference_energy_identity_h1 hp (div_pos hb hL) hσ₁ u hu
    (by rw [hENN]; exact henergy)
  rw [hENN, hA] at h
  simpa only [σ₁, remainderLFP, remainderTerm_scaledCoefficients hp hσ L hL] using h


/-- The SAME general H¹ finite-energy identity in the actual Birkhoff
coordinates. Its sole external premise is the COMPLETE approved IN-BIRKHOFF
statement. This supporting command does not certify that input or FP-03. -/
theorem physical_energy_identity_birkhoff_h1_conditional
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : PhysicalL2)
    (hu : SobolevSquareSummable 1 (physicalFourier u))
    (henergy : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      (L⁻¹ * ‖physicalBirkhoff u n‖ ^ 2)) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L u n|) ∧
    (ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * ‖physicalBirkhoff u n‖ ^ 2)) + remainderLFP (evenSeries σ) L u := by
  have h := physical_convex_reference_energy_identity_h1 hp hb hσ L hL u hu henergy
  have hact := hBirkhoff.2.2.2.2.2.2.1
  simpa only [← hact] using h

/-- For each actual L² field, all labelled gaps lie in a bounded displacement
of their vacuum labels. No Sobolev regularity is assumed. This weaker,
field-dependent localization suffices for the finite-energy comparison. -/
theorem l2_gap_displacement_bound (u : PhysicalL2) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℤ, ∀ x ∈
      Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n),
      |x - (n : ℝ) * Real.pi| ≤ K := by
  obtain ⟨R, hR, htail⟩ := actualQuasimomentumBoundaryE02_38_sub_le u 1 zero_lt_one
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_actualQuasimomentumBoundaryE02_38 u).sub
      Complex.continuous_ofReal).continuousOn (s := Icc (-R) R)
  refine ⟨max 1 C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n x hx => ?_⟩
  have hlev : actualQuasimomentumRealPartE02_38 u x = (n : ℝ) * Real.pi := by
    have hm := hx
    rwa [← (actualGapLevelSet_eq_Icc_E02_38 u n).2] at hm
  have hre : |x - (n : ℝ) * Real.pi| ≤
      ‖actualQuasimomentumBoundaryE02_38 u x - (x : ℂ)‖ := by
    have h := Complex.abs_re_le_norm (actualQuasimomentumBoundaryE02_38 u x - (x : ℂ))
    change (actualQuasimomentumBoundaryE02_38 u x).re = (n : ℝ) * Real.pi at hlev
    simpa only [Complex.sub_re, Complex.ofReal_re, hlev, abs_sub_comm] using h
  apply hre.trans
  by_cases hlarge : R ≤ |x|
  · exact (htail x hlarge).trans (le_max_left _ _)
  · have hxR : x ∈ Icc (-R) R := by
      have := abs_le.mp (le_of_lt (lt_of_not_ge hlarge))
      exact this
    exact (hC x hxR).trans (le_max_right _ _)

/-- A signed convex reference has globally Lipschitz logarithm. Its positive
lower symbol bound is retained; positivity of individual coefficients is not
used. This is the coarse form of the source logarithmic-derivative argument. -/
theorem convex_reference_log_lipschitz {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r t : ℝ,
      |Real.log (evenSeries σ t) - Real.log (evenSeries σ r)| ≤ C * |t - r| := by
  obtain ⟨B, η, hW⟩ := hσ
  have hp0 : 0 < p := lt_trans zero_lt_two hp
  have hpos := IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩
  have hd := (contDiff_evenSeries σ (summable_abs_mul_pow_of_bound hp0 σ hW.2.2.1)).differentiable
    (by simp)
  obtain ⟨C, hC, hder⟩ := convex_symbol_logderiv_bound hp hb hW
  have he : -(1 - 2 / p) ≤ 0 := by
    have := (div_le_one hp0).mpr hp.le
    linarith only [this]
  have hgd (x : ℝ) : HasDerivAt (fun r => Real.log (evenSeries σ r))
      (deriv (evenSeries σ) x / evenSeries σ x) x :=
    (hd x).hasDerivAt.log (hpos x).ne'
  have hbound (x : ℝ) : |deriv (fun r => Real.log (evenSeries σ r)) x| ≤ C := by
    rw [(hgd x).deriv, abs_div, abs_of_pos (hpos x)]
    apply (div_le_iff₀ (hpos x)).mpr
    calc |deriv (evenSeries σ) x| ≤
        C * evenSeries σ x * (Real.sqrt (1 + x ^ 2)) ^ (-(1 - 2 / p)) := hder x
      _ ≤ C * evenSeries σ x := mul_le_of_le_one_right
        (mul_nonneg hC (hpos x).le)
        (Real.rpow_le_one_of_one_le_of_nonpos
          (Real.one_le_sqrt.mpr (by nlinarith only [sq_nonneg x])) he)
  refine ⟨C, hC, fun r t => ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun r => Real.log (evenSeries σ r)) (s := univ) (C := C)
    (fun x _ => (hgd x).differentiableAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hbound x)
    convex_univ (mem_univ r) (mem_univ t)
  simpa only [Real.norm_eq_abs] using h

/-- Lower gap comparison for EVERY actual L² field, with a field-dependent
positive constant. This avoids assuming H¹ when starting from finite energy. -/
theorem convex_reference_l2_gap_lower_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ) (u : PhysicalL2) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℤ,
      c * (evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ≤
        (2 / Real.pi) * ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
          evenSeries σ (2 * x) * actualGapHeightE02_38 u x := by
  obtain ⟨K, hK, hnear⟩ := l2_gap_displacement_bound u
  obtain ⟨C, hC, hlog⟩ := convex_reference_log_lipschitz hp hb hσ
  let c := Real.exp (-(C * (2 * K)))
  have hS := continuous_evenSeries_convex (lt_trans zero_lt_two hp) hσ
  have hpos := IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ
  refine ⟨c, Real.exp_pos _, fun n => ?_⟩
  have hsym (x : ℝ)
      (hx : x ∈ Icc (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) :
      c * evenSeries σ (2 * Real.pi * n) ≤ evenSeries σ (2 * x) := by
    have hdist : |2 * x - 2 * Real.pi * n| ≤ 2 * K := by
      rw [show 2 * x - 2 * Real.pi * n = 2 * (x - (n : ℝ) * Real.pi) by ring,
        abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (hnear n x hx) (by norm_num)
    have h := (hlog (2 * Real.pi * n) (2 * x)).trans
      (mul_le_mul_of_nonneg_left hdist hC)
    have hlo := (abs_le.mp h).1
    have hexp := Real.exp_le_exp.mpr
      (show -(C * (2 * K)) + Real.log (evenSeries σ (2 * Real.pi * n)) ≤
        Real.log (evenSeries σ (2 * x)) by linarith only [hlo])
    rwa [Real.exp_add, Real.exp_log (hpos _), Real.exp_log (hpos _)] at hexp
  have hh := continuous_actualGapHeightE02_38 u
  have hmono := intervalIntegral.integral_mono_on (μ := volume)
    (f := fun x => (c * evenSeries σ (2 * Real.pi * n)) * actualGapHeightE02_38 u x)
    (g := fun x => evenSeries σ (2 * x) * actualGapHeightE02_38 u x)
    (actualGapLower_le_upper38' u n)
    ((continuous_const.mul hh).intervalIntegrable _ _)
    (((hS.comp (continuous_const.mul continuous_id)).mul hh).intervalIntegrable _ _)
    (fun x hx => mul_le_mul_of_nonneg_right (hsym x hx) (actualGapHeightE02_38_nonneg u x))
  have h := mul_le_mul_of_nonneg_left hmono (by positivity : 0 ≤ 2 / Real.pi)
  rw [intervalIntegral.integral_const_mul] at h
  unfold actualGapActionAllE02_38
  convert h using 1
  ring

/-- Exact spectral energy split on EVERY L² field of finite reference energy.
Neither Sobolev regularity nor finite-dimensional support is a premise.
Finiteness is stated in ENNReal before any real infinite sum is used. -/
theorem convex_reference_energy_identity_l2 {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (u : PhysicalL2)
    (henergy : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) 1 u n|) ∧
    (ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) +
        remainderLFP (evenSeries σ) 1 u := by
  have hS := continuous_evenSeries_convex (lt_trans zero_lt_two hp) hσ
  have hS0 (x : ℝ) := (IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ x).le
  let g : ℤ → ℝ := fun n => (2 / Real.pi) *
    ∫ x in (actualGapLowerAllE02_38 u n)..(actualGapUpperAllE02_38 u n),
      evenSeries σ (2 * x) * actualGapHeightE02_38 u x
  let A : ℤ → ℝ := fun n => evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n
  have hgs : Summable g := by
    simpa only [mul_one, div_one] using
      (spectral_gap_summable_iff (evenSeries σ) hS hS0 1 zero_lt_one u).mp
        (by simpa only [mul_one, div_one] using henergy)
  have hg0 (n : ℤ) : 0 ≤ g n :=
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (actualGapLower_le_upper38' u n)
      (fun x _ => mul_nonneg (hS0 _) (actualGapHeightE02_38_nonneg u x)))
  have hA0 (n : ℤ) : 0 ≤ A n := by
    apply mul_nonneg (hS0 _)
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
      (actualGapLower_le_upper38' u n) (fun x _ => actualGapHeightE02_38_nonneg u x))
  obtain ⟨c, hc, hcmp⟩ := convex_reference_l2_gap_lower_bound hp hb hσ u
  have hAs : Summable A := Summable.of_nonneg_of_le hA0
    (fun n => (le_div_iff₀ hc).mpr (by
      calc A n * c = c * A n := mul_comm _ _
           _ ≤ g n := hcmp n)) (hgs.div_const c)
  have hterm (n : ℤ) : remainderTermFP (evenSeries σ) 1 u n = g n - A n := by
    rw [remainderTerm_eq _ hS]
    simp only [mul_one, div_one, g, A, actualGapActionAllE02_38]
  have hrs : Summable (fun n => remainderTermFP (evenSeries σ) 1 u n) :=
    (hgs.sub hAs).congr (fun n => (hterm n).symm)
  refine ⟨hAs, hrs.abs, ?_⟩
  have hdec := spectral_gap_decomposition (evenSeries σ) hS hS0 1 zero_lt_one u
  simp only [mul_one, div_one] at hdec
  rw [hdec, ← ENNReal.ofReal_tsum_of_nonneg hg0 hgs,
    ENNReal.toReal_ofReal (tsum_nonneg hg0)]
  unfold remainderLFP
  rw [← hAs.tsum_add hrs]
  apply tsum_congr
  intro n
  rw [hterm n]
  dsimp only [A]
  ring


/-- Exact period-L spectral energy split on the unrestricted finite-energy
L² carrier, retaining physical action L⁻¹ I_n and factor 2/(πL). -/
theorem physical_convex_reference_energy_identity_l2 {p b : ℝ}
    (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : PhysicalL2)
    (henergy : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      (L⁻¹ * actualGapActionAllE02_38 u n)) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L u n|) ∧
    (ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * actualGapActionAllE02_38 u n)) + remainderLFP (evenSeries σ) L u := by
  obtain ⟨B, η, hσW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hσW⟩
  let σ₁ := CP7PhysicalPeriodProbe.scaledCoefficients L σ
  have hscale := convexReference_physical_period L hL p b hp hb σ B η hσW
  have hσ₁ : IsConvexReference p (b / L) σ₁ := ⟨B / L, η / L, hscale.2.1⟩
  have he (r : ℝ) : evenSeries σ₁ r = L⁻¹ * evenSeries σ (r / L) := hscale.1 r
  have hENN : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ₁ (2 * x) * actualGapHeightE02_38 u x)) =
      ENNReal.ofReal (2 / (Real.pi * L)) *
        (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) := by
    simp_rw [he, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  have hA : (fun n : ℤ => evenSeries σ₁ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) =
      fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * actualGapActionAllE02_38 u n) := by
    funext n
    rw [he]
    ring
  have h := convex_reference_energy_identity_l2 hp (div_pos hb hL) hσ₁ u
    (by rw [hENN]; exact henergy)
  rw [hENN, hA] at h
  simpa only [σ₁, remainderLFP, remainderTerm_scaledCoefficients hp hσ L hL] using h


/-- The unrestricted finite-energy identity in the SAME actual Birkhoff
coordinates, conditional only on the COMPLETE approved IN-BIRKHOFF command. -/
theorem physical_energy_identity_birkhoff_l2_conditional
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (hL : 0 < L) (u : PhysicalL2)
    (henergy : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) *
      (L⁻¹ * ‖physicalBirkhoff u n‖ ^ 2)) ∧
    Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L u n|) ∧
    (ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x))).toReal =
      (∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) *
        (L⁻¹ * ‖physicalBirkhoff u n‖ ^ 2)) + remainderLFP (evenSeries σ) L u := by
  have h := physical_convex_reference_energy_identity_l2 hp hb hσ L hL u henergy
  have hact := hBirkhoff.2.2.2.2.2.2.1
  simpa only [← hact] using h

open NlsGge.InfiniteVolume NlsGge.Schur NlsGge.Sobolev38
open NlsGge.ThirdConsultation.PDE
open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive

/-- Finite reference spectral energy places the SAME initially arbitrary L²
field in the weighted field carrier and in every Sobolev space. Only the
COMPLETE approved weighted and ordinary Birkhoff interfaces are conditional
inputs. Regularity, weighted membership and the inverse identification are
conclusions, never additional hypotheses. -/
theorem finite_spectral_energy_weighted_carrier_conditional
    (hWeighted : type_of% @weighted_birkhoff_smoothing)
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (u : PhysicalL2)
    (henergy : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    (∃ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1,
      convexEField hp hb hσ s x = u) ∧
    ∀ r : ℝ, SobolevSquareSummable r (physicalFourier u) := by
  have hA := (convex_reference_energy_identity_l2 hp hb hσ u henergy).1
  have hact := hBirkhoff.2.2.2.2.2.2.1
  let w := fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq 1 n)
  have hw0 (n : ℤ) : 0 ≤ w n := (convexEWeight (lt_trans zero_lt_two hp) hσ s).pos _ |>.le
  have hw (n : ℤ) : w n = evenSeries σ (2 * Real.pi * n) * japaneseBracket n ^ (-2 * s) :=
    congrFun (convexEWeight_eq (lt_trans zero_lt_two hp) hσ
      (convexRateData hp hb hσ) (fun _ => rfl) s) n
  have hzsum : Summable (fun n : ℤ => w n * ‖physicalBirkhoff u n‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun n => mul_nonneg (hw0 n) (sq_nonneg _)) _ hA
    intro n
    rw [hw, hact]
    have hS0 := (IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hσ
      (2 * Real.pi * n)).le
    have hI0 : 0 ≤ actualGapActionAllE02_38 u n := by rw [← hact]; positivity
    have hdecay : japaneseBracket n ^ (-2 * s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (japaneseBracket_one_le n) (by linarith only [hs1])
    calc (evenSeries σ (2 * Real.pi * n) * japaneseBracket n ^ (-2 * s)) *
          actualGapActionAllE02_38 u n =
          (evenSeries σ (2 * Real.pi * n) * actualGapActionAllE02_38 u n) *
            japaneseBracket n ^ (-2 * s) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg hS0 hI0) hdecay
  let z : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ s) 1 :=
    ⟨(physicalBirkhoff u : ℤ → ℂ), (weightedCoordinates_mem_l2_iff w hw0 _).mpr hzsum⟩
  obtain ⟨⟨T, Tinv, _hT, hTinv, _hTa, _hTia, _hl, _hr⟩, _⟩ :=
    hWeighted hp hb hσ hs1 hs2
  let x := Tinv z
  have hz0 : (z : ℤ → ℂ) ∈ seqSobolev38 0 := convexE_mem_seqSobolev hp hb hσ s 0 z
  have hzu : seqToLp38 (z : ℤ → ℂ) hz0 = physicalBirkhoff u := by rfl
  have hxu : convexEField hp hb hσ s x = u := by
    apply fourierSeq38_injective
    rw [fourierSeq_convexEField]
    change (Tinv z : ℤ → ℂ) = fourierSeq38 u
    funext n
    rw [hTinv, actualTinv38_of_mem _ hz0, hzu]
    exact congrFun (congrArg fourierSeq38 (hBirkhoff.1.1 u)) n
  refine ⟨⟨x, hxu⟩, fun r => ?_⟩
  apply (fourierSeq38_mem_iff r u).mp
  rw [← hxu, fourierSeq_convexEField]
  exact convexE_mem_seqSobolev hp hb hσ s r x

/-- The absolute-coefficient spectral energy is an extended nonnegative sum
of its moments on every L² field, before assuming finiteness or regularity.
This is Tonelli, so no divergent real sum is assigned an energy value. -/
theorem absolute_spectral_energy_eq_tsum {p b : ℝ} (hp : 2 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (_hL : 0 < L) (u : PhysicalL2) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal
        (evenSeries (fun j => |σ j|) (2 * x / L) * actualGapHeightE02_38 u x)) =
    ∑' j : ℕ, ENNReal.ofReal |σ j| *
      (ENNReal.ofReal (2 / (Real.pi * L)) *
        ∫⁻ x : ℝ, ENNReal.ofReal ((2 * x / L) ^ (2 * j) * actualGapHeightE02_38 u x)) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hsum (r : ℝ) : Summable (fun j => |σ j| * r ^ (2 * j)) :=
    evenSeries_summable_of_bound (lt_trans zero_lt_two hp)
      (fun j => by simpa only [abs_abs] using hW.2.2.1 j) r
  have hpow (x : ℝ) (j : ℕ) : 0 ≤ (2 * x / L) ^ (2 * j) := by
    rw [pow_mul]; positivity
  have hpt (x : ℝ) :
      ENNReal.ofReal (evenSeries (fun j => |σ j|) (2 * x / L) * actualGapHeightE02_38 u x) =
      ∑' j : ℕ, ENNReal.ofReal |σ j| *
        ENNReal.ofReal ((2 * x / L) ^ (2 * j) * actualGapHeightE02_38 u x) := by
    unfold evenSeries
    rw [← tsum_mul_right, ENNReal.ofReal_tsum_of_nonneg
      (fun j => mul_nonneg (mul_nonneg (abs_nonneg _) (hpow x j))
        (actualGapHeightE02_38_nonneg u x)) ((hsum _).mul_right _)]
    apply tsum_congr
    intro j
    rw [mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
  simp_rw [hpt]
  rw [lintegral_tsum]
  · simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro j
    ring
  · intro j
    exact (measurable_const.mul
      (ENNReal.measurable_ofReal.comp
        ((((continuous_const.mul continuous_id).div_const L).pow _).mul
          (continuous_actualGapHeightE02_38 u)).measurable)).aemeasurable

/-- Finite absolute-coefficient spectral energy controls the reference energy
on the entire actual L² carrier. No regularity, smoothness or assumed energy
identity is included in the premise. -/
theorem finite_reference_energy_of_absolute_spectral_energy {p b : ℝ} (hp : 2 < p)
    {σ : ℕ → ℝ} (hσ : IsConvexReference p b σ)
    (L : ℝ) (_hL : 0 < L) (u : PhysicalL2)
    (habs : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal
        (evenSeries (fun j => |σ j|) (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤ := by
  obtain ⟨B, η, hW⟩ := hσ
  have hle (r : ℝ) : evenSeries σ r ≤ evenSeries (fun j => |σ j|) r := by
    apply (evenSeries_summable_of_bound (lt_trans zero_lt_two hp) hW.2.2.1 r).tsum_le_tsum
      (fun j => mul_le_mul_of_nonneg_right (le_abs_self _) (by rw [pow_mul]; positivity))
      (evenSeries_summable_of_bound (lt_trans zero_lt_two hp)
        (fun j => by simpa only [abs_abs] using hW.2.2.1 j) r)
  apply ne_top_of_le_ne_top habs
  apply mul_le_mul le_rfl ?_ zero_le zero_le
  apply lintegral_mono
  intro x
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (hle _) (actualGapHeightE02_38_nonneg u x))

/-- At every positive period, finite spectral energy gives the weighted
carrier for the exact transported symbol and every Sobolev order. The same
actual field u is recovered; no prior H¹ or smooth representative is bound. -/
theorem finite_physical_spectral_energy_weighted_carrier_conditional
    (hWeighted : type_of% @weighted_birkhoff_smoothing)
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (u : PhysicalL2)
    (henergy : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    let σ₁ := CP7PhysicalPeriodProbe.scaledCoefficients L σ
    let hσ₁ : IsConvexReference p (b / L) σ₁ :=
      ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
    (∃ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1,
      convexEField hp (div_pos hb hL) hσ₁ s x = u) ∧
    ∀ r : ℝ, SobolevSquareSummable r (physicalFourier u) := by
  dsimp only
  have hscale := convexReference_physical_period L hL p b hp hb σ B η hσ
  let σ₁ := CP7PhysicalPeriodProbe.scaledCoefficients L σ
  have hσ₁ : IsConvexReference p (b / L) σ₁ := ⟨B / L, η / L, hscale.2.1⟩
  have he (r : ℝ) : evenSeries σ₁ r = L⁻¹ * evenSeries σ (r / L) := hscale.1 r
  have hENN : ENNReal.ofReal (2 / Real.pi) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ₁ (2 * x) * actualGapHeightE02_38 u x)) =
      ENNReal.ofReal (2 / (Real.pi * L)) *
        (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries σ (2 * x / L) * actualGapHeightE02_38 u x)) := by
    simp_rw [he, mul_assoc, ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  exact finite_spectral_energy_weighted_carrier_conditional hWeighted hBirkhoff
    hp (div_pos hb hL) hσ₁ hs1 hs2 u (by rw [hENN]; exact henergy)

/-- Realization of the unrestricted finite-absolute-SPECTRAL-energy carrier.
The initial datum is an arbitrary L² class. The same class has an actual
smooth physical-period representative and lies in every Sobolev space and
the weighted carrier. Identification with the absolute CHARGE series remains
a separate obligation; this does not redefine or certify the held FP-03. -/
theorem finite_absolute_spectral_energy_carrier_conditional
    (hWeighted : type_of% @weighted_birkhoff_smoothing)
    (hBirkhoff : type_of% actual_birkhoff_interface)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (B η : ℝ) (hσ : IsConvexReferenceWith p b σ B η)
    (L : ℝ) (hL : 0 < L) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (u : PhysicalL2)
    (habs : ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal
        (evenSeries (fun j => |σ j|) (2 * x / L) * actualGapHeightE02_38 u x)) ≠ ⊤) :
    let σ₁ := CP7PhysicalPeriodProbe.scaledCoefficients L σ
    let hσ₁ : IsConvexReference p (b / L) σ₁ :=
      ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hσ).2.1⟩
    (∃ x : WeightedCircle (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s) 1,
      convexEField hp (div_pos hb hL) hσ₁ s x = u) ∧
    (∀ r : ℝ, SobolevSquareSummable r (physicalFourier u)) ∧
    ∃ U : SmoothPeriodic L, CP7PhysicalPeriodProbe.unitL2 L U = u := by
  dsimp only
  have he := finite_reference_energy_of_absolute_spectral_energy hp ⟨B, η, hσ⟩ L hL u habs
  obtain ⟨hx, hall⟩ := finite_physical_spectral_energy_weighted_carrier_conditional
    hWeighted hBirkhoff hp hb B η hσ L hL hs1 hs2 u he
  obtain ⟨U, hU, hper, hUu⟩ := exists_smooth_rep38 u (fun m => hall m)
  let v : SmoothPeriodic 1 := ⟨SmoothField.ofContDiff U hU, hper⟩
  refine ⟨hx, hall, periodPhysicalize L hL v, ?_⟩
  rw [physical_unitL2_eq_smoothL2, periodUnitize_physicalize]
  exact hUu

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
