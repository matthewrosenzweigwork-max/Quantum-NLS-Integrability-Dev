import NlsGge.Signed.SpectralRemainderPhysicalClauses
import NlsGge.Signed.FourierPartialChargeSummability
import NlsGge.InfiniteVolume.Moments.ReferenceReservesChargeBridge
import NlsGge.InfiniteVolume.Moments.ReferenceReservesEnergyDecomposition

/-! R49 (FP-03 clause (4)/(5) input): in each of the three alternatives of the source (absolute charge energy
finite / finitely many Fourier modes / finite-gap) the full charge series of a smooth field is absolutely
summable.  Alternatives 2 and 3 come from the proved FP-02 `full_energy_partitions` (parts (a), (a')). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open MeasureTheory Filter Set
open NlsGge.Pilot NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe NlsGge.GKDefinitionDesign

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- A smooth field with finitely many nonzero Fourier modes is a Fourier plane field. -/
theorem smooth_eq_fourierPartial_of_finite {L : ℝ} (hL : 0 < L) (u : SmoothPeriodic L)
    (hfin : {n : ℤ | smoothFourierCoefficients L u n ≠ 0}.Finite) :
    ∃ N : ℕ, u.val.toFun = fourierPartial L N (smoothFourierCoefficients L u) := by
  classical
  refine ⟨hfin.toFinset.sup Int.natAbs, ?_⟩
  set N := hfin.toFinset.sup Int.natAbs with hN
  have hmem : ∀ n : ℤ, smoothFourierCoefficients L u n ≠ 0 → n ∈ NlsGge.Pilot.symmetricModes N := by
    intro n hn
    have : n.natAbs ≤ N := Finset.le_sup (f := Int.natAbs) (by simpa using hn)
    simp only [NlsGge.Pilot.symmetricModes, Finset.mem_Icc]
    omega
  have hcoef : smoothFourierCoefficients L (smoothPartial L hL N (smoothFourierCoefficients L u)) =
      smoothFourierCoefficients L u := by
    funext m
    rw [smoothPartial_fourier]
    by_cases h : m ∈ NlsGge.Pilot.symmetricModes N
    · simp [h]
    · have : smoothFourierCoefficients L u m = 0 := by
        by_contra hne; exact h (hmem m hne)
      simp [h, this]
  have hu := smoothFourierCoefficients_injective L hL hcoef
  exact ((congrArg (fun v : SmoothPeriodic L => v.val.toFun) hu).symm).trans rfl

/-- Absolute summability of the full charge series in all three alternatives. -/
theorem absolute_charge_of_alternatives {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (h : Summable (fun j : ℕ => |σ j * periodCharge j L u.val.toFun|) ∨
      {n : ℤ | smoothFourierCoefficients L u n ≠ 0}.Finite ∨
      NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) :
    Summable (fun j : ℕ => |σ j * periodCharge j L u.val.toFun|) := by
  have hfe := full_energy_partitions p b hp hb σ hσ 0 L hL
  rcases h with h | hfin | hfg
  · exact h
  · obtain ⟨N, hN⟩ := smooth_eq_fourierPartial_of_finite hL u hfin
    obtain ⟨M, hM, hbd⟩ := hfe.1 N (∑ i, ‖smoothFourierCoefficients L u (mode N i)‖)
    have hb' := hbd (fun i => smoothFourierCoefficients L u (mode N i)) le_rfl
    refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) (fun j => ?_) hM
    rw [hN, fourierPartial_eq_planeField]
    simpa using hb' j
  · have := hfe.2.2.1 u hfg
    simpa using this


/-- Finite absolute charge energy gives finite absolute spectral energy (extended-nonnegative Tonelli). -/
theorem habs_of_absolute_charge {p b : ℝ} (hp : 2 < p) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (U : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |σ j * periodCharge j L U.val.toFun|)) :
    ENNReal.ofReal (2 / (Real.pi * L)) *
      (∫⁻ x : ℝ, ENNReal.ofReal (evenSeries (fun j => |σ j|) (2 * x / L) *
        actualGapHeightE02_38 (unitL2 L U) x)) ≠ ⊤ := by
  rw [absolute_spectral_energy_eq_tsum hp hσ L hL (unitL2 L U)]
  have hQ : ∀ j, 0 ≤ periodCharge j L U.val.toFun := fun j => periodCharge_nonneg j L hL.le _
  have hnn : ∀ j, 0 ≤ |σ j| * periodCharge j L U.val.toFun := fun j => mul_nonneg (abs_nonneg _) (hQ j)
  have hsum : Summable (fun j => |σ j| * periodCharge j L U.val.toFun) :=
    habs.congr fun j => by rw [abs_mul, abs_of_nonneg (hQ j)]
  have : ∀ j : ℕ, ENNReal.ofReal |σ j| * (ENNReal.ofReal (2 / (Real.pi * L)) *
      ∫⁻ x : ℝ, ENNReal.ofReal ((2 * x / L) ^ (2 * j) * actualGapHeightE02_38 (unitL2 L U) x)) =
      ENNReal.ofReal (|σ j| * periodCharge j L U.val.toFun) := fun j => by
    rw [physical_charge_extended_moment L hL U j, ← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [tsum_congr this, ← ENNReal.ofReal_tsum_of_nonneg hnn hsum]
  exact ENNReal.ofReal_ne_top

/-- Reverse termwise weight comparison (physical weight ≤ `K'` × weight of the rescaled reference). -/
theorem phys_term_ge {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs : 0 < s) (L : ℝ) (hL : 0 < L)
    (hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L sc)) (n : ℤ) (z : ℂ) :
    (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) *
        ‖-((Real.sqrt L : ℂ)⁻¹ * z)‖ ^ 2 ≤
      (max 1 (L ^ 2 / (4 * Real.pi ^ 2))) ^ s *
        ((convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) * ‖z‖ ^ 2) := by
  have hSpos := IsConvexReference.evenSeries_pos (lt_trans zero_lt_two hp) hS
  have hS0 := hS
  obtain ⟨B, η, hW⟩ := hS0
  have hsc := (convexReference_physical_period L hL p b hp hb sc B η hW).1
  set M : ℝ := max 1 (L ^ 2 / (4 * Real.pi ^ 2)) with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM2 : L ^ 2 / (4 * Real.pi ^ 2) ≤ M := le_max_right _ _
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM1
  have hz : ‖-((Real.sqrt L : ℂ)⁻¹ * z)‖ ^ 2 = L⁻¹ * ‖z‖ ^ 2 := by
    rw [norm_neg, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hL.le]
  have hfreq1 : freq 1 n = 2 * Real.pi * n := by simp [freq]
  have hX : (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) =
      L⁻¹ * evenSeries sc (freq L n) * (1 + (n : ℝ) ^ 2) ^ (-s) := by
    show evenSeries (scaledCoefficients L sc) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s) = _
    rw [hsc, hfreq1]
    have h1 : 2 * Real.pi * (n : ℝ) / L = freq L n := rfl
    have h2 : 2 * Real.pi * (n : ℝ) / (2 * Real.pi) = n := by field_simp
    rw [h1, h2]
  have hY : (convexSobolevWeight (lt_trans zero_lt_two hp) hS s).toFun (freq L n) =
      evenSeries sc (freq L n) * (1 + (freq L n) ^ 2) ^ (-s) := rfl
  have hcM : 1 + (n : ℝ) ^ 2 ≤ M * (1 + (freq L n) ^ 2) := by
    have h3 : (n : ℝ) ^ 2 = L ^ 2 / (4 * Real.pi ^ 2) * (freq L n) ^ 2 := by
      simp only [freq]; field_simp; ring
    rw [h3]
    have h4 : L ^ 2 / (4 * Real.pi ^ 2) * (freq L n) ^ 2 ≤ M * (freq L n) ^ 2 :=
      mul_le_mul_of_nonneg_right hM2 (sq_nonneg _)
    nlinarith
  have hapos : 0 < 1 + (n : ℝ) ^ 2 := by positivity
  have hcpos : 0 < 1 + (freq L n) ^ 2 := by positivity
  have key : (1 + (freq L n) ^ 2) ^ (-s) ≤ M ^ s * (1 + (n : ℝ) ^ 2) ^ (-s) := by
    have h5 : (1 + (n : ℝ) ^ 2) ^ s ≤ M ^ s * (1 + (freq L n) ^ 2) ^ s := by
      rw [← Real.mul_rpow hM0.le hcpos.le]
      exact Real.rpow_le_rpow hapos.le hcM hs.le
    rw [Real.rpow_neg hapos.le, Real.rpow_neg hcpos.le]
    have hcs : 0 < (1 + (freq L n) ^ 2) ^ s := Real.rpow_pos_of_pos hcpos _
    have has : 0 < (1 + (n : ℝ) ^ 2) ^ s := Real.rpow_pos_of_pos hapos _
    have hMs : 0 < M ^ s := Real.rpow_pos_of_pos hM0 _
    calc ((1 + (freq L n) ^ 2) ^ s)⁻¹ = M ^ s * (M ^ s * (1 + (freq L n) ^ 2) ^ s)⁻¹ := by
          field_simp
      _ ≤ M ^ s * ((1 + (n : ℝ) ^ 2) ^ s)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ has h5) hMs.le
  rw [hX, hY, hz]
  have hSn : 0 ≤ evenSeries sc (freq L n) := (hSpos _).le
  calc evenSeries sc (freq L n) * (1 + (freq L n) ^ 2) ^ (-s) * (L⁻¹ * ‖z‖ ^ 2)
      = (L⁻¹ * evenSeries sc (freq L n) * ‖z‖ ^ 2) * (1 + (freq L n) ^ 2) ^ (-s) := by ring
    _ ≤ (L⁻¹ * evenSeries sc (freq L n) * ‖z‖ ^ 2) * (M ^ s * (1 + (n : ℝ) ^ 2) ^ (-s)) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = _ := by ring

/-- Finite absolute charge energy puts the field in the weighted carrier of the rescaled reference. -/
theorem carrier_summable_of_absolute {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (U : SmoothPeriodic L)
    (hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L σ))
    (habs : Summable (fun j : ℕ => |σ j * periodCharge j L U.val.toFun|)) :
    Summable (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) *
      ‖fourierSeq38 (unitL2 L U) n‖ ^ 2) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hW⟩
  have habs' := habs_of_absolute_charge hp hσ L hL U habs
  obtain ⟨⟨x, hx⟩, -⟩ := finite_absolute_spectral_energy_carrier_conditional @weighted_birkhoff_smoothing
    actual_birkhoff_interface hp hb B η hW L hL hs1 hs2 (unitL2 L U) habs'
  have : Fact (∀ n : ℤ, 0 < (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n)) :=
    ⟨fun n => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).pos _⟩
  have hcoe : (x : ℤ → ℂ) = fourierSeq38 (unitL2 L U) := by
    rw [← hx, fourierSeq_convexEField]
  have hsx := (weightedHilbert_hasSum
    (fun n : ℤ => (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n)) x).summable
  rwa [hcoe] at hsx

/-- Finite absolute charge energy puts the field in the physical weighted space. -/
theorem physical_weighted_of_absolute {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (U : SmoothPeriodic L)
    (habs : Summable (fun j : ℕ => |σ j * periodCharge j L U.val.toFun|)) :
    Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq L n) *
      ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (unitL2 L U) (-n))‖ ^ 2) := by
  obtain ⟨B, η, hW⟩ := hσ
  have hσ : IsConvexReference p b σ := ⟨B, η, hW⟩
  have hσ₁ : IsConvexReference p (b / L) (scaledCoefficients L σ) :=
    ⟨B / L, η / L, (convexReference_physical_period L hL p b hp hb σ B η hW).2.1⟩
  have hs0 : 0 < s := by linarith
  have hsx := carrier_summable_of_absolute hp hb hσ hs1 hs2 L hL U hσ₁ habs
  have hneg := (Equiv.neg ℤ).summable_iff.2 hsx
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg
    ((convexSobolevWeight (lt_trans zero_lt_two hp) hσ s).pos _).le (sq_nonneg _)) (fun n => ?_)
    (hneg.mul_left ((max 1 (L ^ 2 / (4 * Real.pi ^ 2))) ^ s))
  have h1 := phys_term_ge hp hb hσ hs0 L hL hσ₁ n (fourierSeq38 (unitL2 L U) (-n))
  have hev : (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 (-n)) =
      (convexEWeight (lt_trans zero_lt_two hp) hσ₁ s).toFun (freq 1 n) := by
    show evenSeries (scaledCoefficients L σ) (freq 1 (-n)) * (1 + (freq 1 (-n) / (2 * Real.pi)) ^ 2) ^ (-s) =
      evenSeries (scaledCoefficients L σ) (freq 1 n) * (1 + (freq 1 n / (2 * Real.pi)) ^ 2) ^ (-s)
    have hf : freq 1 (-n) = -(freq 1 n) := by simp [freq]
    rw [hf, NlsGge.Signed.WeightedAux.evenSeries_neg, neg_div, neg_sq]
  simp only [Function.comp, Equiv.neg_apply, hev]
  exact h1

/-- FP-03 clauses (4)-(5), physical period: the energy identity with its genuine-series conjuncts. -/
theorem physical_clause_four_five {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ}
    (hσ : IsConvexReference p b σ) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (hL : 0 < L) (u : SmoothPeriodic L)
    (h : Summable (fun j : ℕ => |σ j * periodCharge j L u.val.toFun|) ∨
      {n : ℤ | smoothFourierCoefficients L u n ≠ 0}.Finite ∨
      NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) :
    Summable (fun j : ℕ => |σ j * periodCharge j L u.val.toFun|) ∧
    Summable (fun n : ℤ => (convexSobolevWeight (lt_trans zero_lt_two hp) hσ s).toFun (freq L n) *
      ‖-((Real.sqrt L : ℂ)⁻¹ * fourierSeq38 (unitL2 L u) (-n))‖ ^ 2) ∧
    Summable (fun n : ℤ => evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n) ∧
    (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
        (evenSeries σ (2 * lam) - evenSeries σ (2 * Real.pi * n / L)) * physicalHeight L u lam)
        volume (gapLower L u n) (gapUpper L u n)) ∧
    Summable (fun n : ℤ => |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
        (evenSeries σ (2 * lam) - evenSeries σ (2 * Real.pi * n / L)) * physicalHeight L u lam|) ∧
    (∀ n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
        (evenSeries σ (2 * lam) - evenSeries σ (2 * Real.pi * n / L)) * physicalHeight L u lam =
      (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..(actualGapUpperAllE02_38 (unitL2 L u) n),
        (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 (unitL2 L u) x) ∧
    (∑' n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
        (evenSeries σ (2 * lam) - evenSeries σ (2 * Real.pi * n / L)) * physicalHeight L u lam) =
      remainderLFP (evenSeries σ) L (unitL2 L u) ∧
    ∑' j : ℕ, σ j * periodCharge j L u.val.toFun =
      ∑' n : ℤ, evenSeries σ (2 * Real.pi * n / L) * physicalAction L u n +
        ∑' n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries σ (2 * lam) - evenSeries σ (2 * Real.pi * n / L)) * physicalHeight L u lam := by
  have habs := absolute_charge_of_alternatives hp hb hσ L hL u h
  have hS' : Continuous (evenSeries σ) := by
    obtain ⟨BS, η, hσW⟩ := hσ
    exact (contDiff_evenSeries σ (summable_abs_mul_pow_of_bound (B := BS)
      (by linarith : 0 < p) σ hσW.2.2.1)).continuous
  obtain ⟨hA, hR, hE⟩ := physical_absolute_charge_energy_identity_conditional
    actual_birkhoff_interface hp hb hσ L hL u (habs.congr fun j => by
      rw [abs_mul, abs_of_nonneg (periodCharge_nonneg j L hL.le _)])
  have hser := physical_remainder_series_transport (evenSeries σ) hS' L hL u hR
  refine ⟨habs, physical_weighted_of_absolute hp hb hσ hs1 hs2 L hL u habs, hA,
    fun n => (physical_remainderTerm_transport (evenSeries σ) hS' L hL u n).1, hser.1,
    fun n => ?_, hser.2, ?_⟩
  · rw [(physical_remainderTerm_transport (evenSeries σ) hS' L hL u n).2]; rfl
  · rw [hser.2]; exact hE

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
