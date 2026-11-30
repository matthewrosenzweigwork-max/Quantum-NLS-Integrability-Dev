import NlsGge.InfiniteVolume.Moments.MO13Interface
import NlsGge.InfiniteVolume.Moments.MO13Base
import NlsGge.InfiniteVolume.Moments.MO13Helpers
import NlsGge.InfiniteVolume.Moments.MO13Discharge
import NlsGge.Signed.FiniteGapLimit
import NlsGge.Signed.FixedChargeRootFP06

/-! MO-13 (sonnet-b author, PROPOSED production module, unreviewed): conditional root `MO13Statement` and the final `all_index_reference_reserves_of_FP06`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap
open NlsGge.Signed.Periodic.FixedChargeRoot
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments.MO13Reserves

open NlsGge.InfiniteVolume.Moments

/-- MO-13 conditional on the exact named Props `FP04Statement`, `FP11Statement`, `MO13FourierSameZ`,
`MO13ExtensiveLower`. The conclusion is literally `MO13Statement` (the approved type). -/
theorem all_index_reference_reserves_of_inputs (hFP04 : FixedChargeRoot.FP04Statement) (hFP11 : FP11Statement)
    (hFour : MO13FourierSameZ) (hExt : MO13ExtensiveLower) : MO13Statement := by
  intro p b hp hb σ B η hσ
  intro d lower σj
  have hp0 : 0 < p := by linarith
  have hσe : IsConvexReference p b σ := ⟨B, η, hσ⟩
  have hσj_eq : ∀ j, σj j = decrementSeq p b σ j (η / 4) :=
    fun j => ReferenceReserves.singleton_decrement_eq p b σ η j
  have hdec := ReferenceReserves.uniform_reference_decrement hp hb hσ
  refine ⟨B + η / 4, fun j => ?_, ?_⟩
  · rw [hσj_eq j]; exact hdec j
  intro hS hSsub
  have gF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ), _ :=
    fun L hL P N => ReferenceReserves.fourier_partition_guards hp hb σ hσe P L hL N
  have hEF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
      CP7MO13Probe.FourierEnergySummable (CP7MO13Probe.coefficients σ P) L hL N :=
    fun L hL P N => (gF L hL P N).1
  have hPF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
      0 < CP7MO13Probe.fourierPartition (CP7MO13Probe.coefficients σ P) L hL N (hEF L hL P N) :=
    fun L hL P N => (gF L hL P N).2.1
  have hFF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
      CP7MO13Probe.fourierPartition (CP7MO13Probe.coefficients σ P) L hL N (hEF L hL P N) < ⊤ :=
    fun L hL P N => (gF L hL P N).2.2
  choose hEG hPG hFG using fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ) =>
    ReferenceReserves.finiteGap_partition_guards hp hb σ hσe P L hL Λ
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, ?_⟩
  intro νF νG
  -- base data
  choose μ0 hμ0 hdata using fun (L : ℝ) (hL : 0 < L) =>
    exists_base hFP11 p b hp hb σ B η hσ L hL
  have hσg : ∀ (L : ℝ) (hL : 0 < L),
      ∃ (hES : ∀ N, CP7FP11Probe.FourierEnergySummable σ L hL N)
        (hPS : ∀ N, 0 < CP7FP11Probe.fourierPartition σ L hL N (hES N))
        (hFS : ∀ N, CP7FP11Probe.fourierPartition σ L hL N (hES N) < ⊤)
        (hEG0 : ∀ Λ, FiniteGapEnergySummable σ L hL Λ)
        (hPG0 : ∀ Λ, 0 < finiteGapPartition σ L hL Λ (hEG0 Λ))
        (hFG0 : ∀ Λ, finiteGapPartition σ L hL Λ (hEG0 Λ) < ⊤), True := by
    intro L hL
    obtain ⟨a, b', c, d', e, f, -⟩ := hFP11 p b hp hb σ B η hσ L hL 0
    exact ⟨a, b', c, d', e, f, trivial⟩
  choose hES hPS hFS hEG0 hPG0 hFG0 _ using hσg
  have hD : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
      _ := fun L hL P => hdata L hL P (hES L hL) (hPS L hL) (hFS L hL)
        (fun N => (gF L hL P N).1) (fun N => (gF L hL P N).2.1) (fun N => (gF L hL P N).2.2)
        (hEG0 L hL) (hPG0 L hL) (hFG0 L hL) (hEG L hL P) (hPG L hL P) (hFG L hL P)
  -- FP-04 normalizers
  choose Z0 c0 hZ0pos hZ0le1 hc0 hbnd0 hZ0lim using fun (L : ℝ) (hL : 0 < L) =>
    ReferenceReserves.reference_finiteGap_normalizer_partial_of_FP04 hFP04 p b hp hb σ hσe L hL
  obtain ⟨-, Zsub, hZsub⟩ :=
    ReferenceReserves.all_index_decremented_finiteGap_normalizers_partial_of_FP04
      hFP04 p b hp hb σ B η hσ
  obtain ⟨C0, hC0, hC0b⟩ := hExt p b hp hb σ hσe
  obtain ⟨Cp, hCp, hlogp⟩ := ReferenceReserves.all_index_log_product hp hb hσ
  -- the canonical family and normalizers
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ L : ℝ, 0 < L → (ℕ →₀ ℝ) → Measure (SmoothPeriodic L),
      ∀ L hL P, μ L hL P = (μ0 L hL).tilted (fun u => -FiniteTiltsFP05.polyCharge P L u) :=
    ⟨fun L hL P => (μ0 L hL).tilted _, fun _ _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ∀ L : ℝ, 0 < L → (ℕ →₀ ℝ) → ℝ,
      ∀ L hL P, Z L hL P = Z0 L hL * ∫ u, Real.exp (-FiniteTiltsFP05.polyCharge P L u) ∂μ0 L hL :=
    ⟨fun L hL P => Z0 L hL * ∫ u, Real.exp (-FiniteTiltsFP05.polyCharge P L u) ∂μ0 L hL,
      fun _ _ _ => rfl⟩
  have hpc0 : ∀ L : ℝ, (fun u : SmoothPeriodic L =>
      -FiniteTiltsFP05.polyCharge (0 : ℕ →₀ ℝ) L u) = 0 := by
    intro L; funext u; simp [FiniteTiltsFP05.polyCharge]
  have hμ00 : ∀ (L : ℝ) (hL : 0 < L), μ L hL 0 = μ0 L hL := by
    intro L hL
    haveI := hμ0 L hL
    rw [hμ L hL 0, hpc0 L]
    exact tilted_zero _
  have hM0 : ∀ (L : ℝ) (hL : 0 < L),
      ∫ u, Real.exp (-FiniteTiltsFP05.polyCharge (0 : ℕ →₀ ℝ) L u) ∂μ0 L hL = 1 := by
    intro L hL
    haveI := hμ0 L hL
    have h : (fun u : SmoothPeriodic L => Real.exp (-FiniteTiltsFP05.polyCharge (0 : ℕ →₀ ℝ) L u)) =
        fun _ => 1 := by
      funext u; simp [FiniteTiltsFP05.polyCharge]
    rw [h]; simp
  -- one-monomial reserve moments, uniform in index
  have hmom : ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L → ∀ j : ℕ,
      Integrable (fun u : SmoothPeriodic L => Real.exp (d j * periodCharge j L u.val.toFun)) (μ0 L hL) ∧
      (∫ u, Real.exp (d j * periodCharge j L u.val.toFun) ∂μ0 L hL) =
        Zsub L hL j / Z0 L hL * Real.exp (∑' n : ℤ, Real.log
          (evenSeries σ (physicalFrequency L n) / evenSeries (σj j) (physicalFrequency L n))) ∧
      Real.log (∫ u, Real.exp (d j * periodCharge j L u.val.toFun) ∂μ0 L hL) ≤
        (Cp + C0) * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
    intro L hL h1 j
    have hfw : ∀ u : SmoothPeriodic L, -FiniteTiltsFP05.polyCharge (lower j) L u =
        d j * periodCharge j L u.val.toFun := fun u => single_tilt j (d j) L u
    obtain ⟨hm, hi, hMpos, hteq, hprob, hνF, hνG, hMF, hMG, hweak⟩ := hD L hL (lower j)
    have hi' : Integrable (fun u : SmoothPeriodic L => Real.exp (d j * periodCharge j L u.val.toFun))
        (μ0 L hL) := by
      have h2 := hi; simp only [hfw] at h2; exact h2
    obtain ⟨hnn, hs, hprod, hbound⟩ := hlogp j L h1
    rw [← hσj_eq j] at hs hprod hbound
    have hid : (∫ u, Real.exp (d j * periodCharge j L u.val.toFun) ∂μ0 L hL) =
        Zsub L hL j / Z0 L hL * Real.exp (∑' n : ℤ, Real.log
          (evenSeries σ (physicalFrequency L n) / evenSeries (σj j) (physicalFrequency L n))) := by
      let Λs : ℕ → Finset ℤ := fun N => Finset.Icc (-(N : ℤ)) N
      have hmono : Monotone Λs := by
        intro n m hnm
        apply Finset.Icc_subset_Icc <;> omega
      have hexh : ∀ n : ℤ, ∃ k, n ∈ Λs k := by
        intro n
        exact ⟨n.natAbs, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      have hZG := hZ0lim L hL Λs hmono hexh (fun k => hEG0 L hL (Λs k))
      have hP := ReferenceReserves.finiteGap_same_reference_normalizer_tendsto σ σ (lower j) hS L hL
        Λs (fun k => hEG0 L hL (Λs k)) (fun k => hEG L hL (lower j) (Λs k))
        (fun k => hPG0 L hL (Λs k)) (fun k => hFG0 L hL (Λs k))
        (fun k => hPG L hL (lower j) (Λs k)) (fun k => hFG L hL (lower j) (Λs k))
        (Z0 L hL) _ hZG (hMG Λs hmono hexh)
      have hFGj : FGLimit (σj j) L hL (Zsub L hL j) := by
        rw [hσj_eq j]; exact (hZsub L hL j).2.2
      have hD' := hFGj Λs hmono hexh (fun k => hEG L hL (lower j) (Λs k))
      have hcore := identity_core σ (σj j) hS (hSsub j) L (Z0 L hL) (Zsub L hL j) _ _ (hZ0pos L hL)
        (fun k => (finiteGapPartition (σj j) L hL (Λs k) (hEG L hL (lower j) (Λs k))).toReal)
        Λs hmono hexh hP hD' hprod
      simp only [hfw] at hcore
      exact hcore
    refine ⟨hi', hid, ?_⟩
    have hZd := hZsub L hL j
    obtain ⟨-, hlogM⟩ := ReferenceReserves.log_reserve_of_partition_ratio
      (p := p) (C₀ := C0) (C := Cp) (L := L) (Z := Z0 L hL) (Zd := Zsub L hL j) hp hC0
      (by linarith) j (hZ0pos L hL) hZd.1 hZd.2.1 (hC0b L h1 (Z0 L hL) (hZ0lim L hL)) hbound hid
    rw [add_comm C0 Cp] at hlogM
    exact hlogM
  refine ⟨μ, Z, Zsub, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (A) laws, normalizers, weak limits
    intro L hL P
    obtain ⟨hm, hi, hMpos, hteq, hprob, hνF, hνG, hMF, hMG, hweak⟩ := hD L hL P
    rw [hμ L hL P, hZ L hL P]
    refine ⟨hprob, mul_pos (hZ0pos L hL) hMpos, hνF, hνG, ?_, ?_, hweak⟩
    · have hZF := hFour p b hp hb σ hσe L hL (Z0 L hL) (hZ0lim L hL) (hES L hL) (hPS L hL) (hFS L hL)
      exact ReferenceReserves.fourier_same_reference_normalizer_tendsto σ σ P hS L hL (hES L hL)
        (fun N => (gF L hL P N).1) (hPS L hL) (hFS L hL) (fun N => (gF L hL P N).2.1)
        (fun N => (gF L hL P N).2.2) (Z0 L hL) _ hZF hMF
    · intro Λs hmono hexh
      have hZG := hZ0lim L hL Λs hmono hexh (fun k => hEG0 L hL (Λs k))
      exact ReferenceReserves.finiteGap_same_reference_normalizer_tendsto σ σ P hS L hL Λs
        (fun k => hEG0 L hL (Λs k)) (fun k => hEG L hL P (Λs k)) (fun k => hPG0 L hL (Λs k))
        (fun k => hFG0 L hL (Λs k)) (fun k => hPG L hL P (Λs k)) (fun k => hFG L hL P (Λs k))
        (Z0 L hL) _ hZG (hMG Λs hmono hexh)
  · -- (B) decremented-reference normalizers
    intro L hL j
    have hz := hZsub L hL j
    have hFGj : FGLimit (σj j) L hL (Zsub L hL j) := by
      rw [hσj_eq j]; exact hz.2.2
    have hdc : IsConvexReference p b (σj j) :=
      ⟨B + η / 4, 3 * η / 4, by rw [hσj_eq j]; exact hdec j⟩
    refine ⟨hz.1, hz.2.1, ?_, ?_⟩
    · exact hFour p b hp hb (σj j) hdc L hL (Zsub L hL j) hFGj (fun N => hEF L hL (lower j) N)
        (fun N => hPF L hL (lower j) N) (fun N => hFF L hL (lower j) N)
    · intro Λs hmono hexh
      exact hFGj Λs hmono hexh (fun k => hEG L hL (lower j) (Λs k))
  · -- (C) exact tilts of the same reference law
    intro L hL P
    obtain ⟨hm, hi, hMpos, hteq, -, -, -, -, -, -⟩ := hD L hL P
    dsimp only
    rw [hμ00 L hL, hμ L hL P, hZ L hL P, hZ L hL 0, hM0 L hL, mul_one]
    exact ⟨hm, hi, hMpos, hteq, rfl⟩
  · -- (D) extensive lower bound
    refine ⟨C0, hC0, fun L hL h1 => ?_⟩
    rw [hZ L hL 0, hM0 L hL, mul_one]
    exact ⟨hC0b L h1 (Z0 L hL) (hZ0lim L hL), hZ0le1 L hL⟩
  · -- (E) all-index reserves
    refine ⟨Cp + C0, add_nonneg hCp hC0, fun j L hL h1 => ?_⟩
    obtain ⟨hnn, hs, hprod, hbound⟩ := hlogp j L h1
    rw [← hσj_eq j] at hnn hs hprod hbound
    obtain ⟨hwi, hid, hlog⟩ := hmom L hL h1 j
    have hrpos : 0 < ((j : ℝ) + 1) ^ (p / 2 - 1) :=
      Real.rpow_pos_of_pos (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg j; linarith) _
    have hadd : Cp * L * ((j : ℝ) + 1) ^ (p / 2 - 1) ≤
        (Cp + C0) * L * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
      have := mul_nonneg (mul_nonneg hC0 hL.le) hrpos.le
      nlinarith
    have hwm : Measurable (fun u : SmoothPeriodic L => Real.exp (d j * periodCharge j L u.val.toFun)) :=
      Real.measurable_exp.comp (measurable_const.mul
        ((FiniteGap.measurable_periodCharge_smoothLocal L j).comp measurable_subtype_coe))
    dsimp only
    rw [hμ00 L hL, hZ L hL 0, hM0 L hL, mul_one]
    exact ⟨hnn, hs, hprod, hbound.trans hadd, hwm, hwi, hwi.lintegral_lt_top, integral_exp_pos hwi,
      hid, hlog⟩
  · -- (F) compact families
    intro m K hK
    have hk : m < m + 1 := Nat.lt_succ_self m
    have hε : 0 < η * factorialWeight p b (m + 1) / 4 :=
      div_pos (mul_pos hσ.2.1 (factorialWeight_pos hb _)) (by norm_num)
    have hrpos : 0 < (((m + 1 : ℕ) : ℝ) + 1) ^ (p / 2 - 1) :=
      Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨D, CP, hD0, hCP0, hbd⟩ :=
      ReferenceReserves.compact_physical_entropy_normalizer_of_reserve m K hK (m + 1) hk
        (η * factorialWeight p b (m + 1) / 4) hε
        ((Cp + C0) * (((m + 1 : ℕ) : ℝ) + 1) ^ (p / 2 - 1)) C0
        (mul_nonneg (add_nonneg hCp hC0) hrpos.le) hC0
    refine ⟨D, CP, hD0, hCP0, fun a ha L hL h1 => ?_⟩
    obtain ⟨hwi, -, hlog⟩ := hmom L hL h1 (m + 1)
    haveI := hμ0 L hL
    have hres := hbd L hL h1 (μ0 L hL) hwi (le_of_le_of_eq hlog (by ring)) (Z0 L hL)
      (hC0b L h1 (Z0 L hL) (hZ0lim L hL)) (hZ0le1 L hL) a ha
    have hpoly : ∀ u : SmoothPeriodic L, -FiniteTiltsFP05.polyCharge
        (CP7MO13Probe.finiteCoefficients m a) L u =
        -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun) :=
      fun u => tilt_finiteCoefficients m a L u
    have htilt : CP7MO13Probe.tilt (CP7MO13Probe.finiteCoefficients m a) L =
        fun u => -(∑ i : Fin (m + 1), a i * periodCharge i.val L u.val.toFun) :=
      funext (tilt_finiteCoefficients m a L)
    dsimp only
    rw [hμ00 L hL, hμ L hL _, hZ L hL _]
    simp only [htilt, hpoly]
    obtain ⟨c1, c2, c3, c4, c5, -, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩ := hres
    exact ⟨c1, c2, c3, c4, c5, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19⟩

/-- MO-13 (approved type `MO13Statement`) from the three named inputs. -/
theorem all_index_reference_reserves_of_FP04_FP06_FP12 (hFP04 : FP04Statement) (hFP06 : FP06Statement)
    (hFP12 : ∀ (p b B η : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B) (hη : 0 < η),
      CP7FP12Probe.ExtensiveReferencePartitionLowerStmt p b B η hp hb hB hη) :
    NlsGge.InfiniteVolume.Moments.MO13Statement :=
  all_index_reference_reserves_of_inputs hFP04 (fixed_charge_reference_reserve_of_FP04_FP06 hFP04 hFP06)
    (fourierSameZ_of_FP04_FP06 hFP04 hFP06) (extLower_of_FP04_FP12 hFP04 hFP12)

/-- MO-13 conditional on `FP06Statement` alone: FP-04 is `fp04Statement_holds`, FP-12 is the production
`extensive_reference_partition_lower_of_claim` fed by `claim_of_FP04_FP06`. -/
theorem all_index_reference_reserves_of_FP06 (hFP06 : FP06Statement) :
    NlsGge.InfiniteVolume.Moments.MO13Statement :=
  all_index_reference_reserves_of_FP04_FP06_FP12 NlsGge.Signed.Periodic.fp04Statement_holds hFP06
    (fp12_of_FP04_FP06 NlsGge.Signed.Periodic.fp04Statement_holds hFP06)

end NlsGge.InfiniteVolume.Moments.MO13Reserves

