import Mathlib
import NlsGge.InfiniteVolume.PositiveEnergy.MeasurableDensity
import NlsGge.Lane.CellEnergyBounds
import NlsGge.Lane.WindowsBridge

/-!
# MO-07, generic part: expected-cell comparison on laws on `SmoothLocal` (helper)

For a law `μ` on `SmoothLocal` (Borel σ-algebra) and window data, the forward bound
`sup_n E ∫_n^{n+1} Σ w_j ρ_{2j} ≤ C (1 + M)` from `sup_n E ∫_n^{n+1} Σ c_j w_j ρ_{2j} ≤ M` (route of
`06_energy_comparison.tex` 487-515: the certified MO-08, Tonelli, geometric cell profile of `χ_n²`), and the
reverse bound with constant `B_c`.  All integrands are nonnegative `ℝ≥0∞`.  No `sorry`.
-/
set_option autoImplicit false

open MeasureTheory
open scoped ENNReal NNReal ContDiff
open NlsGge.Hierarchy.Positive NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.PositiveEnergy

/-- The weighted energy with weight `χ_y²` as a single integral over the line. -/
lemma tsum_weightedIntegral (κ : ℕ → ℝ≥0∞) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (lam y : ℝ) :
    ∑' k : ℕ, κ k * weightedIntegral lam y u k =
      ∫⁻ x, ENNReal.ofReal (chiWeight lam y x ^ 2) * energyPhi κ u x := by
  have hmeas : ∀ k : ℕ, Measurable fun x => ENNReal.ofReal (chiWeight lam y x ^ 2 * density k u x) :=
    fun k => (((chiWeight_continuous lam y).pow 2).mul
      (Comparison.density_continuous hu k)).measurable.ennreal_ofReal
  have h1 : ∀ k : ℕ, κ k * weightedIntegral lam y u k =
      ∫⁻ x, κ k * ENNReal.ofReal (chiWeight lam y x ^ 2 * density k u x) := fun k =>
    (lintegral_const_mul _ (hmeas k)).symm
  simp_rw [h1]
  rw [← lintegral_tsum fun k => ((hmeas k).const_mul (κ k)).aemeasurable]
  refine lintegral_congr fun x => ?_
  simp only [energyPhi]
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_left_comm]

lemma weighted_le_cells {lam : ℝ} (hlam : 0 < lam) (κ : ℕ → ℝ≥0∞) (u : ℝ → ℂ) (n : ℤ) :
    ∫⁻ x, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x ≤
      ∑' k : ℤ, cellProfile lam (k - n) * ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κ u x := by
  have hU : (Set.univ : Set ℝ) = ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_Icc, true_iff]
    exact ⟨⌊x⌋, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  calc ∫⁻ x, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x
      = ∫⁻ x in Set.univ, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x :=
        (setLIntegral_univ _).symm
    _ = ∫⁻ x in ⋃ k : ℤ, Set.Icc (k : ℝ) ((k : ℝ) + 1),
          ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x := by rw [← hU]
    _ ≤ ∑' k : ℤ, ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1),
          ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℤ, cellProfile lam (k - n) * ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κ u x := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        calc ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1),
              ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x
            ≤ ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), cellProfile lam (k - n) * energyPhi κ u x :=
              setLIntegral_mono' measurableSet_Icc fun x hx =>
                mul_le_mul' (ENNReal.ofReal_le_ofReal
                  (chiWeight_sq_le_cellProfile hlam n k hx)) le_rfl
          _ = cellProfile lam (k - n) * ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κ u x :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma cell_le_weighted {lam : ℝ} (hlam : 0 < lam) (κ : ℕ → ℝ≥0∞) (u : ℝ → ℂ) (n : ℤ) :
    ENNReal.ofReal (Real.exp (-(2 * lam) * Real.sqrt 2)) *
        ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi κ u x ≤
      ∫⁻ x, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x := by
  calc ENNReal.ofReal (Real.exp (-(2 * lam) * Real.sqrt 2)) *
        ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi κ u x
      = ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-(2 * lam) * Real.sqrt 2)) * energyPhi κ u x :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κ u x :=
        setLIntegral_mono' measurableSet_Icc fun x hx =>
          mul_le_mul' (ENNReal.ofReal_le_ofReal (exp_two_sqrt_two_le_chiWeight_sq hlam n hx)) le_rfl
    _ ≤ _ := setLIntegral_le_lintegral _ _


/-! ### The forward bound -/

lemma forward_bound {p a b lam : ℝ} (hlam : 0 < lam) (c : ℕ → ℝ≥0) (Cmo : ℝ)
    (hMO : ∀ (u : SmoothLocal) (y : ℝ), completedSum p a b lam y u.toFun ≤
      ENNReal.ofReal Cmo * (chiMass lam + sparseEnergy c p a b lam y u.toFun))
    (μ : Measure SmoothLocal) [IsProbabilityMeasure μ] (M : ℝ≥0∞)
    (hM : ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ ≤ M) (n : ℤ) :
    ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi (weight p a b) u.toFun x) ∂μ ≤
      ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2) * Cmo) *
        (chiMass lam + (∑' m : ℤ, cellProfile lam m) * M) := by
  set κc : ℕ → ℝ≥0∞ := fun j => (c j : ℝ≥0∞) * weight p a b j with hκc
  have hsparse : ∀ u : SmoothLocal, sparseEnergy c p a b lam (n : ℝ) u.toFun =
      ∫⁻ x, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi κc u.toFun x := fun u =>
    tsum_weightedIntegral κc (smoothLocal_contDiff u) lam n
  have hcomp : ∀ u : SmoothLocal, completedSum p a b lam (n : ℝ) u.toFun =
      ∫⁻ x, ENNReal.ofReal (chiWeight lam (n : ℝ) x ^ 2) * energyPhi (weight p a b) u.toFun x :=
    fun u => tsum_weightedIntegral (weight p a b) (smoothLocal_contDiff u) lam n
  -- the expected sparse energy
  have hcell : ∀ k : ℤ, Measurable fun u : SmoothLocal =>
      ∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κc u.toFun x := fun k => by
    simpa only [one_mul] using measurable_Phi_integral
      (ν := volume.restrict (Set.Icc (k : ℝ) ((k : ℝ) + 1))) (φ := fun _ => (1 : ℝ≥0∞))
      measurable_const κc
  have hE : ∫⁻ u, sparseEnergy c p a b lam (n : ℝ) u.toFun ∂μ ≤ (∑' m : ℤ, cellProfile lam m) * M := by
    calc ∫⁻ u, sparseEnergy c p a b lam (n : ℝ) u.toFun ∂μ
        ≤ ∫⁻ u, ∑' k : ℤ, cellProfile lam (k - n) *
            (∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κc u.toFun x) ∂μ :=
          lintegral_mono fun u => by
            rw [hsparse u]; exact weighted_le_cells hlam κc u.toFun n
      _ = ∑' k : ℤ, ∫⁻ u, cellProfile lam (k - n) *
            (∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), energyPhi κc u.toFun x) ∂μ :=
          lintegral_tsum fun k => ((hcell k).const_mul _).aemeasurable
      _ ≤ ∑' k : ℤ, cellProfile lam (k - n) * M := ENNReal.tsum_le_tsum fun k => by
          have hne : cellProfile lam (k - n) ≠ ⊤ := ENNReal.ofReal_ne_top
          rw [lintegral_const_mul' _ _ hne]
          exact mul_le_mul' le_rfl (hM k)
      _ = (∑' k : ℤ, cellProfile lam (k - n)) * M := ENNReal.tsum_mul_right
      _ = (∑' m : ℤ, cellProfile lam m) * M := by
          rw [show (∑' k : ℤ, cellProfile lam (k - n)) = ∑' m : ℤ, cellProfile lam m from
            (Equiv.subRight n).tsum_eq (cellProfile lam)]
  -- pointwise comparison of the completed cell with the sparse energy
  set R : ℝ≥0∞ := ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2)) with hR
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(2 * lam) * Real.sqrt 2)) with hr
  have hRr : R * r = 1 := by
    rw [hR, hr, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    have : 2 * lam * Real.sqrt 2 + -(2 * lam) * Real.sqrt 2 = 0 := by ring
    rw [this, Real.exp_zero, ENNReal.ofReal_one]
  have hpt : ∀ u : SmoothLocal,
      ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi (weight p a b) u.toFun x ≤
        R * (ENNReal.ofReal Cmo * (chiMass lam + sparseEnergy c p a b lam (n : ℝ) u.toFun)) := by
    intro u
    have h1 := cell_le_weighted hlam (weight p a b) u.toFun n
    rw [← hcomp u] at h1
    calc ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi (weight p a b) u.toFun x
        = R * (r * ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi (weight p a b) u.toFun x) := by
          rw [← mul_assoc, hRr, one_mul]
      _ ≤ R * completedSum p a b lam (n : ℝ) u.toFun := mul_le_mul' le_rfl h1
      _ ≤ R * (ENNReal.ofReal Cmo * (chiMass lam + sparseEnergy c p a b lam (n : ℝ) u.toFun)) :=
          mul_le_mul' le_rfl (hMO u n)
  calc ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), energyPhi (weight p a b) u.toFun x) ∂μ
      ≤ ∫⁻ u, R * (ENNReal.ofReal Cmo *
          (chiMass lam + sparseEnergy c p a b lam (n : ℝ) u.toFun)) ∂μ := lintegral_mono hpt
    _ = R * (ENNReal.ofReal Cmo * ∫⁻ u, (chiMass lam + sparseEnergy c p a b lam (n : ℝ) u.toFun) ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ R * (ENNReal.ofReal Cmo * (chiMass lam + (∑' m : ℤ, cellProfile lam m) * M)) := by
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_)
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
        exact add_le_add le_rfl hE
    _ = ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2) * Cmo) *
          (chiMass lam + (∑' m : ℤ, cellProfile lam m) * M) := by
        rw [hR, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]

theorem forward_class {p b a lam : ℝ} (hp : 2 ≤ p) (hb : 0 < b) (ha : 0 ≤ a) (hlam : 0 < lam)
    (D δ₀ δ ε : ℝ) (hpar : StrongWindowParams D δ₀ δ ε) (j₀ : ℕ) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ c : ℕ → ℝ≥0, StrongWindows c D δ₀ δ ε j₀ →
      ∀ μ : Measure SmoothLocal, IsProbabilityMeasure μ → ∀ M : ℝ≥0∞,
        (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ) ≤ M →
        (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energyPhi (weight p a b) u.toFun x) ∂μ) ≤ C * (1 + M) := by
  obtain ⟨Cmo, hC⟩ := strongWindows_comparison hp hb ha hlam D δ₀ δ ε hpar j₀
  refine ⟨ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2) * Cmo) *
      (chiMass lam + ∑' m : ℤ, cellProfile lam m), ?_, ?_⟩
  · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.add_lt_top.2 ⟨chiMass_lt_top hlam, cellProfile_tsum_lt_top hlam⟩)
  · intro c hc μ hμ M hsup
    have hM : ∀ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ ≤ M := fun n =>
      (le_iSup (fun n : ℤ => ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ) n).trans hsup
    refine iSup_le fun n => (forward_bound hlam c Cmo (fun u y => hC c hc u.toFun y
      (smoothLocal_contDiff u)) μ M hM n).trans ?_
    have hfin : chiMass lam + (∑' m : ℤ, cellProfile lam m) * M ≤
        (chiMass lam + ∑' m : ℤ, cellProfile lam m) * (1 + M) :=
      calc chiMass lam + (∑' m : ℤ, cellProfile lam m) * M
          ≤ (chiMass lam + ∑' m : ℤ, cellProfile lam m) +
              (chiMass lam + ∑' m : ℤ, cellProfile lam m) * M :=
            add_le_add le_self_add (mul_le_mul' le_add_self le_rfl)
        _ = (chiMass lam + ∑' m : ℤ, cellProfile lam m) * (1 + M) := by rw [mul_add, mul_one]
    calc ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2) * Cmo) *
          (chiMass lam + (∑' m : ℤ, cellProfile lam m) * M)
        ≤ ENNReal.ofReal (Real.exp (2 * lam * Real.sqrt 2) * Cmo) *
          ((chiMass lam + ∑' m : ℤ, cellProfile lam m) * (1 + M)) := mul_le_mul' le_rfl hfin
      _ = _ := (mul_assoc _ _ _).symm

/-! ### The reverse bound -/

lemma reverse_class {p a b : ℝ} (c : ℕ → ℝ≥0) (Bc : ℝ≥0) (hc : ∀ j, c j ≤ Bc)
    (μ : Measure SmoothLocal) (M : ℝ≥0∞)
    (h : (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
      energyPhi (weight p a b) u.toFun x) ∂μ) ≤ M) :
    (⨆ n : ℤ, ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
      energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ) ≤ (Bc : ℝ≥0∞) * M := by
  refine iSup_le fun n => ?_
  have hpt : ∀ (u : SmoothLocal) (x : ℝ),
      energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x ≤
        (Bc : ℝ≥0∞) * energyPhi (weight p a b) u.toFun x := by
    intro u x
    unfold energyPhi
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [mul_assoc]
    exact mul_le_mul' (ENNReal.coe_le_coe.2 (hc j)) le_rfl
  calc ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
        energyPhi (fun j => (c j : ℝ≥0∞) * weight p a b j) u.toFun x) ∂μ
      ≤ ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          (Bc : ℝ≥0∞) * energyPhi (weight p a b) u.toFun x) ∂μ :=
        lintegral_mono fun u => lintegral_mono fun x => hpt u x
    _ = (Bc : ℝ≥0∞) * ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energyPhi (weight p a b) u.toFun x) ∂μ := by
        rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
        refine lintegral_congr fun u => ?_
        exact lintegral_const_mul' _ _ ENNReal.coe_ne_top
    _ ≤ (Bc : ℝ≥0∞) * M := mul_le_mul' le_rfl
        ((le_iSup (fun n : ℤ => ∫⁻ u, (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          energyPhi (weight p a b) u.toFun x) ∂μ) n).trans h)

end NlsGge.InfiniteVolume.PositiveEnergy
