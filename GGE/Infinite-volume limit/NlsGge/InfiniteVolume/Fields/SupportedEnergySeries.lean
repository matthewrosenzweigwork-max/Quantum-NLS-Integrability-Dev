import NlsGge.InfiniteVolume.Fields.SupportedCMRealization
import NlsGge.InfiniteVolume.Fields.LocalizationSymbols

/-! Absolute Fourier moment sums and signed precision-energy Fubini.
These are coefficient-series lemmas, independent of any smooth periodization. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Signed NlsGge.Signed.Periodic

/-- The absolute coefficient symbol is bounded by a fixed multiple of the SAME
convex reference. No radius or coefficient restriction is changed. -/
theorem convex_absolute_symbol_bound {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      (∑' j : ℕ, |sc j| * r ^ (2 * j)) ≤ C * evenSeries sc r := by
  obtain ⟨B, η, h⟩ := hsc
  refine ⟨B / η, (div_pos h.1 h.2.1).le, fun r => ?_⟩
  have hbound (j : ℕ) : abs (abs (sc j)) ≤ B * factorialWeight p b j := by
    simpa only [abs_abs] using h.2.2.1 j
  have hb := evenSeries_abs_le_factorialSymbol hp hbound r
  change |∑' j : ℕ, |sc j| * r ^ (2 * j)| ≤ _ at hb
  calc
    _ ≤ B * factorialSymbol p b r := (le_abs_self _).trans hb
    _ = (B / η) * (η * factorialSymbol p b r) := by field_simp [h.2.1.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (h.le_evenSeries hp r) (div_pos h.1 h.2.1).le

/-- Finite convex Fourier energy gives an absolutely summable double coefficient
array. Its order is frequency first, derivative order second. -/
theorem summable_convex_coefficient_product {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (T : ℝ) (c : ℤ → ℂ)
    (hs : Summable (fun n : ℤ => evenSeries sc (freq T n) * ‖c n‖ ^ 2)) :
    Summable (fun nj : ℤ × ℕ =>
      |sc nj.2| * freq T nj.1 ^ (2 * nj.2) * ‖c nj.1‖ ^ 2) := by
  obtain ⟨C, hC, hb⟩ := convex_absolute_symbol_bound hp hsc
  obtain ⟨B, η, h⟩ := hsc
  have hnn (nj : ℤ × ℕ) : 0 ≤
      |sc nj.2| * freq T nj.1 ^ (2 * nj.2) * ‖c nj.1‖ ^ 2 := by
    rw [pow_mul]
    positivity
  apply (summable_prod_of_nonneg hnn).mpr
  constructor
  · intro n
    have ha := summable_abs_mul_pow_of_bound hp sc h.2.2.1 (freq T n)
    have ha' : Summable (fun j : ℕ => |sc j| * freq T n ^ (2 * j)) := by
      simpa only [pow_mul, sq_abs] using ha
    exact ha'.mul_right (‖c n‖ ^ 2)
  · apply Summable.of_nonneg_of_le
      (fun n => tsum_nonneg fun j => hnn (n, j)) (fun n => ?_) (hs.mul_left C)
    change (∑' j : ℕ, |sc j| * freq T n ^ (2 * j) * ‖c n‖ ^ 2) ≤ _
    rw [tsum_mul_right]
    calc
      _ ≤ (C * evenSeries sc (freq T n)) * ‖c n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (hb _) (sq_nonneg _)
      _ = _ := by ring

/-- Parseval moments turn absolute Fourier Fubini into the absolute physical
energy series. The moment identities are supplied by supported Parseval. -/
theorem summable_absolute_moments {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (T : ℝ) (c : ℤ → ℂ)
    (q : ℕ → ℝ)
    (hq : ∀ j : ℕ, HasSum (fun n : ℤ => freq T n ^ (2 * j) * ‖c n‖ ^ 2) (q j))
    (hs : Summable (fun n : ℤ => evenSeries sc (freq T n) * ‖c n‖ ^ 2)) :
    Summable (fun j : ℕ => |sc j| * q j) := by
  have hprod := summable_convex_coefficient_product hp hsc T c hs
  apply hprod.prod_symm.prod.congr
  intro j
  change (∑' n : ℤ, |sc j| * freq T n ^ (2 * j) * ‖c n‖ ^ 2) = _
  simp_rw [mul_assoc]
  rw [tsum_mul_left, (hq j).tsum_eq]

/-- Absolute physical moments give finite Fourier energy and the exact signed
series. All array exchanges have genuine summability witnesses. -/
theorem convex_energy_of_absolute_moments {p b : ℝ} (hp : 0 < p)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc) (T : ℝ) (c : ℤ → ℂ)
    (q : ℕ → ℝ)
    (hq : ∀ j : ℕ, HasSum (fun n : ℤ => freq T n ^ (2 * j) * ‖c n‖ ^ 2) (q j))
    (habs : Summable (fun j : ℕ => |sc j| * q j)) :
    Summable (fun n : ℤ => evenSeries sc (freq T n) * ‖c n‖ ^ 2) ∧
      0 ≤ (∑' j : ℕ, sc j * q j) ∧
      physicalCMEnergy (evenSeries sc) T c = ENNReal.ofReal (2 * ∑' j : ℕ, sc j * q j) := by
  have hnonneg (jn : ℕ × ℤ) :
      0 ≤ |sc jn.1| * freq T jn.2 ^ (2 * jn.1) * ‖c jn.2‖ ^ 2 := by
    rw [pow_mul]
    positivity
  have ha : Summable (fun jn : ℕ × ℤ =>
      |sc jn.1| * freq T jn.2 ^ (2 * jn.1) * ‖c jn.2‖ ^ 2) := by
    have hrows (j : ℕ) : Summable (fun n : ℤ =>
        |sc j| * freq T n ^ (2 * j) * ‖c n‖ ^ 2) := by
      apply ((hq j).summable.mul_left |sc j|).congr
      intro n
      exact (mul_assoc _ _ _).symm
    have hout : Summable (fun j : ℕ => ∑' n : ℤ,
        |sc j| * freq T n ^ (2 * j) * ‖c n‖ ^ 2) := by
      apply habs.congr
      intro j
      symm
      simp_rw [mul_assoc]
      rw [tsum_mul_left, (hq j).tsum_eq]
    exact (summable_prod_of_nonneg hnonneg).mpr ⟨hrows, hout⟩
  have hsg : Summable (fun jn : ℕ × ℤ =>
      sc jn.1 * freq T jn.2 ^ (2 * jn.1) * ‖c jn.2‖ ^ 2) := by
    apply Summable.of_norm_bounded ha
    intro jn
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow, abs_norm]
    simp only [pow_mul, sq_abs]
    exact le_rfl
  have hs := hsg.prod_symm.prod
  change Summable (fun n : ℤ => ∑' j : ℕ,
    sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2) at hs
  have hrow (n : ℤ) :
      (∑' j : ℕ, sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2) =
        evenSeries sc (freq T n) * ‖c n‖ ^ 2 := by
    rw [tsum_mul_right]
    rfl
  have hsS : Summable (fun n : ℤ => evenSeries sc (freq T n) * ‖c n‖ ^ 2) := by
    simpa only [hrow] using hs
  have hswap :
      (∑' n : ℤ, ∑' j : ℕ, sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2) =
        ∑' j : ℕ, ∑' n : ℤ, sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2 :=
    Summable.tsum_comm (f := fun (j : ℕ) (n : ℤ) =>
      sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2) hsg
  have hinner (j : ℕ) :
      (∑' n : ℤ, sc j * freq T n ^ (2 * j) * ‖c n‖ ^ 2) = sc j * q j := by
    simp_rw [mul_assoc]
    rw [tsum_mul_left, (hq j).tsum_eq]
  simp only [hrow, hinner] at hswap
  refine ⟨hsS, ?_, ?_⟩
  · rw [← hswap]
    exact tsum_nonneg fun n => mul_nonneg (hsc.evenSeries_pos hp _).le (sq_nonneg _)
  unfold physicalCMEnergy NlsGge.Measure.sequenceEnergy
  change 2 * (∑' n : ℤ, ENNReal.ofReal (evenSeries sc (freq T n) * ‖c n‖ ^ 2)) = _
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (hsc.evenSeries_pos hp _).le (sq_nonneg _)) hsS,
    hswap, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

end NlsGge.Thermodynamic.GaussianLocalization
