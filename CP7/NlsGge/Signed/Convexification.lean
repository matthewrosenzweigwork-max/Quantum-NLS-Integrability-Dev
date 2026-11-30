import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Signed.SymbolEstimates

/-!
# IN-CONVEXIFICATION: finite convexification with exact physical compensation

Target `NlsGge.Signed.exists_convex_reference` (`thm:IN-CONVEXIFICATION`), proved at the end of this
file from `NlsGge.Signed.factorial_symbol_estimates`-level Poisson machinery (`SymbolEstimates.lean`).
Route (report): `W''/F''` is compared with `W/F` through the unnormalized weights `P_t(j)^p`
(real-variable, no complex analysis); then `η = κ/4`, `a₂` from a compact bound, `a₀` from the value
at zero, and `S ≥ ηF` by integrating twice.  The energy identity is the finite-support splitting lemma
`chargeEnergy_physicalCorrection`.  No `sorry`.
-/
set_option autoImplicit false

noncomputable section

namespace NlsGge.Signed

open NlsGge.Weights Filter Topology
open scoped ContDiff

/-- Coefficient majorant of the corrected sequence:
`|s_j| ≤ (B + a₀ + a₂/b²) ω_j` for `s = physicalCorrection β a₀ a₂`. -/
lemma physicalCorrection_abs_le {p b B a₀ a₂ : ℝ} {β : ℕ → ℝ} (hb : 0 < b)
    (hβ : ∀ j : ℕ, |β j| ≤ B * factorialWeight p b j) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (j : ℕ) :
    |physicalCorrection β a₀ a₂ j| ≤ (B + a₀ + a₂ / b ^ 2) * factorialWeight p b j := by
  have hB : 0 ≤ B := by
    have := (abs_nonneg (β 0)).trans (hβ 0)
    rw [factorialWeight_zero, mul_one] at this
    exact this
  have hw := factorialWeight_nonneg p b j
  rcases Nat.lt_or_ge j 2 with hj | hj
  · interval_cases j
    · rw [physicalCorrection_zero, factorialWeight_zero, mul_one]
      have := hβ 0
      rw [factorialWeight_zero, mul_one] at this
      calc |β 0 + a₀| ≤ |β 0| + |a₀| := abs_add_le _ _
        _ ≤ B + a₀ := by rw [abs_of_nonneg ha₀]; linarith
        _ ≤ B + a₀ + a₂ / b ^ 2 := by
          have : 0 ≤ a₂ / b ^ 2 := by positivity
          linarith
    · rw [physicalCorrection_one, factorialWeight_one]
      have h1 := hβ 1
      rw [factorialWeight_one] at h1
      have hb2 : 0 < b ^ 2 := by positivity
      calc |β 1 + a₂| ≤ |β 1| + |a₂| := abs_add_le _ _
        _ ≤ B * b ^ 2 + a₂ := by rw [abs_of_nonneg ha₂]; linarith
        _ ≤ (B + a₀ + a₂ / b ^ 2) * b ^ 2 := by
          have e : (B + a₀ + a₂ / b ^ 2) * b ^ 2 = B * b ^ 2 + a₀ * b ^ 2 + a₂ := by
            field_simp
          rw [e]
          have : 0 ≤ a₀ * b ^ 2 := by positivity
          linarith
  · rw [physicalCorrection_of_two_le β a₀ a₂ hj]
    refine (hβ j).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hw
    have : 0 ≤ a₀ := ha₀
    have : 0 ≤ a₂ / b ^ 2 := by positivity
    linarith

/-- Exact compensation identity for energies against an arbitrary charge sequence. -/
lemma chargeEnergy_physicalCorrection (β q : ℕ → ℝ) (a₀ a₂ : ℝ)
    (h : Summable (fun j : ℕ => β j * q j)) :
    Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j * q j) ∧
      chargeEnergy β q =
        chargeEnergy (physicalCorrection β a₀ a₂) q - a₀ * q 0 - a₂ * q 1 := by
  have hsplit : ∀ j : ℕ, physicalCorrection β a₀ a₂ j * q j =
      β j * q j + ((if j = 0 then a₀ else 0) * q j + (if j = 1 then a₂ else 0) * q j) := by
    intro j; unfold physicalCorrection; ring
  have h0 : Summable (fun j : ℕ => (if j = 0 then a₀ else 0) * q j) :=
    summable_of_ne_finset_zero (s := {0}) fun j hj => by
      have : j ≠ 0 := by simpa using hj
      simp [this]
  have h1 : Summable (fun j : ℕ => (if j = 1 then a₂ else 0) * q j) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj => by
      have : j ≠ 1 := by simpa using hj
      simp [this]
  refine ⟨?_, ?_⟩
  · simp_rw [hsplit]
    exact h.add (h0.add h1)
  · unfold chargeEnergy
    simp_rw [hsplit]
    rw [h.tsum_add (h0.add h1), h0.tsum_add h1]
    have e0 : ∑' j : ℕ, (if j = 0 then a₀ else 0) * q j = a₀ * q 0 := by
      rw [tsum_eq_single 0] <;> simp_all
    have e1 : ∑' j : ℕ, (if j = 1 then a₂ else 0) * q j = a₂ * q 1 := by
      rw [tsum_eq_single 1] <;> simp_all
    rw [e0, e1]
    ring

/-- Generic: a `C²` function with nonnegative second derivative, `g'(0) = 0`,
`g(0) ≥ 0` is nonnegative on the whole line (integrating twice). -/
lemma nonneg_of_iteratedDeriv_two_nonneg {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h2 : ∀ r : ℝ, 0 ≤ iteratedDeriv 2 g r) (h1 : deriv g 0 = 0) (h0 : 0 ≤ g 0) (r : ℝ) :
    0 ≤ g r := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hdd : Differentiable ℝ (deriv g) := by
    have := hg.iterate_deriv' 1 1
    simpa using (this.differentiable (by norm_num))
  have h2' : ∀ x, 0 ≤ deriv (deriv g) x := by
    intro x
    have := h2 x
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  have hmono : Monotone (deriv g) := monotone_of_deriv_nonneg hdd h2'
  rcases le_total 0 r with hr | hr
  · have hmg : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      rw [interior_Ici] at hx
      have := hmono (le_of_lt (Set.mem_Ioi.1 hx))
      rwa [h1] at this
    exact h0.trans (hmg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr)
  · have hag : AntitoneOn g (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      rw [interior_Iic] at hx
      have := hmono (le_of_lt (Set.mem_Iio.1 hx))
      rwa [h1] at this
    exact h0.trans (hag (Set.mem_Iic.2 hr) (Set.mem_Iic.2 le_rfl) hr)


/-! ### Second-derivative comparison for the Poisson weights -/



/-- abstract ratio inequality -/
lemma abstract_ratio {w c q : ℕ → ℝ} {B m : ℝ} (hw0 : ∀ j, 0 ≤ w j) (hwS : Summable w)
    (hZ : 0 < ∑' j, w j) (hc : ∀ j, |c j| ≤ B) (hqw : Summable (fun j => q j * w j))
    (hQ : 0 < ∑' j, q j * w j) :
    |(∑' j, c j * q j * w j) / (∑' j, q j * w j) - (∑' j, c j * w j) / (∑' j, w j)| ≤
      2 * B * (∑' j, |q j - m| * w j) / (∑' j, q j * w j) := by
  set Z := ∑' j, w j with hZdef
  set Q := ∑' j, q j * w j with hQdef
  have hB : 0 ≤ B := (abs_nonneg _).trans (hc 0)
  have habs : ∀ j, |q j * w j| = |q j| * w j := fun j => by rw [abs_mul, abs_of_nonneg (hw0 j)]
  have hcw : Summable (fun j => c j * w j) := by
    refine Summable.of_norm_bounded (hwS.mul_left B) fun j => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 j)]
    exact mul_le_mul_of_nonneg_right (hc j) (hw0 j)
  have hcqw : Summable (fun j => c j * q j * w j) := by
    refine Summable.of_norm_bounded (hqw.abs.mul_left B) fun j => ?_
    have h1 : ‖c j * q j * w j‖ = |c j| * (|q j| * w j) := by
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (hw0 j)]
    rw [h1, habs]
    exact mul_le_mul_of_nonneg_right (hc j) (by have := hw0 j; positivity)
  have hDs : Summable (fun j => |q j - m| * w j) := by
    refine Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hw0 j))
      (fun j => ?_) (hqw.abs.add (hwS.mul_left |m|))
    show |q j - m| * w j ≤ |q j * w j| + |m| * w j
    rw [habs]
    calc |q j - m| * w j ≤ (|q j| + |m|) * w j :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (hw0 j)
      _ = _ := by ring
  set D := ∑' j, |q j - m| * w j with hDdef
  set μ := Q / Z with hμ
  have hsplit : (∑' j, c j * q j * w j) / Q - (∑' j, c j * w j) / Z =
      (∑' j, c j * (q j - μ) * w j) / Q := by
    have : ∑' j, c j * (q j - μ) * w j = (∑' j, c j * q j * w j) - μ * ∑' j, c j * w j := by
      rw [← tsum_mul_left, ← Summable.tsum_sub hcqw (hcw.mul_left μ)]
      refine tsum_congr fun j => ?_
      ring
    rw [this, hμ]
    field_simp
  have hmZ : |m * Z - Q| ≤ D := by
    have h1 : m * Z - Q = ∑' j, (m - q j) * w j := by
      rw [hZdef, hQdef, ← tsum_mul_left, ← Summable.tsum_sub (hwS.mul_left m) hqw]
      exact tsum_congr fun j => by ring
    have hs : Summable (fun j => (m - q j) * w j) := by
      refine (hwS.mul_left m).sub hqw |>.congr fun j => ?_
      ring
    have hterm : ∀ j, ‖(m - q j) * w j‖ = |q j - m| * w j := fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 j), abs_sub_comm]
    rw [h1, ← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hs.norm).trans ?_
    exact (tsum_congr hterm).le
  have hμm : |m - μ| * Z ≤ D := by
    have : |m - μ| * Z = |m * Z - Q| := by
      rw [← abs_of_pos hZ, ← abs_mul, abs_of_pos hZ, hμ]
      congr 1; field_simp
    rw [this]; exact hmZ
  have hnum : |∑' j, c j * (q j - μ) * w j| ≤ 2 * B * D := by
    have hs2 : Summable (fun j => B * (|q j - m| * w j + |m - μ| * w j)) :=
      (hDs.add (hwS.mul_left _)).mul_left B
    have hb : ∀ j, ‖c j * (q j - μ) * w j‖ ≤ B * (|q j - m| * w j + |m - μ| * w j) := by
      intro j
      have h1 : ‖c j * (q j - μ) * w j‖ = |c j| * (|q j - μ| * w j) := by
        rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_mul, abs_of_nonneg (hw0 j)]
      rw [h1]
      have hqm : |q j - μ| ≤ |q j - m| + |m - μ| := by
        calc |q j - μ| = |(q j - m) + (m - μ)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      calc |c j| * (|q j - μ| * w j) ≤ B * (|q j - μ| * w j) :=
            mul_le_mul_of_nonneg_right (hc j) (by have := hw0 j; positivity)
        _ ≤ B * ((|q j - m| + |m - μ|) * w j) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqm (hw0 j)) hB
        _ = _ := by ring
    have hs1 : Summable (fun j => c j * (q j - μ) * w j) := Summable.of_norm_bounded hs2 hb
    have h1 : |∑' j, c j * (q j - μ) * w j| ≤ ∑' j, B * (|q j - m| * w j + |m - μ| * w j) := by
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hs1.norm).trans ?_
      exact Summable.tsum_le_tsum hb hs1.norm hs2
    refine h1.trans ?_
    rw [tsum_mul_left, Summable.tsum_add hDs (hwS.mul_left _), tsum_mul_left]
    calc B * (D + |m - μ| * Z) ≤ B * (D + D) :=
          mul_le_mul_of_nonneg_left (by linarith) hB
      _ = 2 * B * D := by ring
  rw [hsplit, abs_div, abs_of_pos hQ, div_le_div_iff_of_pos_right hQ]
  exact hnum



/-- `q_j = 4 j² - 2 j = 2j(2j-1)`. -/
def qq (j : ℕ) : ℝ := 4 * (j : ℝ) ^ 2 - 2 * (j : ℝ)

lemma weighted_le {w P g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ j, 0 ≤ g j) (hw0 : ∀ j, 0 ≤ w j)
    (hwP : ∀ j, w j ≤ M * P j) (hs : Summable (fun j => g j * P j)) :
    Summable (fun j => g j * w j) ∧ ∑' j, g j * w j ≤ M * ∑' j, g j * P j := by
  have hle : ∀ j, g j * w j ≤ M * (g j * P j) := fun j => by
    calc g j * w j ≤ g j * (M * P j) := mul_le_mul_of_nonneg_left (hwP j) (hg j)
      _ = _ := by ring
  have hsm : Summable (fun j => g j * w j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hg j) (hw0 j)) hle (hs.mul_left M)
  refine ⟨hsm, ?_⟩
  have := Summable.tsum_le_tsum hle hsm (hs.mul_left M)
  rwa [tsum_mul_left] at this

lemma abs_qq_sub_le (t : ℝ) (ht : 1 ≤ t) (j : ℕ) :
    |qq j - 4 * t ^ 2| ≤ 4 * ((j : ℝ) - t) ^ 2 + 10 * t * |(j : ℝ) - t| + 2 * t := by
  set x : ℝ := (j : ℝ) - t with hx
  have hq : qq j - 4 * t ^ 2 = 4 * x ^ 2 + (8 * t - 2) * x - 2 * t := by
    unfold qq; rw [hx]; ring
  rw [hq]
  have h1 : |4 * x ^ 2 + (8 * t - 2) * x - 2 * t| ≤ |4 * x ^ 2| + |(8 * t - 2) * x| + |2 * t| := by
    calc |4 * x ^ 2 + (8 * t - 2) * x - 2 * t| = |(4 * x ^ 2 + (8 * t - 2) * x) + (-(2 * t))| := by
          ring_nf
      _ ≤ |4 * x ^ 2 + (8 * t - 2) * x| + |-(2 * t)| := abs_add_le _ _
      _ ≤ (|4 * x ^ 2| + |(8 * t - 2) * x|) + |2 * t| := by
          rw [abs_neg]; gcongr; exact abs_add_le _ _
  have h2 : |4 * x ^ 2| = 4 * x ^ 2 := abs_of_nonneg (by positivity)
  have h3 : |(8 * t - 2) * x| ≤ 10 * t * |x| := by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg x)
    rw [abs_le]; constructor <;> linarith
  have h4 : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
  linarith

lemma poisson_abs_moment {t : ℝ} (ht : 1 ≤ t) :
    Summable (fun j : ℕ => |(j : ℝ) - t| * poissonTerm t j) ∧
      ∑' j : ℕ, |(j : ℝ) - t| * poissonTerm t j ≤ Real.sqrt t := by
  have ht0 : 0 < t := by linarith
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have h2 := poissonTerm_centeredSecondMoment_hasSum t ht0.le
  have h1 := poissonTerm_hasSum t ht0.le
  have hbd : ∀ j : ℕ, |(j : ℝ) - t| * poissonTerm t j ≤
      (Real.sqrt t / 2) * poissonTerm t j + (1 / (2 * Real.sqrt t)) * (((j : ℝ) - t) ^ 2 * poissonTerm t j) := by
    intro j
    have hP := poissonTerm_nonneg t ht0.le j
    have hx : |(j : ℝ) - t| ≤ Real.sqrt t / 2 + (1 / (2 * Real.sqrt t)) * ((j : ℝ) - t) ^ 2 := by
      have hxx : ((j : ℝ) - t) ^ 2 = |(j : ℝ) - t| ^ 2 := (sq_abs _).symm
      rw [hxx]
      have : 0 ≤ (Real.sqrt t - |(j : ℝ) - t|) ^ 2 := sq_nonneg _
      field_simp
      nlinarith
    calc |(j : ℝ) - t| * poissonTerm t j ≤
        (Real.sqrt t / 2 + (1 / (2 * Real.sqrt t)) * ((j : ℝ) - t) ^ 2) * poissonTerm t j :=
          mul_le_mul_of_nonneg_right hx hP
      _ = _ := by ring
  have hsmR : Summable (fun j : ℕ => (Real.sqrt t / 2) * poissonTerm t j +
      (1 / (2 * Real.sqrt t)) * (((j : ℝ) - t) ^ 2 * poissonTerm t j)) :=
    (h1.summable.mul_left _).add (h2.summable.mul_left _)
  have hsm : Summable (fun j : ℕ => |(j : ℝ) - t| * poissonTerm t j) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (poissonTerm_nonneg t ht0.le j)) hbd hsmR
  refine ⟨hsm, ?_⟩
  have := Summable.tsum_le_tsum hbd hsm hsmR
  rw [Summable.tsum_add (h1.summable.mul_left _) (h2.summable.mul_left _), tsum_mul_left,
    tsum_mul_left, h1.tsum_eq, h2.tsum_eq] at this
  refine this.trans (le_of_eq ?_)
  field_simp
  nlinarith [hsq]

/-- the deviation bound for the weights `w_j = P_t(j)^p`. -/
lemma poisson_weight_deviation {p : ℝ} (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 4 ≤ t →
      Summable (fun j : ℕ => |qq j - 4 * t ^ 2| * poissonTerm t j ^ p) ∧
      ∑' j : ℕ, |qq j - 4 * t ^ 2| * poissonTerm t j ^ p ≤
        C * (t * Real.sqrt t) * poissonPowSum p t := by
  obtain ⟨K, hK, hKsup⟩ := poissonTerm_rpow_le_sup hp
  obtain ⟨cl, hcl, hlow⟩ := poissonPowSum_lower hp
  refine ⟨14 * K / cl + 2, by positivity, fun t ht => ?_⟩
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  set s : ℝ := (p - 1) / 2
  set M : ℝ := K * t ^ (-s) with hM
  have hM0 : 0 ≤ M := by positivity
  have hw0 : ∀ j : ℕ, 0 ≤ poissonTerm t j ^ p := fun j =>
    Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p
  have hwP : ∀ j : ℕ, poissonTerm t j ^ p ≤ M * poissonTerm t j := fun j => hKsup t ht1 j
  have hZ := poissonPow_summable hp ht0.le
  have hZge := hlow t ht
  set Z := poissonPowSum p t with hZdef
  have hMZ : M ≤ K / cl * Z := by
    have : t ^ (-s) ≤ Z / cl := by rw [le_div_iff₀ hcl]; linarith
    calc M = K * t ^ (-s) := rfl
      _ ≤ K * (Z / cl) := mul_le_mul_of_nonneg_left this hK.le
      _ = K / cl * Z := by ring
  have h2 := poissonTerm_centeredSecondMoment_hasSum t ht0.le
  obtain ⟨hA1s, hA1⟩ := poisson_abs_moment ht1
  obtain ⟨hS2s, hS2⟩ := weighted_le (g := fun j : ℕ => ((j : ℝ) - t) ^ 2) hM0
    (fun j => sq_nonneg _) hw0 hwP h2.summable
  obtain ⟨hS1s, hS1⟩ := weighted_le (g := fun j : ℕ => |(j : ℝ) - t|) hM0
    (fun j => abs_nonneg _) hw0 hwP hA1s
  rw [h2.tsum_eq] at hS2
  have hbound : ∀ j : ℕ, |qq j - 4 * t ^ 2| * poissonTerm t j ^ p ≤
      4 * (((j : ℝ) - t) ^ 2 * poissonTerm t j ^ p) + 10 * t * (|(j : ℝ) - t| * poissonTerm t j ^ p)
        + 2 * t * poissonTerm t j ^ p := by
    intro j
    calc |qq j - 4 * t ^ 2| * poissonTerm t j ^ p ≤
        (4 * ((j : ℝ) - t) ^ 2 + 10 * t * |(j : ℝ) - t| + 2 * t) * poissonTerm t j ^ p :=
          mul_le_mul_of_nonneg_right (abs_qq_sub_le t ht1 j) (hw0 j)
      _ = _ := by ring
  have hsmR : Summable (fun j : ℕ => 4 * (((j : ℝ) - t) ^ 2 * poissonTerm t j ^ p) +
      10 * t * (|(j : ℝ) - t| * poissonTerm t j ^ p) + 2 * t * poissonTerm t j ^ p) :=
    ((hS2s.mul_left 4).add (hS1s.mul_left (10 * t))).add (hZ.mul_left (2 * t))
  have hsm : Summable (fun j : ℕ => |qq j - 4 * t ^ 2| * poissonTerm t j ^ p) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (abs_nonneg _) (hw0 j)) hbound hsmR
  refine ⟨hsm, ?_⟩
  have h1 := Summable.tsum_le_tsum hbound hsm hsmR
  rw [Summable.tsum_add ((hS2s.mul_left 4).add (hS1s.mul_left (10 * t))) (hZ.mul_left (2 * t)),
    Summable.tsum_add (hS2s.mul_left 4) (hS1s.mul_left (10 * t)), tsum_mul_left, tsum_mul_left,
    tsum_mul_left] at h1
  have hZe : (∑' x : ℕ, poissonTerm t x ^ p) = Z := rfl
  rw [hZe] at h1
  have hst : t ≤ t * Real.sqrt t := by
    have : 1 ≤ Real.sqrt t := by rw [Real.one_le_sqrt]; exact ht1
    nlinarith
  have hZnn : 0 ≤ Z := tsum_nonneg fun j => hw0 j
  have hKcl : 0 ≤ K / cl := by positivity
  have hS1' : ∑' j : ℕ, |(j : ℝ) - t| * poissonTerm t j ^ p ≤ M * Real.sqrt t :=
    hS1.trans (mul_le_mul_of_nonneg_left hA1 hM0)
  calc _ ≤ _ := h1
    _ ≤ 4 * (M * t) + 10 * t * (M * Real.sqrt t) + 2 * t * Z := by
        gcongr
    _ ≤ 14 * (M * (t * Real.sqrt t)) + 2 * (t * Real.sqrt t) * Z := by
        have : M * t ≤ M * (t * Real.sqrt t) := mul_le_mul_of_nonneg_left hst hM0
        have : 2 * t * Z ≤ 2 * (t * Real.sqrt t) * Z :=
          mul_le_mul_of_nonneg_right (by linarith) hZnn
        nlinarith
    _ ≤ 14 * (K / cl * Z * (t * Real.sqrt t)) + 2 * (t * Real.sqrt t) * Z := by
        gcongr
    _ = (14 * K / cl + 2) * (t * Real.sqrt t) * Z := by ring



lemma weights_comparison {p : ℝ} (hp : 1 ≤ p) {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ) :
    ∃ T0 : ℝ, 4 ≤ T0 ∧ ∀ t : ℝ, T0 ≤ t → ∀ c : ℕ → ℝ, (∀ j, |c j| ≤ B) →
      κ * poissonPowSum p t ≤ ∑' j, c j * poissonTerm t j ^ p →
      (κ / 2) * ∑' j, qq j * poissonTerm t j ^ p ≤ ∑' j, c j * qq j * poissonTerm t j ^ p := by
  obtain ⟨C, hC, hdev⟩ := poisson_weight_deviation hp
  refine ⟨max 4 (max (C ^ 2 / 4) ((2 * B * C / κ) ^ 2)), le_max_left _ _, fun t ht c hc hκZ => ?_⟩
  have ht4 : 4 ≤ t := (le_max_left _ _).trans ht
  have htC : C ^ 2 / 4 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have htB : (2 * B * C / κ) ^ 2 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht
  have ht0 : 0 < t := by linarith
  have hsq : 0 < Real.sqrt t := Real.sqrt_pos.2 ht0
  have hsqsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  obtain ⟨hDs, hD⟩ := hdev t ht4
  set w : ℕ → ℝ := fun j => poissonTerm t j ^ p with hw
  have hw0 : ∀ j, 0 ≤ w j := fun j => Real.rpow_nonneg (poissonTerm_nonneg t ht0.le j) p
  have hwS : Summable w := poissonPow_summable hp ht0.le
  set Z := poissonPowSum p t with hZ
  have hZpos : 0 < Z := lt_of_lt_of_le (Real.exp_pos _) (poissonPowSum_ge_exp hp ht0.le)
  have hZeq : ∑' j, w j = Z := rfl
  -- summability of q w
  have hqw : Summable (fun j => qq j * w j) := by
    have h1 : Summable (fun j => (qq j - 4 * t ^ 2) * w j) := by
      refine Summable.of_norm_bounded hDs fun j => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 j)]
    refine (h1.add (hwS.mul_left (4 * t ^ 2))).congr fun j => ?_
    ring
  set D := ∑' j, |qq j - 4 * t ^ 2| * w j with hDdef
  have hQ : 2 * t ^ 2 * Z ≤ ∑' j, qq j * w j := by
    have h1 : 4 * t ^ 2 * Z - ∑' j, qq j * w j ≤ D := by
      have : 4 * t ^ 2 * Z - ∑' j, qq j * w j = ∑' j, (4 * t ^ 2 - qq j) * w j := by
        rw [← hZeq, ← tsum_mul_left, ← Summable.tsum_sub (hwS.mul_left _) hqw]
        exact tsum_congr fun j => by ring
      rw [this]
      refine Summable.tsum_le_tsum (fun j => ?_) ?_ hDs
      · have : (4 * t ^ 2 - qq j) * w j ≤ |qq j - 4 * t ^ 2| * w j := by
          refine mul_le_mul_of_nonneg_right ?_ (hw0 j)
          rw [abs_sub_comm]; exact le_abs_self _
        exact this
      · refine ((hwS.mul_left (4 * t ^ 2)).sub hqw).congr fun j => ?_
        ring
    have h2 : D ≤ C * (t * Real.sqrt t) * Z := hD
    have h3 : C * (t * Real.sqrt t) ≤ 2 * t ^ 2 := by
      have hC2 : C ≤ 2 * Real.sqrt t := by
        have : C ^ 2 ≤ (2 * Real.sqrt t) ^ 2 := by nlinarith
        exact abs_le_of_sq_le_sq' this (by positivity) |>.2
      calc C * (t * Real.sqrt t) ≤ (2 * Real.sqrt t) * (t * Real.sqrt t) :=
            mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ = 2 * t ^ 2 := by nlinarith [hsqsq]
    nlinarith [mul_le_mul_of_nonneg_right h3 hZpos.le]
  have hQpos : 0 < ∑' j, qq j * w j := by
    have : 0 < 2 * t ^ 2 * Z := by positivity
    linarith
  have hrat := abstract_ratio (c := c) (m := 4 * t ^ 2) hw0 hwS (by rw [hZeq]; exact hZpos) hc hqw hQpos
  rw [hZeq] at hrat
  -- bound the error by κ/2
  have herr : 2 * B * D / ∑' j, qq j * w j ≤ κ / 2 := by
    rw [div_le_iff₀ hQpos]
    have h2 : D ≤ C * (t * Real.sqrt t) * Z := hD
    have hBC : 2 * B * C / κ ≤ Real.sqrt t := by
      have : (2 * B * C / κ) ^ 2 ≤ (Real.sqrt t) ^ 2 := by rw [sq (Real.sqrt t), hsqsq]; exact htB
      exact abs_le_of_sq_le_sq' this hsq.le |>.2
    have hBC' : 2 * B * C ≤ κ * Real.sqrt t := by
      rw [div_le_iff₀ hκ] at hBC; linarith
    calc 2 * B * D ≤ 2 * B * (C * (t * Real.sqrt t) * Z) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (2 * B * C) * (t * Real.sqrt t) * Z := by ring
      _ ≤ (κ * Real.sqrt t) * (t * Real.sqrt t) * Z := by gcongr
      _ = κ * (t * (Real.sqrt t * Real.sqrt t)) * Z := by ring
      _ = κ * t ^ 2 * Z := by rw [hsqsq]; ring
      _ ≤ κ / 2 * (2 * t ^ 2 * Z) + 0 := by nlinarith
      _ ≤ κ / 2 * ∑' j, qq j * w j := by
          rw [add_zero]; exact mul_le_mul_of_nonneg_left hQ (by positivity)
  have hcw : κ ≤ (∑' j, c j * w j) / Z := by rw [le_div_iff₀ hZpos]; linarith
  have habs := (abs_le.1 (hrat.trans herr)).1
  have hfin : κ / 2 ≤ (∑' j, c j * qq j * w j) / ∑' j, qq j * w j := by linarith
  rw [le_div_iff₀ hQpos] at hfin
  linarith




/-! ### Second derivative at large arguments, symmetry, evaluation identities -/


lemma descFactorial_two_cast (j : ℕ) : (((2 * j).descFactorial 2 : ℕ) : ℝ) = qq j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [qq]
  · have : (2 * j).descFactorial 2 = (2 * j - 1) * (2 * j) := by
      have h := Nat.descFactorial_succ (2 * j) 1
      rw [Nat.descFactorial_one] at h
      exact h
    rw [this]
    have h1 : 1 ≤ 2 * j := by omega
    push_cast [Nat.cast_sub h1]
    unfold qq; ring

lemma abs_summable_of_abs_bound {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, |a j| ≤ B * factorialWeight p b j) :
    ∀ ρ : ℝ, Summable (fun j => |a j| * |ρ| ^ (2 * j)) := by
  intro ρ
  refine ((factorialSymbol_summable hp b |ρ|).mul_left B).of_nonneg_of_le
    (fun j => by positivity) fun j => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)

lemma evenSeriesDeriv_two_neg (a : ℕ → ℝ) (r : ℝ) :
    evenSeriesDeriv a 2 (-r) = evenSeriesDeriv a 2 r := by
  unfold evenSeriesDeriv
  refine tsum_congr fun j => ?_
  have : Even (2 * j - 2) := ⟨j - 1, by omega⟩
  rw [this.neg_pow]

lemma evenSeriesDeriv_two_abs (a : ℕ → ℝ) (r : ℝ) :
    evenSeriesDeriv a 2 |r| = evenSeriesDeriv a 2 r := by
  rcases abs_choice r with h | h <;> rw [h]
  exact evenSeriesDeriv_two_neg a r

lemma evenSeriesDeriv_one_zero (a : ℕ → ℝ) : evenSeriesDeriv a 1 0 = 0 := by
  unfold evenSeriesDeriv
  have : ∀ j : ℕ, a j * (((2 * j).descFactorial 1 : ℕ) : ℝ) * (0 : ℝ) ^ (2 * j - 1) = 0 := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · have : (2 * j - 1) ≠ 0 := by omega
      simp [this]
  rw [tsum_congr this]; exact tsum_zero

lemma evenSeriesDeriv_two_nonneg {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j) (r : ℝ) :
    0 ≤ evenSeriesDeriv a 2 r := by
  refine tsum_nonneg fun j => ?_
  have : Even (2 * j - 2) := ⟨j - 1, by omega⟩
  have := this.pow_nonneg r
  have := ha j
  positivity

/-- one identity for the two `u²`-weighted sums -/
lemma sq_mul_evenSeriesDeriv_two {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (c : ℕ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    u ^ 2 * evenSeriesDeriv (fun j => c j * factorialWeight p b j) 2 u =
      Real.exp (p * (b * u) ^ (2 / p)) *
        ∑' j : ℕ, c j * qq j * poissonTerm ((b * u) ^ (2 / p)) j ^ p := by
  unfold evenSeriesDeriv
  rw [← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [qq]
  · have hid := factorialWeight_mul_pow_eq hp hb u j
    rw [abs_of_nonneg hu] at hid
    have h1 : u ^ 2 * u ^ (2 * j - 2) = u ^ (2 * j) := by
      rw [← pow_add]; congr 1; omega
    rw [descFactorial_two_cast]
    calc u ^ 2 * (c j * factorialWeight p b j * qq j * u ^ (2 * j - 2))
        = c j * qq j * (factorialWeight p b j * (u ^ 2 * u ^ (2 * j - 2))) := by ring
      _ = c j * qq j * (factorialWeight p b j * u ^ (2 * j)) := by rw [h1]
      _ = _ := by rw [hid]; ring

lemma evenSeries_eq_exp_mul {p b : ℝ} (hp : 0 < p) (hb : 0 < b) (c : ℕ → ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    evenSeries (fun j => c j * factorialWeight p b j) u =
      Real.exp (p * (b * u) ^ (2 / p)) *
        ∑' j : ℕ, c j * poissonTerm ((b * u) ^ (2 / p)) j ^ p := by
  unfold evenSeries
  rw [← tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hid := factorialWeight_mul_pow_eq hp hb u j
  rw [abs_of_nonneg hu] at hid
  calc c j * factorialWeight p b j * u ^ (2 * j) = c j * (factorialWeight p b j * u ^ (2 * j)) := by ring
    _ = _ := by rw [hid]; ring

/-- the second-derivative comparison at a point `u ≥ 0`, once `t = (bu)^{2/p}` is large. -/
lemma second_derivative_comparison {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {B κ : ℝ} (hB : 0 < B)
    (hκ : 0 < κ) {β : ℕ → ℝ} (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j) :
    ∃ R1 : ℝ, ∀ u : ℝ, R1 ≤ u → κ * evenSeries (factorialWeight p b) u ≤ evenSeries β u →
      (κ / 2) * evenSeriesDeriv (factorialWeight p b) 2 u ≤ evenSeriesDeriv β 2 u := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨T0, hT4, hT⟩ := weights_comparison hp1 hB hκ
  refine ⟨T0 ^ (p / 2) / b, fun u hu hlow => ?_⟩
  have hT0 : 0 < T0 := by linarith
  have hbu : T0 ^ (p / 2) ≤ b * u := by
    rw [div_le_iff₀ hb] at hu; linarith
  have hu0 : 0 ≤ u := by
    by_contra h
    rw [not_le] at h
    have : b * u < 0 := mul_neg_of_pos_of_neg hb h
    have : 0 < T0 ^ (p / 2) := Real.rpow_pos_of_pos hT0 _
    linarith
  have hbu0 : 0 ≤ b * u := by positivity
  have ht : T0 ≤ (b * u) ^ (2 / p) := by
    have := Real.rpow_le_rpow (by positivity) hbu (by positivity : (0 : ℝ) ≤ 2 / p)
    rwa [← Real.rpow_mul hT0.le, show p / 2 * (2 / p) = 1 by field_simp, Real.rpow_one] at this
  set t := (b * u) ^ (2 / p) with htdef
  have ht0 : 0 < t := by linarith
  have hu_pos : 0 < u := by
    by_contra h
    have : u = 0 := le_antisymm (not_lt.1 h) hu0
    rw [this, mul_zero, Real.zero_rpow (by positivity)] at htdef
    linarith
  have hωpos : ∀ j, 0 < factorialWeight p b j := fun j => factorialWeight_pos hb j
  set c : ℕ → ℝ := fun j => β j / factorialWeight p b j with hc
  have hβc : β = fun j => c j * factorialWeight p b j := by
    funext j; simp only [hc]; rw [div_mul_cancel₀ _ (hωpos j).ne']
  have hcB : ∀ j, |c j| ≤ B := by
    intro j
    simp only [hc]
    rw [abs_div, abs_of_pos (hωpos j), div_le_iff₀ (hωpos j)]
    exact hβ j
  have hone : (factorialWeight p b) = fun j => (fun _ => (1 : ℝ)) j * factorialWeight p b j := by
    funext j; simp
  have hF : evenSeries (factorialWeight p b) u =
      Real.exp (p * t) * poissonPowSum p t := by
    rw [hone, evenSeries_eq_exp_mul hp0 hb (fun _ => 1) hu0]
    simp only [one_mul]
    rfl
  have hW : evenSeries β u = Real.exp (p * t) * ∑' j, c j * poissonTerm t j ^ p := by
    rw [hβc]; exact evenSeries_eq_exp_mul hp0 hb c hu0
  have hFpp : u ^ 2 * evenSeriesDeriv (factorialWeight p b) 2 u =
      Real.exp (p * t) * ∑' j, qq j * poissonTerm t j ^ p := by
    rw [hone, sq_mul_evenSeriesDeriv_two hp0 hb (fun _ => 1) hu0]
    simp only [one_mul]
    rfl
  have hWpp : u ^ 2 * evenSeriesDeriv β 2 u =
      Real.exp (p * t) * ∑' j, c j * qq j * poissonTerm t j ^ p := by
    rw [hβc]; exact sq_mul_evenSeriesDeriv_two hp0 hb c hu0
  have hE := Real.exp_pos (p * t)
  have hκZ : κ * poissonPowSum p t ≤ ∑' j, c j * poissonTerm t j ^ p := by
    rw [hF, hW] at hlow
    have : Real.exp (p * t) * (κ * poissonPowSum p t) ≤ Real.exp (p * t) * ∑' j, c j * poissonTerm t j ^ p := by
      calc _ = κ * (Real.exp (p * t) * poissonPowSum p t) := by ring
        _ ≤ _ := hlow
    exact le_of_mul_le_mul_left this hE
  have hcmp := hT t ht c hcB hκZ
  have hu2 : 0 < u ^ 2 := by positivity
  refine le_of_mul_le_mul_left ?_ hu2
  calc u ^ 2 * (κ / 2 * evenSeriesDeriv (factorialWeight p b) 2 u)
      = κ / 2 * (u ^ 2 * evenSeriesDeriv (factorialWeight p b) 2 u) := by ring
    _ = Real.exp (p * t) * (κ / 2 * ∑' j, qq j * poissonTerm t j ^ p) := by rw [hFpp]; ring
    _ ≤ Real.exp (p * t) * ∑' j, c j * qq j * poissonTerm t j ^ p :=
        mul_le_mul_of_nonneg_left hcmp hE.le
    _ = _ := hWpp.symm



/-! ### Second derivative of the corrected symbol, double integration -/


lemma evenSeriesDeriv_two_physicalCorrection (β : ℕ → ℝ) (a₀ a₂ r : ℝ)
    (hsum : ∀ ρ : ℝ, Summable (fun j => |β j| * |ρ| ^ (2 * j))) :
    evenSeriesDeriv (physicalCorrection β a₀ a₂) 2 r = evenSeriesDeriv β 2 r + 2 * a₂ := by
  unfold evenSeriesDeriv
  have hsplit : ∀ j : ℕ, physicalCorrection β a₀ a₂ j * (((2 * j).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * j - 2) =
      β j * (((2 * j).descFactorial 2 : ℕ) : ℝ) * r ^ (2 * j - 2) + (if j = 1 then 2 * a₂ else 0) := by
    intro j
    rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases j
      · simp [physicalCorrection]
      · simp [physicalCorrection, Nat.descFactorial]
        ring
    · rw [physicalCorrection_of_two_le β a₀ a₂ hj]
      have : j ≠ 1 := by omega
      simp [this]
  have hfin : Summable (fun j : ℕ => (if j = 1 then 2 * a₂ else (0 : ℝ))) :=
    summable_of_ne_finset_zero (s := {1}) fun j hj => by
      have : j ≠ 1 := by simpa using hj
      simp [this]
  simp_rw [hsplit]
  rw [Summable.tsum_add (summable_term β hsum 2 r) hfin]
  congr 1
  rw [tsum_eq_single 1] <;> simp_all

lemma nonneg_of_hasDerivAt_two {g g1 g2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt g (g1 x) x)
    (h2 : ∀ x, HasDerivAt g1 (g2 x) x) (hg2 : ∀ x, 0 ≤ g2 x) (hg10 : g1 0 = 0)
    (hg0 : 0 ≤ g 0) (r : ℝ) : 0 ≤ g r := by
  have hmono : Monotone g1 :=
    monotone_of_deriv_nonneg (fun x => (h2 x).differentiableAt) fun x => by
      rw [(h2 x).deriv]; exact hg2 x
  have hd : Differentiable ℝ g := fun x => (h1 x).differentiableAt
  rcases le_total 0 r with hr | hr
  · have hmg : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      rw [interior_Ici] at hx
      rw [(h1 x).deriv]
      have := hmono (le_of_lt (Set.mem_Ioi.1 hx))
      rwa [hg10] at this
    exact hg0.trans (hmg (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr) hr)
  · have hag : AntitoneOn g (Set.Iic 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hd.continuous.continuousOn
        hd.differentiableOn ?_
      intro x hx
      rw [interior_Iic] at hx
      rw [(h1 x).deriv]
      have := hmono (le_of_lt (Set.mem_Iio.1 hx))
      rwa [hg10] at this
    exact hg0.trans (hag (Set.mem_Iic.2 hr) (Set.mem_Iic.2 le_rfl) hr)



/-! ### Target theorem thm:IN-CONVEXIFICATION -/


theorem exists_convex_reference {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {β : ℕ → ℝ}
    {B κ R : ℝ} (hadm : IsAdmissibleWith p b β B κ R) :
    ∃ a₀ a₂ η : ℝ, 0 ≤ a₀ ∧ 0 ≤ a₂ ∧ 0 < η ∧
      -- S = W + a₀ + a₂ r² is a convex auxiliary reference with margin η
      IsConvexReferenceWith p b (physicalCorrection β a₀ a₂) (B + a₀ + a₂ / b ^ 2) η ∧
      (∀ r : ℝ, evenSeries (physicalCorrection β a₀ a₂) r = evenSeries β r + a₀ + a₂ * r ^ 2) ∧
      -- η F ≤ S ≤ ∑|s_j| r^{2j} ≤ (B + a₀ + a₂/b²) F on all of ℝ
      (∀ r : ℝ,
        η * factorialSymbol p b r ≤ evenSeries (physicalCorrection β a₀ a₂) r ∧
        evenSeries (physicalCorrection β a₀ a₂) r ≤
          ∑' j : ℕ, |physicalCorrection β a₀ a₂ j| * r ^ (2 * j) ∧
        (∑' j : ℕ, |physicalCorrection β a₀ a₂ j| * r ^ (2 * j)) ≤
          (B + a₀ + a₂ / b ^ 2) * factorialSymbol p b r) ∧
      -- exact compensation of energies, for every charge sequence q = (Q_{2j}(u))_j whose W-energy is evaluated
      (∀ q : ℕ → ℝ, Summable (fun j : ℕ => β j * q j) →
        Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j * q j) ∧
        chargeEnergy β q =
          chargeEnergy (physicalCorrection β a₀ a₂) q - a₀ * q 0 - a₂ * q 1) := by
  obtain ⟨hB, hκ, hR, hbound, hlow⟩ := hadm
  have hp0 : 0 < p := by linarith
  have hsβ := abs_summable_of_abs_bound (b := b) hp0 hbound
  have hωb : ∀ j, |factorialWeight p b j| ≤ 1 * factorialWeight p b j := fun j => by
    rw [one_mul, abs_of_nonneg (factorialWeight_nonneg p b j)]
  have hsω := abs_summable_of_abs_bound (b := b) hp0 hωb
  -- Step 1: W'' ≥ (κ/2) F'' for |r| large
  obtain ⟨R1, hR1⟩ := second_derivative_comparison hp hb hB hκ hbound
  have hpp : ∀ r : ℝ, max R1 R ≤ |r| →
      (κ / 2) * evenSeriesDeriv (factorialWeight p b) 2 r ≤ evenSeriesDeriv β 2 r := by
    intro r hr
    have h1 : R1 ≤ |r| := (le_max_left _ _).trans hr
    have h2 : R ≤ |(|r|)| := by rw [abs_abs]; exact (le_max_right _ _).trans hr
    have := hR1 |r| h1 (hlow |r| h2)
    rwa [evenSeriesDeriv_two_abs, evenSeriesDeriv_two_abs] at this
  set η : ℝ := κ / 4 with hη
  have hηpos : 0 < η := by positivity
  -- Step 2: compact bound
  have hcontω : Continuous (evenSeriesDeriv (factorialWeight p b) 2) :=
    continuous_iff_continuousAt.2 fun x =>
      (hasDerivAt_evenSeriesDeriv (factorialWeight p b) hsω 2 x).continuousAt
  have hcontβ : Continuous (evenSeriesDeriv β 2) :=
    continuous_iff_continuousAt.2 fun x => (hasDerivAt_evenSeriesDeriv β hsβ 2 x).continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -(max R1 R)) (b := max R1 R)).exists_bound_of_continuousOn
    (f := fun r => η * evenSeriesDeriv (factorialWeight p b) 2 r - evenSeriesDeriv β 2 r)
    ((continuous_const.mul hcontω).sub hcontβ).continuousOn
  set a₂ : ℝ := max M 0 / 2 with ha₂
  set a₀ : ℝ := max 0 (η - β 0) with ha₀
  have ha₂0 : 0 ≤ a₂ := by positivity
  have ha₀0 : 0 ≤ a₀ := le_max_left _ _
  set s := physicalCorrection β a₀ a₂ with hs
  have hBS : 0 < B + a₀ + a₂ / b ^ 2 := by positivity
  have hsabs : ∀ j, |s j| ≤ (B + a₀ + a₂ / b ^ 2) * factorialWeight p b j :=
    physicalCorrection_abs_le hb hbound ha₀0 ha₂0
  have hsS := abs_summable_of_abs_bound (b := b) hp0 hsabs
  have hSpp : ∀ r, evenSeriesDeriv s 2 r = evenSeriesDeriv β 2 r + 2 * a₂ := fun r =>
    evenSeriesDeriv_two_physicalCorrection β a₀ a₂ r hsβ
  have hFpp0 : ∀ r, 0 ≤ evenSeriesDeriv (factorialWeight p b) 2 r := fun r =>
    evenSeriesDeriv_two_nonneg (fun j => factorialWeight_nonneg p b j) r
  have hcurv : ∀ r, η * evenSeriesDeriv (factorialWeight p b) 2 r ≤ evenSeriesDeriv s 2 r := by
    intro r
    rw [hSpp]
    by_cases hr : |r| ≤ max R1 R
    · have hmem : r ∈ Set.Icc (-(max R1 R)) (max R1 R) := ⟨by linarith [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
      have := hM r hmem
      rw [Real.norm_eq_abs] at this
      have h1 := (abs_le.1 this).2
      have h2 : M ≤ 2 * a₂ := by rw [ha₂]; linarith [le_max_left M 0]
      linarith
    · have := hpp r (le_of_lt (not_le.1 hr))
      have h3 : η * evenSeriesDeriv (factorialWeight p b) 2 r ≤
          (κ / 2) * evenSeriesDeriv (factorialWeight p b) 2 r :=
        mul_le_mul_of_nonneg_right (by rw [hη]; linarith) (hFpp0 r)
      linarith
  have hS0 : η ≤ evenSeries s 0 := by
    rw [evenSeries_zero, hs, physicalCorrection_zero]
    have : η - β 0 ≤ a₀ := le_max_right _ _
    linarith
  have hconv : IsConvexReferenceWith p b s (B + a₀ + a₂ / b ^ 2) η :=
    ⟨hBS, hηpos, hsabs, hS0, fun r => by
      have hFeq : factorialSymbol p b = evenSeries (factorialWeight p b) := rfl
      rw [iteratedDeriv_evenSeries s hsS 2, hFeq, iteratedDeriv_evenSeries _ hsω 2]
      exact hcurv r⟩
  have hsumβr : ∀ r : ℝ, Summable (fun j : ℕ => β j * r ^ (2 * j)) :=
    fun r => evenSeries_summable_of_bound hp0 hbound r
  have hsumsr : ∀ r : ℝ, Summable (fun j : ℕ => s j * r ^ (2 * j)) :=
    fun r => evenSeries_summable_of_bound hp0 hsabs r
  have hnn : ∀ r, η * factorialSymbol p b r ≤ evenSeries s r := by
    intro r
    have hg := nonneg_of_hasDerivAt_two
      (g := fun x => evenSeries s x - η * evenSeries (factorialWeight p b) x)
      (g1 := fun x => evenSeriesDeriv s 1 x - η * evenSeriesDeriv (factorialWeight p b) 1 x)
      (g2 := fun x => evenSeriesDeriv s 2 x - η * evenSeriesDeriv (factorialWeight p b) 2 x)
      (fun x => by
        have h1 := hasDerivAt_evenSeriesDeriv s hsS 0 x
        have h2 := hasDerivAt_evenSeriesDeriv (factorialWeight p b) hsω 0 x
        rw [evenSeriesDeriv_zero] at h1 h2
        exact h1.sub (h2.const_mul η))
      (fun x => by
        have h1 := hasDerivAt_evenSeriesDeriv s hsS 1 x
        have h2 := hasDerivAt_evenSeriesDeriv (factorialWeight p b) hsω 1 x
        exact h1.sub (h2.const_mul η))
      (fun x => by
        have := hcurv x
        show 0 ≤ evenSeriesDeriv s 2 x - η * evenSeriesDeriv (factorialWeight p b) 2 x
        linarith)
      (by
        show evenSeriesDeriv s 1 0 - η * evenSeriesDeriv (factorialWeight p b) 1 0 = 0
        rw [evenSeriesDeriv_one_zero, evenSeriesDeriv_one_zero]; ring)
      (by
        show 0 ≤ evenSeries s 0 - η * evenSeries (factorialWeight p b) 0
        rw [evenSeries_zero (factorialWeight p b), factorialWeight_zero]
        linarith [hS0]) r
    have hg' : 0 ≤ evenSeries s r - η * evenSeries (factorialWeight p b) r := hg
    show η * evenSeries (factorialWeight p b) r ≤ evenSeries s r
    linarith
  have hupper : ∀ r : ℝ, evenSeries s r ≤ ∑' j : ℕ, |s j| * r ^ (2 * j) := by
    intro r
    have hsm : Summable (fun j : ℕ => |s j| * r ^ (2 * j)) := by
      have := hsS |r|
      refine this.congr fun j => ?_
      rw [abs_abs, Even.pow_abs ⟨j, by omega⟩]
    refine Summable.tsum_le_tsum (fun j => ?_) (hsumsr r) hsm
    have : 0 ≤ r ^ (2 * j) := Even.pow_nonneg ⟨j, by omega⟩ r
    exact mul_le_mul_of_nonneg_right (le_abs_self _) this
  have hupper2 : ∀ r : ℝ, (∑' j : ℕ, |s j| * r ^ (2 * j)) ≤
      (B + a₀ + a₂ / b ^ 2) * factorialSymbol p b r := by
    intro r
    have hsm : Summable (fun j : ℕ => |s j| * r ^ (2 * j)) := by
      have := hsS |r|
      refine this.congr fun j => ?_
      rw [abs_abs, Even.pow_abs ⟨j, by omega⟩]
    have hF := factorialSymbol_summable hp0 b r
    have := Summable.tsum_le_tsum (g := fun j => (B + a₀ + a₂ / b ^ 2) * (factorialWeight p b j * r ^ (2 * j)))
      (fun j => by
        have h0 : 0 ≤ r ^ (2 * j) := Even.pow_nonneg ⟨j, by omega⟩ r
        calc |s j| * r ^ (2 * j) ≤ ((B + a₀ + a₂ / b ^ 2) * factorialWeight p b j) * r ^ (2 * j) :=
              mul_le_mul_of_nonneg_right (hsabs j) h0
          _ = _ := by ring) hsm (hF.mul_left _)
    rw [tsum_mul_left] at this
    exact this
  refine ⟨a₀, a₂, η, ha₀0, ha₂0, hηpos, hconv, fun r => ?_, fun r => ⟨hnn r, hupper r, hupper2 r⟩, ?_⟩
  · exact evenSeries_physicalCorrection β a₀ a₂ r (hsumβr r)
  · intro q hq
    exact chargeEnergy_physicalCorrection β q a₀ a₂ hq


end NlsGge.Signed
