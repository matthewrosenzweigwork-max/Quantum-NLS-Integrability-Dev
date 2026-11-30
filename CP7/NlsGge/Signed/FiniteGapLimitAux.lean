import Mathlib

/-!
# FP-04 generic lemmas (statement-shape independent)

(c) `Z = ∫ exp(-R) dγ ∈ (0,1]` for a probability `γ` and `R ≥ 0` a.e.-measurable.
(b) dominated convergence for `exp(-R_k) → exp(-R)` with `R_k ≥ c`: integrals and `L¹` convergence;
    `L¹` convergence of the normalized densities when the normalizers converge to a positive limit.
(a) `L¹` convergence of densities against a fixed measure implies convergence of the integrals of every
    bounded measurable (in particular bounded continuous) test, through a fixed a.e.-measurable map.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Signed.FiniteGapAux

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

section Normalizer

variable {X : Type*} [MeasurableSpace X] (γ : Measure X)

theorem integrable_exp_neg_of_nonneg [IsFiniteMeasure γ] {R : X → ℝ} (hR : AEMeasurable R γ)
    {c : ℝ} (hc : ∀ᵐ x ∂γ, c ≤ R x) : Integrable (fun x => Real.exp (-R x)) γ := by
  refine Integrable.mono' (integrable_const (Real.exp (-c))) ?_ ?_
  · exact Real.continuous_exp.comp_aestronglyMeasurable hR.aestronglyMeasurable.neg
  · filter_upwards [hc] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)

/-- (c) `0 < Z ≤ 1`. -/
theorem normalizer_pos_le_one [IsProbabilityMeasure γ] {R : X → ℝ} (hR : AEMeasurable R γ)
    (h0 : ∀ᵐ x ∂γ, 0 ≤ R x) :
    0 < ∫ x, Real.exp (-R x) ∂γ ∧ ∫ x, Real.exp (-R x) ∂γ ≤ 1 := by
  have hint := integrable_exp_neg_of_nonneg γ hR h0
  constructor
  · exact integral_exp_pos hint
  · calc ∫ x, Real.exp (-R x) ∂γ ≤ ∫ _x, (1 : ℝ) ∂γ := by
          refine integral_mono_ae hint (integrable_const _) ?_
          filter_upwards [h0] with x hx
          simpa using Real.exp_le_one_iff.2 (by linarith : -R x ≤ 0)
      _ = 1 := by simp

end Normalizer

section DCT

variable {X : Type*} [MeasurableSpace X] (γ : Measure X) [IsFiniteMeasure γ]

/-- (b) dominated convergence for `exp(-R_k) → exp(-R)`. -/
theorem exp_neg_tendsto {R : ℕ → X → ℝ} {R₀ : X → ℝ} (hRk : ∀ k, AEMeasurable (R k) γ)
    (hR₀ : AEMeasurable R₀ γ) {c : ℝ} (hc : ∀ k, ∀ᵐ x ∂γ, c ≤ R k x)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k => R k x) atTop (𝓝 (R₀ x))) :
    Tendsto (fun k => ∫ x, Real.exp (-R k x) ∂γ) atTop (𝓝 (∫ x, Real.exp (-R₀ x) ∂γ)) ∧
    Tendsto (fun k => ∫ x, |Real.exp (-R k x) - Real.exp (-R₀ x)| ∂γ) atTop (𝓝 0) := by
  have hc₀ : ∀ᵐ x ∂γ, c ≤ R₀ x := by
    have hall : ∀ᵐ x ∂γ, ∀ k, c ≤ R k x := ae_all_iff.2 hc
    filter_upwards [hall, hlim] with x hx hl
    exact ge_of_tendsto' hl hx
  have hm : ∀ k, AEStronglyMeasurable (fun x => Real.exp (-R k x)) γ := fun k =>
    Real.continuous_exp.comp_aestronglyMeasurable (hRk k).aestronglyMeasurable.neg
  have hm₀ : AEStronglyMeasurable (fun x => Real.exp (-R₀ x)) γ :=
    Real.continuous_exp.comp_aestronglyMeasurable hR₀.aestronglyMeasurable.neg
  have hb : ∀ k, ∀ᵐ x ∂γ, ‖Real.exp (-R k x)‖ ≤ Real.exp (-c) := fun k => by
    filter_upwards [hc k] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  have hlim' : ∀ᵐ x ∂γ, Tendsto (fun k => Real.exp (-R k x)) atTop (𝓝 (Real.exp (-R₀ x))) := by
    filter_upwards [hlim] with x hx
    exact (Real.continuous_exp.tendsto _).comp hx.neg
  refine ⟨tendsto_integral_of_dominated_convergence (fun _ => Real.exp (-c)) hm
    (integrable_const _) hb hlim', ?_⟩
  have h0 : (0 : ℝ) = ∫ _x, (0 : ℝ) ∂γ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => 2 * Real.exp (-c))
    (fun k => (hm k).sub hm₀ |>.norm) (integrable_const _) (fun k => ?_) ?_
  · filter_upwards [hc k, hc₀] with x hx hx₀
    have h1 : Real.exp (-R k x) ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-R₀ x) ≤ Real.exp (-c) := Real.exp_le_exp.2 (by linarith)
    have p1 := Real.exp_pos (-R k x)
    have p2 := Real.exp_pos (-R₀ x)
    rw [Real.norm_eq_abs, abs_abs, abs_le]; constructor <;> linarith
  · filter_upwards [hlim'] with x hx
    have := (hx.sub_const (Real.exp (-R₀ x))).abs
    simpa using this

end DCT

section Normalized

variable {X : Type*} [MeasurableSpace X] (γ : Measure X)

/-- `L¹` convergence of the normalized densities `e_k/Z_k → e/Z` from `L¹` convergence of `e_k → e` and
`Z_k → Z > 0`, with `Z_k = ∫ e_k`, `Z = ∫ e`. -/
theorem normalized_L1_tendsto {e : ℕ → X → ℝ} {e₀ : X → ℝ}
    (hek : ∀ k, Integrable (e k) γ) (he₀ : Integrable e₀ γ) (hnn : ∀ x, 0 ≤ e₀ x)
    (hL1 : Tendsto (fun k => ∫ x, |e k x - e₀ x| ∂γ) atTop (𝓝 0))
    (hZ : Tendsto (fun k => ∫ x, e k x ∂γ) atTop (𝓝 (∫ x, e₀ x ∂γ)))
    (hZpos : 0 < ∫ x, e₀ x ∂γ) :
    Tendsto (fun k => ∫ x, |e k x / (∫ y, e k y ∂γ) - e₀ x / (∫ y, e₀ y ∂γ)| ∂γ) atTop (𝓝 0) := by
  set Z := ∫ x, e₀ x ∂γ with hZdef
  set Zk : ℕ → ℝ := fun k => ∫ x, e k x ∂γ with hZk
  have hZk_pos : ∀ᶠ k in atTop, Z / 2 < Zk k := hZ.eventually (lt_mem_nhds (by linarith))
  have hinv : Tendsto (fun k => (Zk k)⁻¹) atTop (𝓝 Z⁻¹) :=
    (hZ.inv₀ hZpos.ne')
  -- bound: |e_k/Z_k - e/Z| ≤ |e_k - e|/Z_k + e |1/Z_k - 1/Z|
  have hbound : ∀ᶠ k in atTop, ∫ x, |e k x / Zk k - e₀ x / Z| ∂γ ≤
      (Zk k)⁻¹ * ∫ x, |e k x - e₀ x| ∂γ + |(Zk k)⁻¹ - Z⁻¹| * Z := by
    filter_upwards [hZk_pos] with k hk
    have hZkp : 0 < Zk k := by linarith
    have hpt : ∀ x, |e k x / Zk k - e₀ x / Z| ≤
        (Zk k)⁻¹ * |e k x - e₀ x| + |(Zk k)⁻¹ - Z⁻¹| * e₀ x := by
      intro x
      have : e k x / Zk k - e₀ x / Z = (Zk k)⁻¹ * (e k x - e₀ x) + ((Zk k)⁻¹ - Z⁻¹) * e₀ x := by
        field_simp
        ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 hZkp), abs_of_nonneg (hnn x)]
    calc ∫ x, |e k x / Zk k - e₀ x / Z| ∂γ
        ≤ ∫ x, ((Zk k)⁻¹ * |e k x - e₀ x| + |(Zk k)⁻¹ - Z⁻¹| * e₀ x) ∂γ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) ?_
            (Filter.Eventually.of_forall hpt)
          exact (((hek k).sub he₀).abs.const_mul _).add (he₀.const_mul _)
      _ = (Zk k)⁻¹ * ∫ x, |e k x - e₀ x| ∂γ + |(Zk k)⁻¹ - Z⁻¹| * Z := by
          have hA : Integrable (fun x => (Zk k)⁻¹ * |e k x - e₀ x|) γ :=
            ((hek k).sub he₀).abs.const_mul _
          have hB : Integrable (fun x => |(Zk k)⁻¹ - Z⁻¹| * e₀ x) γ := he₀.const_mul _
          rw [integral_add hA hB, integral_const_mul, integral_const_mul]
  have hup : Tendsto (fun k => (Zk k)⁻¹ * ∫ x, |e k x - e₀ x| ∂γ + |(Zk k)⁻¹ - Z⁻¹| * Z)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (Zk k)⁻¹ * ∫ x, |e k x - e₀ x| ∂γ) atTop (𝓝 (Z⁻¹ * 0)) :=
      hinv.mul hL1
    have h2 : Tendsto (fun k => |(Zk k)⁻¹ - Z⁻¹| * Z) atTop (𝓝 (|Z⁻¹ - Z⁻¹| * Z)) :=
      ((hinv.sub_const Z⁻¹).abs).mul_const Z
    simpa using h1.add h2
  refine squeeze_zero' (Filter.Eventually.of_forall fun k => integral_nonneg fun x => abs_nonneg _)
    hbound hup

end Normalized

section Weak

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (ν : Measure X)

/-- (a) `L¹` convergence of densities gives convergence of the integrals of every bounded measurable
test through a fixed a.e.-measurable map `Φ`. -/
theorem tendsto_integral_map_withDensity {ρ : ℕ → X → ℝ} {ρ₀ : X → ℝ} (hρk : ∀ k, ∀ x, 0 ≤ ρ k x)
    (hρ₀ : ∀ x, 0 ≤ ρ₀ x) (hik : ∀ k, Integrable (ρ k) ν) (hi₀ : Integrable ρ₀ ν)
    (hL1 : Tendsto (fun k => ∫ x, |ρ k x - ρ₀ x| ∂ν) atTop (𝓝 0))
    {Φ : X → Y} (hΦ : AEMeasurable Φ ν) {G : Y → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ y, |G y| ≤ C) :
    Tendsto (fun k => ∫ y, G y ∂(Measure.map Φ (ν.withDensity fun x => ENNReal.ofReal (ρ k x))))
      atTop (𝓝 (∫ y, G y ∂(Measure.map Φ (ν.withDensity fun x => ENNReal.ofReal (ρ₀ x))))) := by
  have hmap : ∀ f : X → ℝ, (∀ x, 0 ≤ f x) → Integrable f ν →
      ∫ y, G y ∂(Measure.map Φ (ν.withDensity fun x => ENNReal.ofReal (f x))) =
        ∫ x, f x * G (Φ x) ∂ν := by
    intro f hf0 hfi
    have hΦ' : AEMeasurable Φ (ν.withDensity fun x => ENNReal.ofReal (f x)) :=
      hΦ.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [integral_map hΦ' hG.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ (hfi.1.aemeasurable.ennreal_ofReal)
        (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    congr 1; funext x
    rw [ENNReal.toReal_ofReal (hf0 x), smul_eq_mul]
  simp_rw [hmap _ (hρk _) (hik _), hmap _ hρ₀ hi₀]
  have hGm : AEStronglyMeasurable (fun x => G (Φ x)) ν := hG.aestronglyMeasurable.comp_aemeasurable hΦ
  have hGb : ∀ x, ‖G (Φ x)‖ ≤ C := fun x => by rw [Real.norm_eq_abs]; exact hC _
  have hd : ∀ k, |∫ x, ρ k x * G (Φ x) ∂ν - ∫ x, ρ₀ x * G (Φ x) ∂ν| ≤
      C * ∫ x, |ρ k x - ρ₀ x| ∂ν := by
    intro k
    rw [← integral_sub ((hik k).mul_bdd hGm (Filter.Eventually.of_forall hGb)) (hi₀.mul_bdd hGm (Filter.Eventually.of_forall hGb))]
    refine (abs_integral_le_integral_abs).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
      (((hik k).sub hi₀).abs.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    show |ρ k x * G (Φ x) - ρ₀ x * G (Φ x)| ≤ C * |ρ k x - ρ₀ x|
    rw [← sub_mul, abs_mul]
    have := hC (Φ x)
    nlinarith [abs_nonneg (ρ k x - ρ₀ x)]
  have hs : Tendsto (fun k => C * ∫ x, |ρ k x - ρ₀ x| ∂ν) atTop (𝓝 0) := by
    simpa using hL1.const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun k => norm_nonneg _) (fun k => by rw [Real.norm_eq_abs]; exact hd k) hs

end Weak

section Combined

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (γ : Measure X) [IsFiniteMeasure γ]

omit [IsFiniteMeasure γ] in
theorem inv_smul_withDensity_exp {R : X → ℝ} {Z : ℝ} (hZ : 0 < Z) :
    (ENNReal.ofReal Z)⁻¹ • γ.withDensity (fun x => ENNReal.ofReal (Real.exp (-R x))) =
      γ.withDensity (fun x => ENNReal.ofReal (Real.exp (-R x) / Z)) := by
  have hne : (ENNReal.ofReal Z)⁻¹ ≠ ⊤ := by
    rw [ENNReal.inv_ne_top]; exact (ENNReal.ofReal_pos.2 hZ).ne'
  rw [← withDensity_smul' _ _ hne]
  congr 1; funext x
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_inv_of_pos hZ, mul_comm]

/-- Combined step: if `R_k ≥ c` converge a.e. to `R₀`, the normalized laws
`(Z_k)⁻¹ e^{-R_k} γ` pushed through a fixed a.e.-measurable `Φ` converge weakly (against every bounded
measurable test) to the pushforward of `(Z)⁻¹ e^{-R₀} γ`; also the normalizers converge. -/
theorem weak_tendsto_normalized_exp [NeZero γ] {R : ℕ → X → ℝ} {R₀ : X → ℝ} (hRk : ∀ k, AEMeasurable (R k) γ)
    (hR₀ : AEMeasurable R₀ γ) {c : ℝ} (hc : ∀ k, ∀ᵐ x ∂γ, c ≤ R k x)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k => R k x) atTop (𝓝 (R₀ x)))
    {Φ : X → Y} (hΦ : AEMeasurable Φ γ) {G : Y → ℝ} (hG : Measurable G) {C : ℝ}
    (hC : ∀ y, |G y| ≤ C) :
    Tendsto (fun k => ∫ x, Real.exp (-R k x) ∂γ) atTop (𝓝 (∫ x, Real.exp (-R₀ x) ∂γ)) ∧
    0 < ∫ x, Real.exp (-R₀ x) ∂γ ∧
    Tendsto (fun k => ∫ y, G y ∂(Measure.map Φ
        ((ENNReal.ofReal (∫ x, Real.exp (-R k x) ∂γ))⁻¹ •
          γ.withDensity fun x => ENNReal.ofReal (Real.exp (-R k x))))) atTop
      (𝓝 (∫ y, G y ∂(Measure.map Φ
        ((ENNReal.ofReal (∫ x, Real.exp (-R₀ x) ∂γ))⁻¹ •
          γ.withDensity fun x => ENNReal.ofReal (Real.exp (-R₀ x)))))) := by
  obtain ⟨hZ, hL1⟩ := exp_neg_tendsto γ hRk hR₀ hc hlim
  have hc₀ : ∀ᵐ x ∂γ, c ≤ R₀ x := by
    have hall : ∀ᵐ x ∂γ, ∀ k, c ≤ R k x := ae_all_iff.2 hc
    filter_upwards [hall, hlim] with x hx hl
    exact ge_of_tendsto' hl hx
  have hi : ∀ k, Integrable (fun x => Real.exp (-R k x)) γ := fun k =>
    integrable_exp_neg_of_nonneg γ (hRk k) (hc k)
  have hi₀ := integrable_exp_neg_of_nonneg γ hR₀ hc₀
  have hZpos : 0 < ∫ x, Real.exp (-R₀ x) ∂γ := integral_exp_pos hi₀
  have hZkpos : ∀ k, 0 < ∫ x, Real.exp (-R k x) ∂γ := fun k => integral_exp_pos (hi k)
  refine ⟨hZ, hZpos, ?_⟩
  simp_rw [inv_smul_withDensity_exp γ (hZkpos _), inv_smul_withDensity_exp γ hZpos]
  have hL1' := normalized_L1_tendsto γ (e := fun k x => Real.exp (-R k x))
    (e₀ := fun x => Real.exp (-R₀ x)) hi hi₀ (fun x => (Real.exp_pos _).le) hL1 hZ hZpos
  exact tendsto_integral_map_withDensity γ
    (ρ := fun k x => Real.exp (-R k x) / ∫ y, Real.exp (-R k y) ∂γ)
    (ρ₀ := fun x => Real.exp (-R₀ x) / ∫ y, Real.exp (-R₀ y) ∂γ)
    (fun k x => div_nonneg (Real.exp_pos _).le (hZkpos k).le)
    (fun x => div_nonneg (Real.exp_pos _).le hZpos.le)
    (fun k => (hi k).div_const _) (hi₀.div_const _) hL1' hΦ hG hC

/-- Bounded continuous tests on a Borel space. -/
theorem weak_tendsto_normalized_exp_bcf [NeZero γ] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {R : ℕ → X → ℝ} {R₀ : X → ℝ} (hRk : ∀ k, AEMeasurable (R k) γ)
    (hR₀ : AEMeasurable R₀ γ) {c : ℝ} (hc : ∀ k, ∀ᵐ x ∂γ, c ≤ R k x)
    (hlim : ∀ᵐ x ∂γ, Tendsto (fun k => R k x) atTop (𝓝 (R₀ x)))
    {Φ : X → Y} (hΦ : AEMeasurable Φ γ) (G : Y →ᵇ ℝ) :
    Tendsto (fun k => ∫ y, G y ∂(Measure.map Φ
        ((ENNReal.ofReal (∫ x, Real.exp (-R k x) ∂γ))⁻¹ •
          γ.withDensity fun x => ENNReal.ofReal (Real.exp (-R k x))))) atTop
      (𝓝 (∫ y, G y ∂(Measure.map Φ
        ((ENNReal.ofReal (∫ x, Real.exp (-R₀ x) ∂γ))⁻¹ •
          γ.withDensity fun x => ENNReal.ofReal (Real.exp (-R₀ x)))))) :=
  (weak_tendsto_normalized_exp γ hRk hR₀ hc hlim hΦ G.continuous.measurable
    (C := ‖G‖) (fun y => by simpa using G.norm_coe_le_norm y)).2.2

end Combined

end NlsGge.Signed.FiniteGapAux
