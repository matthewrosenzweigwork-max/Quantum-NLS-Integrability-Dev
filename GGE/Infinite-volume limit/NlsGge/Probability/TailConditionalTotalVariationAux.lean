import Mathlib
import NlsGge.Probability.TotalVariationDefinitions
import NlsGge.Probability.ReverseMartingale

/-! PB-20 auxiliary helpers (generic; owned by the PB-20 worker; not the main theorem).
Helper (d): total variation of a probability measure with a real density `g` against `p` equals `1 - ∫ min(g,1) dp`.
Route: for measurable D, Q(D) - p(D) = ∫_D (g - 1) dp. Pointwise max(g-1,0) = g - min(g,1) and
max(1-g,0) = 1 - min(g,1) give the upper bound 1 - ∫ min(g,1) dp; the set {1 ≤ g} attains it. -/

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace NlsGge.Probability

lemma max_sub_one_eq_sub_min {g : ℝ} (hg : 0 ≤ g) : max (g - 1) 0 = g - min g 1 := by
  rcases le_total g 1 with h | h
  · rw [min_eq_left h, max_eq_right (by linarith : g - 1 ≤ 0)]
    ring
  · rw [min_eq_right h, max_eq_left (by linarith : (0 : ℝ) ≤ g - 1)]

lemma max_one_sub_eq_one_sub_min {g : ℝ} : max (1 - g) 0 = 1 - min g 1 := by
  rcases le_total g 1 with h | h
  · rw [min_eq_left h, max_eq_left (by linarith : (0 : ℝ) ≤ 1 - g)]
  · rw [min_eq_right h, max_eq_right (by linarith : 1 - g ≤ 0)]
    ring

lemma setIntegral_le_integral_max {E : Type*} [MeasurableSpace E] {p : Measure E} [IsProbabilityMeasure p]
    {φ : E → ℝ} (hφ : Integrable φ p) (D : Set E) :
    ∫ x in D, φ x ∂p ≤ ∫ x, max (φ x) 0 ∂p := by
  have hpos : Integrable (fun x => max (φ x) 0) p := hφ.pos_part
  calc ∫ x in D, φ x ∂p ≤ ∫ x in D, max (φ x) 0 ∂p :=
        setIntegral_mono hφ.integrableOn hpos.integrableOn (fun x => le_max_left _ _)
    _ ≤ ∫ x, max (φ x) 0 ∂p :=
        setIntegral_le_integral hpos (Filter.Eventually.of_forall fun x => le_max_right _ _)

theorem probabilityTV_eq_one_sub_integral_min {E : Type*} [MeasurableSpace E]
    (p Q : Measure E) [IsProbabilityMeasure p] [IsProbabilityMeasure Q]
    (g : E → ℝ) (hgm : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgi : Integrable g p)
    (hg1 : ∫ x, g x ∂p = 1)
    (hQ : ∀ D : Set E, MeasurableSet D → Q.real D = ∫ x in D, g x ∂p) :
    probabilityTV Q p = 1 - ∫ x, min (g x) 1 ∂p := by
  have hhi : Integrable (fun x => min (g x) 1) p := by
    refine Integrable.mono' hgi (hgm.min measurable_const).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg0 x) zero_le_one)]
    exact min_le_left _ _
  have hintP : ∫ x, max (g x - 1) 0 ∂p = 1 - ∫ x, min (g x) 1 ∂p := by
    have hfun : (fun x => max (g x - 1) 0) = fun x => g x - min (g x) 1 :=
      funext fun x => max_sub_one_eq_sub_min (hg0 x)
    rw [hfun, integral_sub hgi hhi, hg1]
  have hintN : ∫ x, max (1 - g x) 0 ∂p = 1 - ∫ x, min (g x) 1 ∂p := by
    have hfun : (fun x => max (1 - g x) 0) = fun x => 1 - min (g x) 1 :=
      funext fun x => max_one_sub_eq_one_sub_min
    rw [hfun, integral_sub (integrable_const (1 : ℝ)) hhi]
    simp
  have hdiff : ∀ D : Set E, MeasurableSet D → Q.real D - p.real D = ∫ x in D, (g x - 1) ∂p := by
    intro D hD
    rw [integral_sub hgi.integrableOn (integrable_const (1 : ℝ)).integrableOn, hQ D hD]
    simp
  have hneg : ∀ D : Set E, ∫ x in D, (g x - 1) ∂p = -∫ x in D, (1 - g x) ∂p := by
    intro D
    rw [← integral_neg]
    congr 1
    funext x
    ring
  have hup : ∀ D : Set E, MeasurableSet D → |Q.real D - p.real D| ≤ 1 - ∫ x, min (g x) 1 ∂p := by
    intro D hD
    rw [hdiff D hD, abs_le]
    have hA := setIntegral_le_integral_max (hgi.sub (integrable_const (1 : ℝ))) D
    have hB := setIntegral_le_integral_max ((integrable_const (1 : ℝ)).sub hgi) D
    have hA' : ∫ x in D, (g x - 1) ∂p ≤ 1 - ∫ x, min (g x) 1 ∂p := by
      rw [← hintP]; exact hA
    have hB' : ∫ x in D, (1 - g x) ∂p ≤ 1 - ∫ x, min (g x) 1 ∂p := by
      rw [← hintN]; exact hB
    rw [hneg D] at *
    constructor <;> linarith
  have hD0 : MeasurableSet {x : E | 1 ≤ g x} := measurableSet_le measurable_const hgm
  have hval : ∫ x in {x : E | 1 ≤ g x}, (g x - 1) ∂p = 1 - ∫ x, min (g x) 1 ∂p := by
    rw [← hintP, ← integral_indicator hD0]
    congr 1
    funext x
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
    split_ifs with hx
    · rw [max_eq_left (by linarith)]
    · push_neg at hx
      rw [max_eq_right (by linarith)]
  have hlow : 1 - ∫ x, min (g x) 1 ∂p ≤ probabilityTV Q p := by
    rw [← hval]
    have h := abs_real_sub_le_probabilityTV Q p hD0
    rw [hdiff _ hD0] at h
    exact le_trans (le_abs_self _) h
  haveI : Nonempty {D : Set E // MeasurableSet D} := ⟨⟨∅, MeasurableSet.empty⟩⟩
  apply le_antisymm
  · unfold probabilityTV
    exact ciSup_le fun D => hup D.1 D.2
  · exact hlow

/-- Helper (c): for an integrable Z with mean one and a decreasing sequence of sub-sigma-fields whose intersection is
Pc-trivial, the conditional expectations converge to one, Pc-almost everywhere (wrapper of PB-07). -/
theorem tail_condExp_tendsto_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (ℰ : ℕ → MeasurableSpace Ω) (hℰ : ∀ n, ℰ n ≤ mΩ) (hdec : ∀ n, ℰ (n + 1) ≤ ℰ n)
    (Z : Ω → ℝ) (hZ : Integrable Z P) (hmean : ∫ y, Z y ∂P = 1)
    (htriv : ∀ A : Set (Ωc mΩ P),
      @MeasurableSet (Ωc mΩ P) (⨅ n, completedSigmaIn mΩ P (ℰ n)) A → Pc mΩ P A = 0 ∨ Pc mΩ P A = 1) :
    ∀ᵐ x ∂(Pc mΩ P), Tendsto (fun n => condExp (completedSigmaIn mΩ P (ℰ n)) (Pc mΩ P) Z x) atTop (𝓝 1) := by
  obtain ⟨h1, -, h3⟩ := reverse_conditional_expectation_limit P ℰ hℰ hdec Z hZ
  filter_upwards [h1, h3 htriv] with x hx1 hx3
  rw [hx3, hmean] at hx1
  exact hx1

end NlsGge.Probability
