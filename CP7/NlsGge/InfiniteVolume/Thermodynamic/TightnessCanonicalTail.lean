import NlsGge.InfiniteVolume.Thermodynamic.TightnessStaticEnergy
import NlsGge.InfiniteVolume.Thermodynamic.TightnessCutoffAssembly

/-! ST-09 and the proved static energy bound give tightness of the canonical
weighted laws for periods at least one. Every input Prop is kept complete. -/
set_option autoImplicit false
noncomputable section
open scoped NNReal ENNReal ContDiff
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP08Probe
namespace NlsGge.Thermodynamic.ST01Static
variable (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      IsFourierCanonicalLimit β L hL μ →
    ∀ S : ℝ → SmoothPeriodic L → SmoothPeriodic L,
      (∀ u, S 0 u = u) →
      (∀ u : SmoothPeriodic L,
        Continuous (fun q : ℝ × ℝ => (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => deriv (S q.1 u).val.toFun q.2) ∧
        Continuous (fun q : ℝ × ℝ => iteratedDeriv 2 (S q.1 u).val.toFun q.2)) →
      (∀ (u : SmoothPeriodic L) (t x : ℝ),
        HasDerivAt (fun s => (S s u).val.toFun x)
          (-Complex.I * (-iteratedDeriv 2 (S t u).val.toFun x +
            2 * ((‖(S t u).val.toFun x‖ ^ 2 : ℝ) : ℂ) * (S t u).val.toFun x)) t) →
      (∀ m : ℕ, 1 ≤ m → @Measurable (SmoothPeriodic L) (PeriodicSobolev L m) _
        (borel (PeriodicSobolev L m)) (physicalSobolevEmbedding L hL m)) ∧
      (∀ t : ℝ, Measurable (S t) ∧ μ.map (S t) = μ) ∧
      (∀ y : ℝ, Measurable (CP7FP08Probe.periodTranslate L y) ∧
        μ.map (CP7FP08Probe.periodTranslate L y) = μ) ∧
      (∀ α : ℝ, Measurable (phaseRotate L α) ∧ μ.map (phaseRotate L α) = μ))


variable (hMO01 :
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
        ∃ CW : ℝ, 0 ≤ CW ∧
          ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ),
        IsConvexReferenceWith p b σ BS η →
        ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            CP7FP01Probe.IsFourierCanonicalLimit
              (fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0)
              L (lt_of_lt_of_le one_pos hL) μ →
            (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ) < ⊤ ∧
            factorialWeight p b j / L *
              (∫⁻ u, ENNReal.ofReal (NlsGge.Hierarchy.Positive.periodCharge j L u.val.toFun) ∂μ).toReal ≤
                C * ((j : ℝ) + 1) ^ (p / 2 - 1)))

include hFP08 hMO01

theorem canonical_cutoff_norm_tails
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (σ : ℝ) (hσ : 1 < σ) (hσp : σ < p / 2) (sys : GevreyCutoffSystem σ)
    (s a : ℝ) (ha : p / 2 < a)
    (L : ℕ → {L : ℝ // 0 < L}) (hL : ∀ n, 1 ≤ (L n).val)
    (ν : (n : ℕ) → ProbabilityMeasure (SmoothPeriodic (L n).val))
    (hν : ∀ n, IsFourierCanonicalLimit β (L n).val (L n).property (ν n : Measure _))
    (lam : ℕ → ProbabilityMeasure (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)))
    (hlam : ∀ n, (lam n).map (fun u => u.val) = (ν n).map (fun u => u.val)) :
    ∀ m, ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ n,
      (lam n : Measure (LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s)))
        {u : LocalSpace sys (convexSobolevWeight (lt_trans two_pos hp) hsc s) | (R : ℝ≥0∞) <
        localNormSq sys (convexSobolevWeight (lt_trans two_pos hp) hsc (a / p)) m u.val} ≤ ε := by
  let w := convexSobolevWeight (lt_trans two_pos hp) hsc s
  let X := LocalSpace sys w
  letI : PolishSpace X := localConvexWeighted_polishSpace' sys hp hb hsc (zero_lt_one.trans hσ) hσp s
  have hi : Continuous (fun u : X => u.val) :=
    continuous_localSpace_inclusion_convex (lt_trans two_pos hp) hb hsc sys
  have hie : MeasurableEmbedding (fun u : X => u.val) := hi.measurableEmbedding Subtype.val_injective
  let P : ℕ → ProbabilityMeasure SmoothLocal := fun n => (ν n).map (fun u => u.val)
  obtain ⟨M, hM⟩ := static_expected_cell_bound hFP08 hMO01 p a b hp hb ha β hβ
  have hcells : ∀ Q ∈ Set.range P, ∀ k : ℤ,
      (∫⁻ u, (∫⁻ x in Set.Icc (k : ℝ) ((k : ℝ) + 1), PositiveEnergy.energy p a b u x)
        ∂(Q : Measure SmoothLocal)) ≤ M := by
    rintro _ ⟨n, rfl⟩ k
    rw [ProbabilityMeasure.toMeasure_map, lintegral_map
      (LocalizedTightness.measurable_integrated_energy p a b _) measurable_subtype_coe]
    exact hM (L n).val (hL n) (ν n) (hν n) k
  intro m ε hε
  obtain ⟨R₀, hR₀, hRbound⟩ := (sys.compact m).isBounded.exists_pos_norm_le
  have hsupp : tsupport (sys.ζ m) ⊆ Set.Icc (-R₀) R₀ := by
    intro x hx
    exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hRbound x hx)
  obtain ⟨C, Ψ, _, _, _, _, _, hprob⟩ := localized_norm_tightness_of_completed_energy
    p b a hp hb (le_trans (by linarith only [hp] : 0 ≤ p / 2) ha.le) sc hsc
    σ hσ hσp (sys.ζ m) (sys.smooth m) (sys.compact m) ⟨sys.smooth m, sys.gevrey m⟩
    (-R₀) R₀ (by linarith only [hR₀]) hsupp (sys.T m) (sys.T_pos m) (sys.cell m)
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt ENNReal.one_ne_top hε.ne'
  obtain ⟨R, hR⟩ := (hprob (Set.range P) M hcells).2 δ hδ
  refine ⟨R, fun n => ?_⟩
  let E : Set SmoothLocal := {u | (R : ℝ≥0∞) <
    cellWeightedNormSq (convexSobolevWeight (lt_trans two_pos hp) hsc (a / p)) (sys.T m)
      (fun x => (sys.ζ m x : ℂ) * u.toFun x)}
  have heq : (lam n : Measure X) {u | (R : ℝ≥0∞) <
      localNormSq sys (convexSobolevWeight (lt_trans two_pos hp) hsc (a / p)) m u.val} =
      (P n : Measure SmoothLocal) E := by
    calc (lam n : Measure X) {u | (R : ℝ≥0∞) <
          localNormSq sys (convexSobolevWeight (lt_trans two_pos hp) hsc (a / p)) m u.val}
        = (lam n : Measure X) ((fun u : X => u.val) ⁻¹' E) := rfl
      _ = ((lam n : Measure X).map (fun u : X => u.val)) E := (hie.map_apply (lam n : Measure X) E).symm
      _ = (P n : Measure SmoothLocal) E :=
        congrArg (fun Q : ProbabilityMeasure SmoothLocal => (Q : Measure SmoothLocal) E) (hlam n)
  rw [heq]
  have hh := hR (P n) ⟨n, rfl⟩ 0
  simp only [add_zero] at hh
  exact hh.trans (by simpa only [mul_one] using hδε.le)

end NlsGge.Thermodynamic.ST01Static
