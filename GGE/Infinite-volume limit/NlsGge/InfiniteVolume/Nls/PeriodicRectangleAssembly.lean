import NlsGge.InfiniteVolume.Nls.PeriodicCanonicalRectangles

/-! NS-14 assembly with the original conclusion and complete conditional inputs.
Concrete realization and independent statement/proof acceptance are separate gates. -/
set_option autoImplicit false
noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported ContDiff
open MeasureTheory Filter NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7FP01Probe
namespace NlsGge.InfiniteVolume.Nls

theorem cluster_rectangle_energy_bound
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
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
      (∀ α : ℝ, Measurable (CP7FP08Probe.phaseRotate L α) ∧ μ.map (CP7FP08Probe.phaseRotate L α) = μ))
    (hMO01 :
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
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)) :
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a));
      S < ⊤ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ P : ProbabilityMeasure SmoothNlsPath,
          (∃ L : ℕ → {r : ℝ // 0 < r},
          Tendsto L atTop atTop ∧
          Tendsto (fun n => Pν (L n)) atTop (𝓝 P)) →
          ∀ τ₀ τ₁ x₀ x₁ : ℝ, τ₀ ≤ τ₁ → x₀ ≤ x₁ →
            let bound := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) *
              ENNReal.ofReal (x₁ - x₀) * S;
            (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
              PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) ≤ bound ∧
            bound < ⊤ := by
  intro T ν hν Pν S
  obtain ⟨C, hC, hfinite⟩ := periodic_finite_rectangle_bound_of_MO01_FP08
    hFP08 hMO01 hPeriodicFlow p a b hp hb β hβ
  refine ⟨damping_series_lt_top p a ha, C, hC, fun P hcluster τ₀ τ₁ x₀ x₁ _ _ => ?_⟩
  obtain ⟨L, hL, hweak⟩ := hcluster
  have hevent : ∀ᶠ n in atTop, (1 : ℝ) ≤ (L n).val :=
    hL.eventually (eventually_ge_atTop (⟨1, one_pos⟩ : {r : ℝ // 0 < r}))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hevent
  let Pn : ℕ → ProbabilityMeasure SmoothNlsPath := fun n => (ν (L (n + N))).map
    (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
      hPeriodicFlow (L (n + N)).val (L (n + N)).property).2.choose
  apply cluster_energy_rectangle_le_of_finite_charge_bounds p a b C ha τ₀ τ₁ x₀ x₁
    Pn P (hweak.comp (tendsto_add_atTop_nat N))
  intro M n
  exact hfinite M (L (n + N)).val (hN (n + N) (Nat.le_add_left N n))
    (ν (L (n + N))) (hν (L (n + N))) τ₀ τ₁ x₀ x₁

/-- Definitional equality of the full exported Prop with the literal approved
conditional command. This checks the type, not realization of the inputs. -/
theorem cluster_rectangle_energy_bound_type_eq_approved :
    ((fun {P : Prop} (_ : P) => P) @cluster_rectangle_energy_bound) =
    (∀
    (p a b : ℝ) (β : ℕ → ℝ)
    (hp : 2 < p) (hb : 0 < b) (ha : p / 2 < a) (hap : a < p - 1)
    (hβ : NlsGge.Signed.IsAdmissible p b β)
    (hFP08 :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
    ∀ (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)), IsProbabilityMeasure μ →
      CP7FP08Probe.IsFourierCanonicalLimit β L hL μ →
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
      (∀ α : ℝ, Measurable (CP7FP08Probe.phaseRotate L α) ∧ μ.map (CP7FP08Probe.phaseRotate L α) = μ))
    (hMO01 :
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
    (hPeriodicFlow : PeriodicLawsConditional.FlowStatement)
    (μ : ProbabilityMeasure SmoothLocal)
    (hST02 :
      (∀ L : {L : ℝ // 0 < L},
        ∃! ν : ProbabilityMeasure (SmoothPeriodic L.val),
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν : Measure (SmoothPeriodic L.val))) ∧
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L},
          CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ : Measure SmoothLocal)))) ∧
      (∀ μ' : ProbabilityMeasure SmoothLocal,
        (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
          (∀ L : {L : ℝ // 0 < L},
            CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
          ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
            Tendsto (fun L : {L : ℝ // 0 < L} =>
              ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
              atTop (𝓝 (∫ u : SmoothLocal, f u ∂(μ' : Measure SmoothLocal)))) → μ' = μ)),
    let T := fun L : {L : ℝ // 0 < L} =>
      (PeriodicLawsConditional.approved_flow_smooth_borel_trajectory
        hPeriodicFlow L.val L.property).2.choose
    ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
      (∀ L : {L : ℝ // 0 < L},
        CP7FP01Probe.IsFourierCanonicalLimit β L.val L.property (ν L : Measure (SmoothPeriodic L.val))) →
      let Pν : {L : ℝ // 0 < L} → ProbabilityMeasure SmoothNlsPath := fun L => (ν L).map (T L)
      let S : ℝ≥0∞ := ∑' j : ℕ, ENNReal.ofReal (((j : ℝ) + 1) ^ (p / 2 - 1 - a));
      S < ⊤ ∧ ∃ C : ℝ, 0 < C ∧
        ∀ P : ProbabilityMeasure SmoothNlsPath,
          (∃ L : ℕ → {r : ℝ // 0 < r},
          Tendsto L atTop atTop ∧
          Tendsto (fun n => Pν (L n)) atTop (𝓝 P)) →
          ∀ τ₀ τ₁ x₀ x₁ : ℝ, τ₀ ≤ τ₁ → x₀ ≤ x₁ →
            let bound := ENNReal.ofReal C * ENNReal.ofReal (τ₁ - τ₀) *
              ENNReal.ofReal (x₁ - x₀) * S;
            (∫⁻ u, (∫⁻ t in Set.Icc τ₀ τ₁, ∫⁻ x in Set.Icc x₀ x₁,
              PositiveEnergy.energy p a b (evaluate t u) x) ∂(P : Measure SmoothNlsPath)) ≤ bound ∧
            bound < ⊤) := rfl

end NlsGge.InfiniteVolume.Nls
