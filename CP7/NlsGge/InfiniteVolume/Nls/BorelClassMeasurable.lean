import NlsGge.InfiniteVolume.Nls.BorelClassJets
import NlsGge.InfiniteVolume.Nls.BorelClassShift

/-!
# NS-07 helper: Borel measurability of the averaged-measure map

CP7 NS-07, proof:NS-07 second and third paragraphs.  Rectangle integrals are Borel in the path
(`Measurable.lintegral_prod_right'` replaces the source's continuity-plus-monotone-limit argument),
the local-energy-integrability locus is Borel, and `u ↦ ν_N^u` (zero off that locus) is Borel into
`LocalPositiveMeasure` once the vague topology is second countable (PB-14, taken as the typeclass
hypothesis `[SecondCountableTopology LocalPositiveMeasure]` in this file).
-/

noncomputable section
open scoped ENNReal NNReal Topology CompactlySupported
open MeasureTheory Filter NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Nls

open Probability

/-- The jointly measurable density on `path × spacetime`. -/
def pathDensityHat (p a b : ℝ) (q : SmoothNlsPath × (ℝ × ℝ)) : ℝ≥0∞ :=
  PositiveEnergy.energy p a b (evaluate q.2.1 q.1) q.2.2

theorem measurable_pathDensityHat (p a b : ℝ) : Measurable (pathDensityHat p a b) :=
  measurable_pathDensity_uncurried p a b

theorem measurable_pathDensity (p a b : ℝ) (u : SmoothNlsPath) :
    Measurable (pathDensity p a b u) := by
  have h : Measurable (fun z : ℝ × ℝ => pathDensityHat p a b (u, z)) :=
    (measurable_pathDensityHat p a b).comp
      (measurable_const.prodMk (measurable_id : Measurable (fun z : ℝ × ℝ => z)))
  exact h

theorem measurable_rectIntegral (p a b : ℝ) (S : Set (ℝ × ℝ)) :
    Measurable (fun u : SmoothNlsPath => ∫⁻ z in S, pathDensity p a b u z) :=
  Measurable.lintegral_prod_right' (ν := volume.restrict S) (measurable_pathDensityHat p a b)

/-- The local-energy-integrability locus is Borel. -/
theorem measurableSet_localEnergyIntegrable (p a b : ℝ) :
    MeasurableSet {u : SmoothNlsPath | LocalEnergyIntegrable (pathDensity p a b u)} := by
  have h : {u : SmoothNlsPath | LocalEnergyIntegrable (pathDensity p a b u)} =
      ⋂ m : ℕ, {u | (∫⁻ z in Set.Icc (-((m : ℝ) + 1), -((m : ℝ) + 1)) (((m : ℝ) + 1), ((m : ℝ) + 1)),
        pathDensity p a b u z) < ⊤} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hu m
      exact hu.2 _ (by positivity)
    · intro hu
      refine ⟨(measurable_pathDensity p a b u).aemeasurable, fun R hR => ?_⟩
      obtain ⟨m, hm⟩ := exists_nat_ge R
      refine lt_of_le_of_lt (lintegral_mono_set ?_) (hu m)
      intro z hz
      rw [Set.mem_Icc, Prod.le_def, Prod.le_def] at hz ⊢
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hz
      simp only at h1 h2 h3 h4 ⊢
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [h]
  exact MeasurableSet.iInter fun m =>
    measurableSet_lt (measurable_rectIntegral p a b _) measurable_const

open scoped Classical in
/-- The averaged time measure at integer radius `N+1`, and the zero measure off the
local-energy-integrability locus. -/
def avgMeasureOrZero (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath) : Measure ℝ :=
  if LocalEnergyIntegrable (pathDensity p a b u) then
    avgCoeff ((N : ℝ) + 1) • winMeasure (pathDensity p a b u) ((N : ℝ) + 1) 0
  else 0

theorem avgMeasureOrZero_of_mem (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath)
    (h : LocalEnergyIntegrable (pathDensity p a b u)) :
    avgMeasureOrZero p a b N u =
      avgCoeff ((N : ℝ) + 1) • winMeasure (pathDensity p a b u) ((N : ℝ) + 1) 0 := by
  unfold avgMeasureOrZero
  simp only [h, ite_true]

theorem avgMeasureOrZero_of_not_mem (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath)
    (h : ¬ LocalEnergyIntegrable (pathDensity p a b u)) :
    avgMeasureOrZero p a b N u = 0 := by
  unfold avgMeasureOrZero
  simp only [h, ite_false]

theorem avgMeasureOrZero_isFiniteMeasureOnCompacts (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath) :
    IsFiniteMeasureOnCompacts (avgMeasureOrZero p a b N u) := by
  by_cases h : LocalEnergyIntegrable (pathDensity p a b u)
  · rw [avgMeasureOrZero_of_mem p a b N u h]
    have := winMeasure_isFiniteMeasureOnCompacts _ h ((N : ℝ) + 1) 0
    infer_instance
  · rw [avgMeasureOrZero_of_not_mem p a b N u h]
    infer_instance

/-- The candidate Borel map `u ↦ ν_N^u` into locally finite measures. -/
def avgMeasureMap (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath) : LocalPositiveMeasure :=
  ⟨avgMeasureOrZero p a b N u, avgMeasureOrZero_isFiniteMeasureOnCompacts p a b N u⟩

theorem measurable_windowDensity (p a b r : ℝ) :
    Measurable (fun q : SmoothNlsPath × ℝ =>
      ∫⁻ x in Set.Icc (0 - r) (0 + r), pathDensity p a b q.1 (q.2, x)) := by
  have hf : Measurable (fun w : (SmoothNlsPath × ℝ) × ℝ =>
      pathDensityHat p a b (w.1.1, (w.1.2, w.2))) :=
    (measurable_pathDensityHat p a b).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc (0 - r) (0 + r))) hf

theorem lintegral_avgMeasure_of_mem (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath)
    (h : LocalEnergyIntegrable (pathDensity p a b u)) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    ∫⁻ t, ENNReal.ofReal (φ t) ∂(avgMeasureOrZero p a b N u) =
      avgCoeff ((N : ℝ) + 1) • ∫⁻ t, (∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
          pathDensity p a b u (t, x)) * ENNReal.ofReal (φ t) := by
  rw [avgMeasureOrZero_of_mem p a b N u h, lintegral_smul_measure]
  congr 1
  unfold winMeasure
  have hG : Measurable (fun t : ℝ => ∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
      pathDensity p a b u (t, x)) := by
    have h0 := (measurable_windowDensity p a b ((N : ℝ) + 1)).comp
      (measurable_const.prodMk (measurable_id : Measurable (fun t : ℝ => t)) :
        Measurable (fun t : ℝ => (u, t)))
    exact h0
  exact lintegral_withDensity_eq_lintegral_mul₀ hG.aemeasurable
    (g := fun t => ENNReal.ofReal (φ t)) (ENNReal.measurable_ofReal.comp hφ).aemeasurable

theorem integral_avgMeasure_of_mem (p a b : ℝ) (N : ℕ) (u : SmoothNlsPath)
    (h : LocalEnergyIntegrable (pathDensity p a b u)) (ψ : C_c(ℝ, ℝ)) :
    ∫ t, ψ t ∂(avgMeasureOrZero p a b N u) =
      (avgCoeff ((N : ℝ) + 1) • ∫⁻ t, (∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
          pathDensity p a b u (t, x)) * ENNReal.ofReal (ψ t)).toReal -
      (avgCoeff ((N : ℝ) + 1) • ∫⁻ t, (∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
          pathDensity p a b u (t, x)) * ENNReal.ofReal (-ψ t)).toReal := by
  have := avgMeasureOrZero_isFiniteMeasureOnCompacts p a b N u
  have hint : Integrable (fun t => ψ t) (avgMeasureOrZero p a b N u) := integrable_cc ψ _
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint,
    lintegral_avgMeasure_of_mem p a b N u h (fun t => ψ t) ψ.continuous.measurable,
    lintegral_avgMeasure_of_mem p a b N u h (fun t => -ψ t) ψ.continuous.measurable.neg]

theorem measurable_lintegral_window (p a b r : ℝ) (φ : ℝ → ℝ) (hφ : Measurable φ) :
    Measurable (fun u : SmoothNlsPath => ∫⁻ t, (∫⁻ x in Set.Icc (0 - r) (0 + r),
      pathDensity p a b u (t, x)) * ENNReal.ofReal (φ t)) := by
  have hf : Measurable (fun q : SmoothNlsPath × ℝ => (∫⁻ x in Set.Icc (0 - r) (0 + r),
      pathDensity p a b q.1 (q.2, x)) * ENNReal.ofReal (φ q.2)) :=
    (measurable_windowDensity p a b r).mul
      ((ENNReal.measurable_ofReal.comp hφ).comp measurable_snd)
  exact Measurable.lintegral_prod_right' (ν := volume) hf

theorem measurable_integral_avgMeasure (p a b : ℝ) (N : ℕ) (ψ : C_c(ℝ, ℝ)) :
    Measurable (fun u : SmoothNlsPath => ∫ t, ψ t ∂(avgMeasureOrZero p a b N u)) := by
  classical
  have hL := measurableSet_localEnergyIntegrable p a b
  obtain ⟨X, hXdef⟩ : ∃ X : SmoothNlsPath → ℝ, X = fun u : SmoothNlsPath =>
      (avgCoeff ((N : ℝ) + 1) • ∫⁻ t, (∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
          pathDensity p a b u (t, x)) * ENNReal.ofReal (ψ t)).toReal -
      (avgCoeff ((N : ℝ) + 1) • ∫⁻ t, (∫⁻ x in Set.Icc (0 - ((N : ℝ) + 1)) (0 + ((N : ℝ) + 1)),
          pathDensity p a b u (t, x)) * ENNReal.ofReal (-ψ t)).toReal := ⟨_, rfl⟩
  have hX : Measurable X := by
    rw [hXdef]
    simp only [ENNReal.smul_def]
    exact (((measurable_lintegral_window p a b _ (fun t => ψ t)
      ψ.continuous.measurable).const_mul _).ennreal_toReal).sub
      (((measurable_lintegral_window p a b _ (fun t => -ψ t)
      ψ.continuous.measurable.neg).const_mul _).ennreal_toReal)
  have hmeas : Measurable (fun u : SmoothNlsPath =>
      if LocalEnergyIntegrable (pathDensity p a b u) then X u else 0) :=
    Measurable.ite hL hX measurable_const
  have e : (fun u : SmoothNlsPath => ∫ t, ψ t ∂(avgMeasureOrZero p a b N u)) =
      fun u : SmoothNlsPath => if LocalEnergyIntegrable (pathDensity p a b u) then X u else 0 := by
    funext u
    by_cases h : LocalEnergyIntegrable (pathDensity p a b u)
    · simp only [h, ite_true]
      rw [hXdef]
      exact integral_avgMeasure_of_mem p a b N u h ψ
    · simp only [h, ite_false]
      rw [avgMeasureOrZero_of_not_mem p a b N u h]
      simp
  rw [e]
  exact hmeas

/-- `u ↦ ν_N^u` is Borel into locally finite measures, given second countability of the vague
topology (consequence of PB-14, not assumed outside this typeclass argument). -/
theorem measurable_avgMeasureMap [SecondCountableTopology LocalPositiveMeasure]
    (p a b : ℝ) (N : ℕ) : Measurable (avgMeasureMap p a b N) := by
  have hb : (borel LocalPositiveMeasure) = MeasurableSpace.generateFrom
      {s | ∃ f : C_c(ℝ, ℝ), ∃ U : Set ℝ, IsOpen U ∧
        s = {μ : LocalPositiveMeasure | testIntegral f μ ∈ U}} :=
    borel_eq_generateFrom_of_subbasis (t := vagueTopology) rfl
  have key : Measurable[SmoothNlsPath.instMeasurableSpace, MeasurableSpace.generateFrom
      {s | ∃ f : C_c(ℝ, ℝ), ∃ U : Set ℝ, IsOpen U ∧
        s = {μ : LocalPositiveMeasure | testIntegral f μ ∈ U}}] (avgMeasureMap p a b N) := by
    refine measurable_generateFrom ?_
    intro s hs
    obtain ⟨f, U, hU, hs2⟩ := hs
    subst hs2
    exact (measurable_integral_avgMeasure p a b N f) hU.measurableSet
  exact key.mono le_rfl hb.le

end NlsGge.InfiniteVolume.Nls
