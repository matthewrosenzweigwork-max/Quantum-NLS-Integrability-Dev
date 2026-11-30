import NlsGge.Final.HI.Final

/-! # N-20 type-identity pins for the `_concrete` hierarchy exports, module `NlsGge.Final.HierarchyPins`

For each exported hIN-free root (IN-HIERARCHY-PERIODIC, HI-13, HI-02, HI-05, HI-06) two pins:
 (a) `@Eq Prop (<approved statement body, hIN := inBirkhoff_holds>) (type_of% @<root>_concrete) := rfl`, where the body is
     the text of the approved hIN-staged statement (HI-13/HI-02: p4-hi/HI13HI02Statements.lean e41d02b3; HI-05/HI-06:
     p2-hi/HI05HI06Statements.lean 5c553352; IN-HP: IN-HIERARCHY-PERIODIC/hc_r97_statement.lean af159f34, NOT statement.lean
     f9001df3) with the binder `(hIN : ...)` deleted and `hIN` replaced by `inBirkhoff_holds`;
 (b) `type_of% @<root>_concrete = type_of% (<approved base theorem> inBirkhoff_holds) := rfl`.
HI-16 form B and HI-03 are unconditional exports and need no pin of this kind.  Each block is under the opens and namespace
of the original (P9Final eb8178a9 L45610-45839).  Pins are anonymous `example`s: no new declaration is exported. -/

section HierarchyPinsINHP
set_option autoImplicit false
noncomputable section
namespace NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

open MeasureTheory NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.Signed.Periodic.CP7FP01Probe
open scoped NNReal

/- N-20 pin for `periodic_hierarchy_construction_concrete` (approved text af159f34; the body has no `hIN`). -/
example :
    @Eq Prop
    (
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ), 0 < cminus → (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ (L : ℝ) (hL : 0 < L), ∃ Ψ : SmoothPeriodic L → CompatiblePath, ∃ hper : ∀ u, Ψ u ∈ periodicPathSet L,
      -- Borel on smooth periodic fields (equivalently levelwise, `measurable_compatiblePath_iff`)
      Measurable Ψ ∧
      -- packaging of the APPROVED raw stage: the slices of `Ψ u` are smooth `L`-periodic representatives of the
      -- raw `L²` path, at every level and every time (this fixes `Ψ` uniquely: `rawOfPeriodicPath_injective`)
      (∀ u : SmoothPeriodic L, rawOfPeriodicPath L ⟨Ψ u, hper u⟩ = fun n t => rawPathL2 L n u t) ∧
      -- one initial sample
      (∀ u : SmoothPeriodic L, evaluateZero (Ψ u) = u.val) ∧
      -- global joint smooth solutions of all normalized component equations
      (∀ u : SmoothPeriodic L, IsComponentSolution (Ψ u)) ∧
      -- joint-time flows (finite compositions agree independently of order)
      (∀ (u : SmoothPeriodic L) (h : FiniteTimes), ∃ w : SmoothPeriodic L,
        w.val = evaluateZero (shift h 0 (Ψ u)) ∧ shift h 0 (Ψ u) = Ψ w) ∧
      -- the law, for the positive factorial-four canonical law characterized by FP-01
      (∀ μ : Measure (SmoothPeriodic L), IsProbabilityMeasure μ →
        IsFourierCanonicalLimit (positiveFactorialFour c) L hL μ →
          IsProbabilityMeasure (μ.map Ψ) ∧
          (∀ (h : FiniteTimes) (y : ℝ), (μ.map Ψ).map (shift h y) = μ.map Ψ) ∧
          (∀ h : FiniteTimes, (μ.map Ψ).map (fun f => evaluateZero (shift h 0 f)) = μ.map (fun u => u.val)) ∧
          -- Π_L, read on the periodic paths, has the APPROVED raw joint law as its raw image
          @Measure.map _ _ _ rawPathFamilyMeasurable (rawOfPeriodicPath L)
              (μ.map (fun u => (⟨Ψ u, hper u⟩ : PeriodicCompatiblePath L))) = rawPathLaw L μ)
    ) (type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.periodic_hierarchy_construction_concrete) := rfl

example : type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.periodic_hierarchy_construction_concrete =
    type_of% (NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97.periodic_hierarchy_construction NlsGge.InfiniteVolume.Hierarchy.inBirkhoff_holds) := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97
end
end HierarchyPinsINHP

section HierarchyPins
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Hierarchy NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.Signed.Periodic.CP7FP01Probe
open NlsGge.InfiniteVolume.Hierarchy.CP7PeriodicLawsR96 NlsGge.InfiniteVolume.Hierarchy.CP7HierarchyPeriodicR97

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft

/- N-20 pin for `periodic_tightness_and_cluster_properties_concrete`: the approved statement body with `hIN := inBirkhoff_holds`
(`HI13`: approved L24-60) is exactly the type of the exported `_concrete` root. -/
example :
    @Eq Prop
    (
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    -- for every sequence of real periods tending to infinity
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      -- the actual laws Π_L are tight on 𝒞
      IsTightMeasureSet (Set.range fun n => hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n)) ∧
      -- every subsequential weak limit Π ...
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ g, F g ∂P))) →
        -- ... has marginal μ_β^∞ at every fixed finite-support time (ST-02 characterization of μ_β^∞)
        (∀ h : FiniteTimes,
          ∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
            (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
              (ν L : Measure (SmoothPeriodic L.val))) →
            ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
              Tendsto (fun L : {L : ℝ // 0 < L} =>
                ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
                atTop (𝓝 (∫ v : SmoothLocal, f v ∂(P.map
                  (fun g => evaluateZero (shift h 0 g)))))) ∧
        -- ... is invariant under every fixed Θ_{h,y}
        (∀ (h : FiniteTimes) (y : ℝ), P.map (shift h y) = P) ∧
        -- ... and has Π(𝒢) = 1
        P mixedJetClass = 1) ∧
    -- E_{μ_β^∞} ρ_{2k}(u;x) ≤ C (k+1) (k!)^4, one constant independent of k, x
    (∃ C : ℝ, ∀ μ : ProbabilityMeasure SmoothLocal,
      (∀ ν : (L : {L : ℝ // 0 < L}) → ProbabilityMeasure (SmoothPeriodic L.val),
        (∀ L : {L : ℝ // 0 < L}, IsFourierCanonicalLimit (positiveFactorialFour c) L.val L.property
          (ν L : Measure (SmoothPeriodic L.val))) →
        ∀ f : BoundedContinuousFunction SmoothLocal ℝ,
          Tendsto (fun L : {L : ℝ // 0 < L} =>
            ∫ u : SmoothPeriodic L.val, f u.val ∂(ν L : Measure (SmoothPeriodic L.val)))
            atTop (𝓝 (∫ v : SmoothLocal, f v ∂(μ : Measure SmoothLocal)))) →
      ∀ (k : ℕ) (x : ℝ),
        ∫⁻ v, ENNReal.ofReal (NlsGge.Hierarchy.Positive.density k v.toFun x) ∂(μ : Measure SmoothLocal) ≤
          ENNReal.ofReal (C * ((k : ℝ) + 1) * ((k.factorial : ℝ) ^ 4)))
    ) (type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft.periodic_tightness_and_cluster_properties_concrete) := rfl

/- the exported `_concrete` root has exactly the type of the approved hIN-staged theorem at `inBirkhoff_holds`. -/
example : type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft.periodic_tightness_and_cluster_properties_concrete =
    type_of% (NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft.periodic_tightness_and_cluster_properties NlsGge.InfiniteVolume.Hierarchy.inBirkhoff_holds) := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HI13Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft

/- N-20 pin for `ae_mem_common_canonicalPathClass_concrete`: the approved statement body with `hIN := inBirkhoff_holds`
(`HI02`: approved L68-76) is exactly the type of the exported `_concrete` root. -/
example :
    @Eq Prop
    (
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus),
    ∀ (aH : ℝ), 2 < aH →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : Measure CompatiblePath, IsProbabilityMeasure P →
      (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
        Tendsto (fun k => ∫ g, F g ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
          atTop (𝓝 (∫ g, F g ∂P))) →
      P (canonicalPathClass c aH) = 1
    ) (type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft.ae_mem_common_canonicalPathClass_concrete) := rfl

/- the exported `_concrete` root has exactly the type of the approved hIN-staged theorem at `inBirkhoff_holds`. -/
example : type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft.ae_mem_common_canonicalPathClass_concrete =
    type_of% (NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft.ae_mem_common_canonicalPathClass NlsGge.InfiniteVolume.Hierarchy.inBirkhoff_holds) := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HI02Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

/- N-20 pin for `canonical_invariant_and_pathLaw_identified_concrete`: the approved statement body with `hIN := inBirkhoff_holds`
(`HI05`: approved L44-65) is exactly the type of the exported `_concrete` root. -/
example :
    @Eq Prop
    (
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    -- the domain is Borel and carries μ_β^∞; 𝒯 and every Φ_h^H are Borel (asserted before any pushforward)
    MeasurableSet (canonicalDomain c aH) ∧
    (μ : Measure SmoothLocal) (canonicalDomain c aH)ᶜ = 0 ∧
    Measurable (trajectory c cminus cplus hcm hc aH haH) ∧
    (∀ h : FiniteTimes, Measurable (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal))) ∧
    -- (Φ_h^H)_# μ_β^∞ = μ_β^∞ for every finite-support h
    (∀ h : FiniteTimes,
      ((μ : Measure SmoothLocal).comap (Subtype.val : canonicalDomain c aH → SmoothLocal)).map
        (fun v => (action c cminus cplus hcm hc aH haH h v : SmoothLocal)) = μ) ∧
    -- every Borel probability on 𝒞 concentrated on 𝓗 is 𝒯 of its time-zero marginal
    (∀ Λ : Measure CompatiblePath, IsProbabilityMeasure Λ → Λ (canonicalPathClass c aH)ᶜ = 0 →
      Λ = trajectoryLaw c cminus cplus hcm hc aH haH (Λ.map evaluateZero)) ∧
    -- every canonical subsequential hierarchy law is 𝒯_# μ_β^∞
    (∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
      ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ P : ProbabilityMeasure CompatiblePath,
        (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
          Tendsto (fun k => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L (φ k)) (hL (φ k))))
            atTop (𝓝 (∫ f, F f ∂(P : Measure CompatiblePath)))) →
        (P : Measure CompatiblePath) = trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))
    ) (type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft.canonical_invariant_and_pathLaw_identified_concrete) := rfl

/- the exported `_concrete` root has exactly the type of the approved hIN-staged theorem at `inBirkhoff_holds`. -/
example : type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft.canonical_invariant_and_pathLaw_identified_concrete =
    type_of% (NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft.canonical_invariant_and_pathLaw_identified NlsGge.InfiniteVolume.Hierarchy.inBirkhoff_holds) := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HI05Draft

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft
open CP7HI05Draft

/- N-20 pin for `periodicPathLaw_tendsto_concrete`: the approved statement body with `hIN := inBirkhoff_holds`
(`HI06`: approved L86-100) is exactly the type of the exported `_concrete` root. -/
example :
    @Eq Prop
    (
    ∀ (c : ℕ → ℝ≥0) (cminus cplus : ℝ) (hcm : 0 < cminus) (hc : ∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus)
      (aH : ℝ) (haH : 2 < aH) (μ : ProbabilityMeasure SmoothLocal), IsHierarchyLineLaw c μ →
    ∀ (L : ℕ → ℝ) (hL : ∀ n, 0 < L n), Tendsto L atTop atTop →
    -- Π_{L_n} ⇒ 𝒯_# μ_β^∞ on 𝒞 (whole sequence)
    (∀ F : BoundedContinuousFunction CompatiblePath ℝ,
      Tendsto (fun n => ∫ f, F f ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, F f ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal))))) ∧
    -- for every fixed finite J (read on any level m ≥ max J), the J-restricted laws converge weakly in
    -- C^∞_loc(ℝ^J × ℝ; ℂ) ≅ the J-masked level-m paths, to the restriction of the same limit (no J-dependent subsequence)
    (∀ (m : ℕ) (J : Finset (Fin (m + 1))) (G : BoundedContinuousFunction (LevelPath m) ℝ),
      Tendsto (fun n => ∫ f, G (restrictTimes m J f)
          ∂(hierarchyPeriodicPathLaw inBirkhoff_holds c cminus cplus hcm hc (L n) (hL n))) atTop
        (𝓝 (∫ f, G (restrictTimes m J f)
          ∂(trajectoryLaw c cminus cplus hcm hc aH haH (μ : Measure SmoothLocal)))))
    ) (type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft.periodicPathLaw_tendsto_concrete) := rfl

/- the exported `_concrete` root has exactly the type of the approved hIN-staged theorem at `inBirkhoff_holds`. -/
example : type_of% @NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft.periodicPathLaw_tendsto_concrete =
    type_of% (NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft.periodicPathLaw_tendsto NlsGge.InfiniteVolume.Hierarchy.inBirkhoff_holds) := rfl

end NlsGge.InfiniteVolume.Hierarchy.CP7HI06Draft

end
end HierarchyPins
