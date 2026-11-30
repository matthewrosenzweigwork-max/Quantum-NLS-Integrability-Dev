import NlsGge.InfiniteVolume.Hierarchy.BorelClassGrowth
import NlsGge.Hierarchy.Positive.Coercivity

/-!
# HI-12, part 2: `𝓗` is Borel (hard-chain, round 72)

Source route (proof:HI-12): for fixed `n, T, L, N` the finite-cutoff box energy is a supremum over times of integrals of
a finite density sum, each density a polynomial in finitely many jets.  We use lower semicontinuity (Fatou along
sequences; `𝒞` is Polish) of `f ↦ ∫⁻_{[-L,L]} e^H_{1/2,N}(f_n(t);x) dx`, which makes every sublevel set closed;
the supremum over `t` is an intersection of closed sets, and the remaining quantifiers are countable.

* `continuous_density_at`: `f ↦ ρ_{2k}(f_n(t,·))(x)` is continuous (certified `density_eq_eval_rhoPoly`);
* `continuous_truncatedEnergy_at`, `measurable_truncatedEnergy_at`;
* `isClosed_lintegral_le`: a generic Fatou closedness lemma;
* `measurableSet_canonicalPathClass`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff ComplexConjugate

namespace NlsGge.InfiniteVolume.Hierarchy

theorem density_levelSlice_eq (f : CompatiblePath) (n k : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    NlsGge.Hierarchy.Positive.density k (levelSlice f n t) x =
      MvPolynomial.eval (fun v : Fin (k + 1) × Bool =>
        if v.2 then ((f.val n).jet (spatialWord n v.1) (t, x)).im
        else ((f.val n).jet (spatialWord n v.1) (t, x)).re) (NlsGge.Hierarchy.Positive.rhoPoly k) := by
  rw [NlsGge.Hierarchy.Positive.density_eq_eval_rhoPoly (levelSlice_smooth f n t)]
  congr 2
  funext v
  simp only [NlsGge.Hierarchy.Positive.realJet, levelSlice_iteratedDeriv]

theorem continuous_jetComponent (n : ℕ) (α : LevelPath.JetIndex n) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    Continuous (fun f : CompatiblePath => (f.val n).jet α (t, x)) := by
  have hc : Continuous (fun f : CompatiblePath => ((f, (t, x)) : CompatiblePath × ((Fin (n + 1) → ℝ) × ℝ))) :=
    continuous_id.prodMk continuous_const
  exact (continuous_levelJet n α).comp hc

theorem continuous_density_at (n k : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    Continuous (fun f : CompatiblePath => NlsGge.Hierarchy.Positive.density k (levelSlice f n t) x) := by
  have e := funext fun f : CompatiblePath => density_levelSlice_eq f n k t x
  rw [e]
  refine (MvPolynomial.continuous_eval _).comp (continuous_pi fun v => ?_)
  rcases v with ⟨i, b⟩
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact Complex.continuous_re.comp (continuous_jetComponent n (spatialWord n i) t x)
  · simp only [↓reduceIte]
    exact Complex.continuous_im.comp (continuous_jetComponent n (spatialWord n i) t x)

theorem continuous_truncatedEnergy_at (c : ℕ → ℝ≥0) (aH rH : ℝ) (n N : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    Continuous (fun f : CompatiblePath => truncatedEnergy c aH rH N (levelSlice f n t) x) := by
  unfold truncatedEnergy
  exact continuous_finsetSum _ fun k _ => ENNReal.continuous_ofReal.comp
    (continuous_const.mul (continuous_density_at n k t x))

theorem measurable_truncatedEnergy_at (c : ℕ → ℝ≥0) (aH rH : ℝ) (n N : ℕ) (f : CompatiblePath)
    (t : Fin (n + 1) → ℝ) : Measurable (fun x : ℝ => truncatedEnergy c aH rH N (levelSlice f n t) x) := by
  unfold truncatedEnergy
  exact (continuous_finsetSum _ fun k _ => ENNReal.continuous_ofReal.comp
    (continuous_const.mul (NlsGge.Hierarchy.Positive.continuous_density (levelSlice_smooth f n t) k))).measurable

/-- **Fatou closedness**: if `g(·, x)` is continuous for every `x` and every `g(f, ·)` is measurable, the sublevel sets of
`f ↦ ∫⁻_s g(f,x)` are closed (in a sequential space) -/
theorem isClosed_lintegral_le {X : Type*} [TopologicalSpace X] [SequentialSpace X] (g : X → ℝ → ℝ≥0∞)
    (hg : ∀ x, Continuous (fun f => g f x)) (hm : ∀ f, Measurable (g f)) (s : Set ℝ) (c : ℝ≥0∞) :
    IsClosed {f | ∫⁻ x in s, g f x ≤ c} := by
  refine IsSeqClosed.isClosed fun {fs} {f} hmem hlim => ?_
  have hpt : ∀ x, liminf (fun m => g (fs m) x) atTop = g f x := fun x =>
    (((hg x).tendsto f).comp hlim).liminf_eq
  calc ∫⁻ x in s, g f x = ∫⁻ x in s, liminf (fun m => g (fs m) x) atTop := by
        congr 1; funext x; exact (hpt x).symm
    _ ≤ liminf (fun m => ∫⁻ x in s, g (fs m) x) atTop := lintegral_liminf_le fun m => hm (fs m)
    _ ≤ c := liminf_le_of_frequently_le' (Frequently.of_forall fun m => hmem m)

theorem isClosed_levelBoxEnergy_le (c : ℕ → ℝ≥0) (aH : ℝ) (n T L N : ℕ) (b : ℝ≥0∞) :
    IsClosed {f : CompatiblePath | levelBoxEnergy c aH f n T L N ≤ b} := by
  have e : {f : CompatiblePath | levelBoxEnergy c aH f n T L N ≤ b} =
      ⋂ (t : Fin (n + 1) → ℝ) (_ : t ∈ {t : Fin (n + 1) → ℝ | ∀ i, t i ∈ Icc (-(T : ℝ)) T}),
        {f | ∫⁻ x in Icc (-(L : ℝ)) L, truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x ≤ b} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter, levelBoxEnergy, iSup₂_le_iff]
  rw [e]
  refine isClosed_iInter fun t => isClosed_iInter fun _ => ?_
  have hg1 := fun x : ℝ => continuous_truncatedEnergy_at c aH (1 / 2) n N t x
  have hg2 := fun f : CompatiblePath => measurable_truncatedEnergy_at c aH (1 / 2) n N f t
  exact isClosed_lintegral_le (fun f x => truncatedEnergy c aH (1 / 2) N (levelSlice f n t) x) hg1 hg2 _ b

/-- **`𝓗` is Borel** -/
theorem measurableSet_canonicalPathClass (c : ℕ → ℝ≥0) (aH : ℝ) :
    MeasurableSet (canonicalPathClass c aH) := by
  refine measurableSet_mixedJetClass.inter ?_
  have e : {f : CompatiblePath | ∀ (n T k : ℕ), 1 ≤ T → 1 ≤ k → ∃ M : ℕ, ∀ L N : ℕ, 1 ≤ L →
      levelBoxEnergy c aH f n T L N ≤ ENNReal.ofReal ((M : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ)))} =
      ⋂ (n : ℕ) (T : ℕ) (k : ℕ), {f | 1 ≤ T → 1 ≤ k → ∃ M : ℕ, ∀ L N : ℕ, 1 ≤ L →
        levelBoxEnergy c aH f n T L N ≤ ENNReal.ofReal ((M : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ)))} := by
    ext f; simp only [mem_ofPred_eq, mem_iInter]
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun T => MeasurableSet.iInter fun k =>
    measurableSet_setOf_imp fun _ => measurableSet_setOf_imp fun _ => ?_
  have e2 : {f : CompatiblePath | ∃ M : ℕ, ∀ L N : ℕ, 1 ≤ L →
      levelBoxEnergy c aH f n T L N ≤ ENNReal.ofReal ((M : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ)))} =
      ⋃ (M : ℕ), ⋂ (L : ℕ) (N : ℕ), {f | 1 ≤ L →
        levelBoxEnergy c aH f n T L N ≤ ENNReal.ofReal ((M : ℝ) * (L : ℝ) ^ (1 + 1 / (k : ℝ)))} := by
    ext f; simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
  rw [e2]
  exact MeasurableSet.iUnion fun M => MeasurableSet.iInter fun L => MeasurableSet.iInter fun N =>
    measurableSet_setOf_imp fun _ => (isClosed_levelBoxEnergy_le c aH n T L N _).measurableSet

end NlsGge.InfiniteVolume.Hierarchy
