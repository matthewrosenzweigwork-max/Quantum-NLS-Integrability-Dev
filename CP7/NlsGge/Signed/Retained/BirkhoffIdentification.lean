import NlsGge.Atomic.X.X006
import NlsGge.GK38.AbelianActualPointwiseSolution
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.ThirdConsultation.G6.SobolevBirkhoffCompat
import NlsGge.Atomic.G6.G6013
import NlsGge.Atomic.G6.G6014
import NlsGge.Atomic.G6.G6023
import NlsGge.Atomic.G6.G6027
import NlsGge.Atomic.G6.G6026SupCore
import Armstrong.Work.ActualScalarCartesianModels
import Armstrong.Work.RawBetaRootedPath
import NlsGge.GK38.XiSqCanonical
import NlsGge.GK38.TauGamma
import NlsGge.GK38.XiSqCandidates
import NlsGge.GK38.IsolatingFamily

/-!
# IN-BIRKHOFF identification: the `Classical.choose` selection of the Birkhoff map is harmless

`physicalBirkhoff := sourceFamily.Phi` with `sourceFamily = actualPhysicalLocalFamily =
Classical.choose physicalLocalFamily_with_retained_bounds` (X-006).  Here: EVERY `PhysicalLocalFamily`
has the same `Phi`, because `Phi_formula` is evaluated at real slices only, the real gap root is unique
(`p5Actual_gap_solution_pointwise_unique38`) and the beta-source value is unique

-/

set_option autoImplicit false

open Set NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.GK38
open NlsGge.Atomic.ExistingPhysicalFamily

namespace NlsGge.Signed.Retained

/-- The real-slice value of the gap-correction vector `F n` of ANY family is the unique root of the
real equation in the fixed-gap cube. -/
theorem physicalLocalFamily_F_realSlice_unique (D D' : PhysicalLocalFamily) (n : ℤ)
    (u : PhysicalL2) : D.F n (realSlice u) = D'.F n (realSlice u) := by
  obtain ⟨t, ht1, ht2, hF⟩ := D.F_real n u
  obtain ⟨t', ht1', ht2', hF'⟩ := D'.F_real n u
  obtain ⟨t0, _, huniq⟩ := p5Actual_gap_solution_pointwise_unique38 n u
  have e1 : t = t0 := huniq t ⟨ht1, ht2⟩
  have e2 : t' = t0 := huniq t' ⟨ht1', ht2'⟩
  rw [hF, hF', e1, e2]


/-- The raw beta-source predicate depends on the correction vector only through `F n φ`. -/
theorem gkSourceBetaValue_congr (n m : ℤ) (hmn : m ≠ n)
    (F F' : (k : ℤ) → PotPair → P2Space38 k) (φ : GKPotential38) (h : F n φ.1 = F' n φ.1) (β : ℂ) :
    GKSourceBetaValue38 n m hmn F φ β ↔ GKSourceBetaValue38 n m hmn F' φ β := by
  have hnum : p6PsiNumerator38 n (F n) φ.1 = p6PsiNumerator38 n (F' n) φ.1 := by
    funext z; simp only [p6PsiNumerator38, h]
  have hI : GKRootedArcIntegrand38 n m F φ = GKRootedArcIntegrand38 n m F' φ := by
    funext a t; simp only [GKRootedArcIntegrand38, hnum]
  have hM : GKPathMiddleIntegral38 n m F φ = GKPathMiddleIntegral38 n m F' φ := by
    funext l
    induction l with
    | nil => rfl
    | cons a tail ih => simp only [GKPathMiddleIntegral38, hI, ih]
  simp only [GKSourceBetaValue38, HasGKImproperPathIntegral38, GKPathCompactIntegrable38,
    GKPathTruncatedIntegral38, hI, hM]


theorem physicalLocalFamily_beta_realSlice_unique (D D' : PhysicalLocalFamily) (n : ℤ)
    (u : PhysicalL2) : D.beta n (realSlice u) = D'.beta n (realSlice u) := by
  have hV : realSlice u ∈ D.V := D.V_real ⟨u, rfl⟩
  have hW : realSlice u ∈ D.W := D.V_W hV
  have hV' : realSlice u ∈ D'.V := D'.V_real ⟨u, rfl⟩
  have hW' : realSlice u ∈ D'.W := D'.V_W hV'
  have h1 := (D.beta_spec n ⟨realSlice u, hW⟩ hV).2
  have h2 := (D'.beta_spec n ⟨realSlice u, hW'⟩ hV').2
  simp only at h1 h2
  rw [h1, h2]
  refine tsum_congr fun m => ?_
  have hF := physicalLocalFamily_F_realSlice_unique D D' n u
  unfold gkSourceBeta38
  have hs := Classical.choose_spec
    (gkBetaSourceWellDefined38 D.W D.W_open D.W_real D.W_gk D.F D.F_analytic D.F_zero D.F_period
      n (realSlice u) hW m.1 m.2).1
  have hs' := Classical.choose_spec
    (gkBetaSourceWellDefined38 D'.W D'.W_open D'.W_real D'.W_gk D'.F D'.F_analytic D'.F_zero
      D'.F_period n (realSlice u) hW' m.1 m.2).1
  have hv := (gkSourceBetaValue_congr n m.1 m.2 D.F D'.F ⟨realSlice u, D.W_gk hW⟩ hF _).mpr hs'.1
  exact (hs.2 _ hv).symm

theorem physicalLocalFamily_Phi_unique (D D' : PhysicalLocalFamily) : D.Phi = D'.Phi := by
  funext u
  apply lp.ext
  funext n
  rw [D.Phi_formula u n, D'.Phi_formula u n, physicalLocalFamily_beta_realSlice_unique D D' n u]
  simp only [gk16ActualScalarZMinus38, physicalLocalFamily_F_realSlice_unique D D' n u]


/-- Choice independence of the concrete Birkhoff map: `physicalBirkhoff` (the `Phi` of the single
`Classical.choose` selection) is the `Phi` of EVERY family satisfying the `PhysicalLocalFamily` record. -/
theorem physicalBirkhoff_eq_Phi (D : PhysicalLocalFamily) :
    NlsGge.GKDefinitionDesign.physicalBirkhoff = D.Phi :=
  physicalLocalFamily_Phi_unique actualPhysicalLocalFamily D


/-! ### Level-0 analyticity of the Sobolev restrictions (`G6027` needs `1 ≤ m`) -/

section LevelZero

open NlsGge.ThirdConsultation.G6024S NlsGge.GKDefinitionDesign NlsGge.Birkhoff NlsGge.Sobolev38
open NlsGge.Atomic.Common

/-- At order `0` the sequence embedding is a bijection `h⁰ ≃ ℓ²`. -/
theorem seqEmb_zero_bijective : Function.Bijective (seqEmb 0) := by
  refine ⟨fun a b h => sequenceSobolevEmbed_injective 0 h, fun y => ?_⟩
  have hy : (y : ℤ → ℂ) ∈ seqSobolev38 ((0 : ℕ) : ℝ) :=
    (mem_seqSobolev38_natCast_zero_iff _).2 ((mem_seqSobolev38_zero_iff _).2 y.2)
  refine ⟨carrierMk38 ((0 : ℕ) : ℝ) y hy, ?_⟩
  apply lp.ext
  rw [seqEmb_apply, sequenceSobolevEmbed_coe]
  exact carrierCoe38_mk ((0 : ℕ) : ℝ) _ hy

/-- `h⁰ ≃L[ℝ] ℓ²` through `seqEmb 0`. -/
noncomputable def seqEmbZeroEquiv : SobolevCarrier38 ((0 : ℕ) : ℝ) ≃L[ℝ] lp (fun _ : ℤ => ℂ) 2 :=
  ContinuousLinearEquiv.ofBijective (seqEmb 0)
    (LinearMap.ker_eq_bot.mpr seqEmb_zero_bijective.1)
    (LinearMap.range_eq_top.mpr seqEmb_zero_bijective.2)

theorem seqEmbZeroEquiv_apply (z : SobolevCarrier38 ((0 : ℕ) : ℝ)) :
    seqEmbZeroEquiv z = sequenceSobolevEmbed 0 z := rfl

/-- At order `0` the physical embedding is a bijection `H⁰ ≃ L²`. -/
theorem physEmb_zero_bijective : Function.Bijective (physEmb 0) := by
  refine ⟨fun a b h => physicalSobolevEmbed_injective 0 h, fun w => ?_⟩
  have hw : fourierSeq38 w ∈ seqSobolev38 ((0 : ℕ) : ℝ) :=
    (mem_seqSobolev38_natCast_zero_iff _).2 ((mem_seqSobolev38_zero_iff _).2 (reflectedFourierL2 w).2)
  exact ⟨physicalSobolevRecover 0 w, (physicalSobolevEmbed_recover 0).2 w hw⟩

noncomputable def physEmbZeroEquiv : PhysicalSobolev38 ((0 : ℕ) : ℝ) ≃L[ℝ] PhysicalL2 :=
  ContinuousLinearEquiv.ofBijective (physEmb 0)
    (LinearMap.ker_eq_bot.mpr physEmb_zero_bijective.1)
    (LinearMap.range_eq_top.mpr physEmb_zero_bijective.2)

/-- `birkhoffSobolev 0` is real-analytic: it is `Φ` conjugated by the level-0 identifications. -/
theorem birkhoffSobolev_zero_analytic : AnalyticOnNhd ℝ (birkhoffSobolev 0) Set.univ := by
  have heq : birkhoffSobolev 0 =
      fun u => seqEmbZeroEquiv.symm (physicalBirkhoff (physEmb 0 u)) := by
    funext u
    apply seqEmbZeroEquiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply, seqEmbZeroEquiv_apply, physEmb_apply]
    exact birkhoffSobolev_coe 0 u
  rw [heq]
  intro u _
  have h1 : AnalyticAt ℝ physicalBirkhoff (physEmb 0 u) := G6014.2.2.1 _ (Set.mem_univ _)
  have h2 : AnalyticAt ℝ (fun u => physicalBirkhoff (physEmb 0 u)) u :=
    AnalyticAt.comp (g := physicalBirkhoff) (f := fun u => physEmb 0 u) h1 ((physEmb 0).analyticAt u)
  have hc : AnalyticAt ℝ (fun y => seqEmbZeroEquiv.symm y) (physicalBirkhoff (physEmb 0 u)) :=
    seqEmbZeroEquiv.symm.toContinuousLinearMap.analyticAt _
  exact AnalyticAt.comp (g := fun y => seqEmbZeroEquiv.symm y)
    (f := fun u => physicalBirkhoff (physEmb 0 u)) hc h2

/-- `inverseBirkhoffSobolev 0` is real-analytic. -/
theorem inverseBirkhoffSobolev_zero_analytic :
    AnalyticOnNhd ℝ (inverseBirkhoffSobolev 0) Set.univ := by
  have heq : inverseBirkhoffSobolev 0 =
      fun z => physEmbZeroEquiv.symm (physicalInverseBirkhoff (seqEmb 0 z)) := by
    funext z
    apply physEmbZeroEquiv.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    show physEmb 0 (inverseBirkhoffSobolev 0 z) = _
    rw [physEmb_apply, seqEmb_apply]
    exact inverseBirkhoffSobolev_embed 0 z
  rw [heq]
  intro z _
  have h1 : AnalyticAt ℝ physicalInverseBirkhoff (seqEmb 0 z) := G6014.2.2.2.1 _ (Set.mem_univ _)
  have h2 : AnalyticAt ℝ (fun z => physicalInverseBirkhoff (seqEmb 0 z)) z :=
    AnalyticAt.comp (g := physicalInverseBirkhoff) (f := fun z => seqEmb 0 z) h1 ((seqEmb 0).analyticAt z)
  have hc : AnalyticAt ℝ (fun y => physEmbZeroEquiv.symm y)
      (physicalInverseBirkhoff (seqEmb 0 z)) :=
    physEmbZeroEquiv.symm.toContinuousLinearMap.analyticAt _
  exact AnalyticAt.comp (g := fun y => physEmbZeroEquiv.symm y)
    (f := fun z => physicalInverseBirkhoff (seqEmb 0 z)) hc h2

end LevelZero


section Correspondence

open NlsGge.Atomic.ExistingPhysicalFamily NlsGge.GK38

/-- Source-formula correspondence (GK Book §16, definition of `Ω` and `θ_n = η_n + ∑_{m≠n} β_n^m`):
at a real potential with an OPEN n-th gap and for any rooted path `p` in the n-th isolating disc,
the record's `Phi u n` equals `(ξ_n/2) · γ_n · e^{-i(η_n + β_n)}` with `γ_n = λ⁺_n - λ⁻_n`,
`η_n` the improper path integral of the ψ_n-integrand along `p`, `β_n` the beta sum of the record. -/
theorem Phi_eq_gap_exponential (D : PhysicalLocalFamily) (u : PhysicalL2) (n : ℤ)
    (hgap : lamMinus (realSlice u) n ≠ lamPlus (realSlice u) n)
    (p : GKRootedPiecewisePath38 ⟨realSlice u, D.W_gk (D.W_real ⟨u, rfl⟩)⟩ n) :
    ∃ η : ℂ, HasGKImproperPathIntegral38 n n D.F ⟨realSlice u, D.W_gk (D.W_real ⟨u, rfl⟩)⟩ p η ∧
      D.Phi u n = (xiN38 n (realSlice u) / 2) *
        ((lamPlus (realSlice u) n - lamMinus (realSlice u) n) *
          Complex.exp (-Complex.I * (η + D.beta n (realSlice u)))) := by
  have hW : realSlice u ∈ D.W := D.W_real ⟨u, rfl⟩
  obtain ⟨η, h1, _, h3⟩ :=
    gk16_actual_scalar_models_path38 D.W D.W_gk D.F D.F_period n ⟨realSlice u, hW⟩ hgap p
  refine ⟨η, h1, ?_⟩
  rw [D.Phi_formula u n, h3, mul_assoc, ← Complex.exp_add]
  congr 3
  ring

theorem Phi_eq_gap_exponential_exists (D : PhysicalLocalFamily) (u : PhysicalL2) (n : ℤ)
    (hgap : lamMinus (realSlice u) n ≠ lamPlus (realSlice u) n) :
    ∃ p : GKRootedPiecewisePath38 ⟨realSlice u, D.W_gk (D.W_real ⟨u, rfl⟩)⟩ n,
      ∃ η : ℂ, HasGKImproperPathIntegral38 n n D.F ⟨realSlice u, D.W_gk (D.W_real ⟨u, rfl⟩)⟩ p η ∧
      D.Phi u n = (xiN38 n (realSlice u) / 2) *
        ((lamPlus (realSlice u) n - lamMinus (realSlice u) n) *
          Complex.exp (-Complex.I * (η + D.beta n (realSlice u)))) := by
  obtain ⟨p⟩ := rawBetaRootedPiecewisePathExists38
    (⟨realSlice u, D.W_gk (D.W_real ⟨u, rfl⟩)⟩ : GKPotential38) n
  exact ⟨p, Phi_eq_gap_exponential D u n hgap p⟩

/-- `F_zero` is exactly the vanishing of all omitted periods of the numerator (GK (14.2), `m ≠ n`). -/
theorem p2Fn_eq_zero_iff_periods (n : ℤ) (φ : PotPair) (hφ : φ ∈ gkW) (s : P2Space38 n) :
    p2Fn38 n (φ, s) = 0 ↔
      ∀ m : P2Index38 n, abelianPeriod38 m.1 φ (p2Numerator38 n s) = 0 := by
  constructor
  · intro h m
    have h1 := p2Fn_apply38 n (φ, s) hφ m
    rw [h] at h1
    have h2 : (((n - m.1 : ℤ) : ℂ)) * abelianPeriod38 m.1 φ (p2Numerator38 n s) = 0 := by
      have h0 : (0 : P2Space38 n) m = 0 := rfl
      exact (h1.symm.trans h0 : p2FnCoord38 n (φ, s) m = 0)
    have hne : (((n - m.1 : ℤ) : ℂ)) ≠ 0 := by
      have : m.1 ≠ n := m.2
      have : n - m.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm this)
      exact_mod_cast this
    exact (mul_eq_zero.mp h2).resolve_left hne
  · intro h
    apply Subtype.ext
    funext m
    rw [p2Fn_apply38 n (φ, s) hφ m]
    show (((n - m.1 : ℤ) : ℂ)) * abelianPeriod38 m.1 φ (p2Numerator38 n s) = 0
    rw [h m, mul_zero]



section CollapsedGaps

open Filter Topology

/-- Real potentials with an OPEN `n`-th gap are dense in `L²` (identity theorem for the real-analytic
function `u ↦ γ_n²(u,ū) = (λ⁺_n − λ⁻_n)²`, which is not identically zero at the plane-wave witness). -/
theorem openGap_dense (n : ℤ) :
    Dense {u : PhysicalL2 | lamMinus (realSlice u) n ≠ lamPlus (realSlice u) n} := by
  set f : PhysicalL2 → ℂ := fun u => gamma2 (realSlice u) n with hf
  have hA : AnalyticOnNhd ℝ f Set.univ := by
    intro u _
    have h1 : AnalyticAt ℂ (fun φ : PotPair => gamma2 φ n) (realSlice u) :=
      gamma2_analytic n (realSlice u) (realSlice_mem_gkW u)
    exact AnalyticAt.comp (g := fun φ : PotPair => gamma2 φ n) (f := fun u => realSlice u)
      h1.restrictScalars (realSlice.analyticAt u)
  have hsub : {u : PhysicalL2 | f u ≠ 0} ⊆
      {u : PhysicalL2 | lamMinus (realSlice u) n ≠ lamPlus (realSlice u) n} := by
    intro u hu hEq
    apply hu
    simp only [hf]
    rw [gamma2_value38 (realSlice u) (realSlice_mem_gkW u) n, hEq]
    simp
  refine Dense.mono hsub ?_
  rw [dense_iff_inter_open]
  intro U hU ⟨z0, hz0⟩
  by_contra hne
  have hzero : ∀ u ∈ U, f u = 0 := by
    intro u hu
    by_contra h
    exact hne ⟨u, hu, h⟩
  have hev : f =ᶠ[𝓝 z0] 0 := by
    filter_upwards [hU.mem_nhds hz0] with u hu using hzero u hu
  have hall := hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z0) hev
  have hw := hall (Set.mem_univ (a5OpenWitness38 n))
  simp only [hf, Pi.zero_apply] at hw
  rw [a5OpenWitness_gamma2_38] at hw
  norm_num at hw

/-- The coordinate maps of the Birkhoff map are continuous. -/
theorem Phi_coord_continuous (D : PhysicalLocalFamily) (n : ℤ) :
    Continuous (fun u => D.Phi u n) :=
  ((lp.evalCLM (p := (2 : ENNReal)) (E := fun _ : ℤ => ℂ) (𝕜 := ℝ) n).continuous).comp D.Phi_continuous

/-- Collapsed gaps: any continuous function that agrees with `Phi_n` on real potentials with an open
`n`-th gap (e.g. the explicit GK expression of `Phi_eq_gap_exponential`) agrees with `Phi_n` everywhere;
so the record's value at collapsed gaps is the unique continuous extension of the GK expression. -/
theorem Phi_eq_of_agree_on_openGaps (D : PhysicalLocalFamily) (n : ℤ) (g : PhysicalL2 → ℂ)
    (hg : Continuous g)
    (hagree : ∀ u, lamMinus (realSlice u) n ≠ lamPlus (realSlice u) n → g u = D.Phi u n) :
    ∀ u, g u = D.Phi u n := by
  have h := Continuous.ext_on (openGap_dense n) hg (Phi_coord_continuous D n) hagree
  exact fun u => congrFun h u


end CollapsedGaps

end Correspondence

end NlsGge.Signed.Retained
