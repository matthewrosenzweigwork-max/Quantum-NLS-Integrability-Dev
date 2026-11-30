import NlsGge.InfiniteVolume.Nls.PathSpaces

/-!
# Elementary topology of the admitted smooth jet representations

NS-06 is proved for the admitted field and path topologies by closed jet
embeddings and the locally uniform derivative-limit theorem. The explicit
bounded-sum formulas remain separate; no metric instance is installed here.
-/

open scoped Topology ContDiff Uniformity

namespace NlsGge.InfiniteVolume

namespace SmoothField

variable {U : TopologicalSpace.Opens ℝ}

/-- The order-zero coordinate recovers the field on its actual domain. -/
@[simp] theorem jet_zero_apply (u : SmoothField U) (x : (U : Set ℝ)) :
    u.jet 0 x = u.toFun x := rfl

/-- Zero extension makes the all-derivatives map injective. -/
theorem jet_injective : Function.Injective (fun u : SmoothField U => fun k => u.jet k) := by
  intro u v huv
  apply SmoothField.ext
  funext x
  by_cases hx : x ∈ (U : Set ℝ)
  · exact congrArg (fun j : ℕ → C((U : Set ℝ), ℂ) => j 0 ⟨x, hx⟩) huv
  · rw [u.zero_off x hx, v.zero_off x hx]

/-- The admitted topology is exactly the topology induced by the injective jet map. -/
theorem isEmbedding_jet :
    Topology.IsEmbedding (fun u : SmoothField U => fun k => u.jet k) :=
  jet_injective.isEmbedding_induced

instance instSecondCountableTopology : SecondCountableTopology (SmoothField U) := by
  let : LocallyCompactSpace (U : Set ℝ) := U.isOpen.locallyCompactSpace
  exact TopologicalSpace.secondCountableTopology_induced _ _
    (fun u : SmoothField U => fun k => u.jet k)

instance instT2Space : T2Space (SmoothField U) := isEmbedding_jet.t2Space

theorem continuous_jet (k : ℕ) : Continuous (fun u : SmoothField U => u.jet k) :=
  (continuous_apply k).comp isEmbedding_jet.continuous

/-- Joint point evaluation on each derivative coordinate. -/
theorem continuous_jet_apply (k : ℕ) :
    Continuous (fun z : SmoothField U × (U : Set ℝ) => z.1.jet k z.2) := by
  let : LocallyCompactSpace (U : Set ℝ) := U.isOpen.locallyCompactSpace
  exact (continuous_jet k).fst'.eval continuous_snd

end SmoothField

namespace SmoothNlsPath

/-- A fixed order-zero word; its choice of directions is immaterial. -/
def zeroJetIndex : JetIndex := ⟨0, Fin.elim0⟩

@[simp] theorem mixedPartial_zero (u : SmoothNlsPath) (z : ℝ × ℝ) :
    u.mixedPartial zeroJetIndex z = u.toFun z := rfl

@[simp] theorem jet_zero_apply (u : SmoothNlsPath) (z : ℝ × ℝ) :
    u.jet zeroJetIndex z = u.toFun z := rfl

theorem jet_injective : Function.Injective (fun u : SmoothNlsPath => fun α => u.jet α) := by
  intro u v huv
  apply SmoothNlsPath.ext
  funext z
  exact congrArg (fun j : JetIndex → C(ℝ × ℝ, ℂ) => j zeroJetIndex z) huv

theorem isEmbedding_jet : Topology.IsEmbedding (fun u : SmoothNlsPath => fun α => u.jet α) :=
  jet_injective.isEmbedding_induced

instance instSecondCountableTopology : SecondCountableTopology SmoothNlsPath :=
  TopologicalSpace.secondCountableTopology_induced _ _
    (fun u : SmoothNlsPath => fun α => u.jet α)

instance instT2Space : T2Space SmoothNlsPath := isEmbedding_jet.t2Space

theorem continuous_jet (α : JetIndex) : Continuous (fun u : SmoothNlsPath => u.jet α) :=
  (continuous_apply α).comp isEmbedding_jet.continuous

/-- Joint evaluation of any mixed partial at a variable spacetime point. -/
theorem continuous_mixedPartial_apply (α : JetIndex) :
    Continuous (fun z : SmoothNlsPath × (ℝ × ℝ) => z.1.mixedPartial α z.2) :=
  (continuous_jet α).fst'.eval continuous_snd

/-- Joint point evaluation, as distinguished from field-valued time evaluation. -/
theorem continuous_toFun_apply :
    Continuous (fun z : SmoothNlsPath × (ℝ × ℝ) => z.1.toFun z.2) :=
  continuous_mixedPartial_apply zeroJetIndex

end SmoothNlsPath

namespace SmoothField

/-- Whole-line derivative coordinates, without the redundant univ subtype. -/
noncomputable def wholeJet (k : ℕ) (u : SmoothLocal) : C(ℝ, ℂ) :=
  ⟨iteratedDeriv k u.toFun,
    (contDiffOn_univ.mp (by simpa using u.contDiffOn)).continuous_iteratedDeriv k
      (by exact_mod_cast le_top)⟩

theorem continuous_wholeJet (k : ℕ) : Continuous (wholeJet k) := by
  let e : C(ℝ, (Set.univ : Set ℝ)) := ⟨fun x => ⟨x, Set.mem_univ x⟩,
    continuous_id.subtype_mk _⟩
  change Continuous (fun u : SmoothLocal => (u.jet k).comp e)
  exact (ContinuousMap.continuous_precomp e).comp (continuous_jet (U := ⊤) k)

theorem isEmbedding_wholeJet : Topology.IsEmbedding (fun u : SmoothLocal => fun k => wholeJet k u) := by
  let g : (ℕ → C(ℝ, ℂ)) → (ℕ → C((Set.univ : Set ℝ), ℂ)) :=
    fun j k => (j k).comp ⟨Subtype.val, continuous_subtype_val⟩
  have hg : Continuous g := continuous_pi fun k =>
    (ContinuousMap.continuous_precomp _).comp (continuous_apply k)
  exact isEmbedding_jet.of_comp (continuous_pi continuous_wholeJet) hg

/-- The graph of the derivative relation is closed for compact-open convergence.
This is the locally uniform limit theorem for derivatives, with no assumption
that the limiting functions already come from a smooth field. -/
theorem isClosed_derivativeGraph :
    IsClosed {fg : C(ℝ, ℂ) × C(ℝ, ℂ) | ∀ x, HasDerivAt fg.1 (fg.2 x) x} := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg x
  have h₀ := continuous_fst.tendsto g |>.comp hfg
  have h₁ := continuous_snd.tendsto g |>.comp hfg
  exact hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h₁).tendstoLocallyUniformlyOn
    (Filter.Eventually.of_forall fun n y _ => hf n y)
    (fun y _ => (continuous_eval_const y).tendsto g.1 |>.comp h₀) (Set.mem_univ x)

/-- A compatible chain of continuous derivatives is the actual jet of a smooth
function. This discharges smoothness of the limit, rather than assuming it. -/
theorem exists_wholeJet_of_compatible (j : ℕ → C(ℝ, ℂ))
    (hj : ∀ k x, HasDerivAt (j k) (j (k + 1) x) x) :
    ∃ u : SmoothLocal, ∀ k, wholeJet k u = j k := by
  have hd (k : ℕ) : iteratedDeriv k (j 0) = j k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      exact (hj k x).deriv
  have hs : ContDiff ℝ ∞ (j 0) := by
    apply contDiff_of_differentiable_iteratedDeriv
    intro k _
    rw [hd k]
    exact fun x => (hj k x).differentiableAt
  refine ⟨ofContDiff (j 0) hs, fun k => ?_⟩
  apply ContinuousMap.ext
  intro x
  exact congrFun (hd k) x

theorem isClosed_range_wholeJet :
    IsClosed (Set.range (fun u : SmoothLocal => fun k => wholeJet k u)) := by
  have heq : Set.range (fun u : SmoothLocal => fun k => wholeJet k u) =
      {j : ℕ → C(ℝ, ℂ) | ∀ k x, HasDerivAt (j k) (j (k + 1) x) x} := by
    ext j
    constructor
    · rintro ⟨u, rfl⟩ k x
      have hu : ContDiff ℝ ∞ u.toFun := contDiffOn_univ.mp (by simpa using u.contDiffOn)
      have hd := (hu.differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) x).hasDerivAt
      simpa only [wholeJet, ContinuousMap.coe_mk, iteratedDeriv_succ] using hd
    · intro hj
      obtain ⟨u, hu⟩ := exists_wholeJet_of_compatible j hj
      exact ⟨u, funext hu⟩
  rw [heq]
  have heq' : {j : ℕ → C(ℝ, ℂ) | ∀ k x, HasDerivAt (j k) (j (k + 1) x) x} =
      ⋂ k : ℕ, (fun j : ℕ → C(ℝ, ℂ) => (j k, j (k + 1))) ⁻¹'
        {fg : C(ℝ, ℂ) × C(ℝ, ℂ) | ∀ x, HasDerivAt fg.1 (fg.2 x) x} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage]
  rw [heq']
  exact isClosed_iInter fun k => isClosed_derivativeGraph.preimage
    ((continuous_apply k).prodMk (continuous_apply (k + 1)))

/-- The admitted whole-line smooth-field topology is Polish. -/
theorem polishSpace_smoothLocal : PolishSpace SmoothLocal :=
  (show Topology.IsClosedEmbedding (fun u : SmoothLocal => fun k => wholeJet k u) from
    ⟨isEmbedding_wholeJet, isClosed_range_wholeJet⟩).polishSpace

end SmoothField

namespace SmoothNlsPath

abbrev FullDerivative (k : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × ℝ) ℂ

/-- All coordinate values of one multilinear differential. -/
def wordValues (k : ℕ) : FullDerivative k →ₗ[ℝ] ((Fin k → Fin 2) → ℂ) where
  toFun D α := D (fun i => coordinateDirection (α i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem coordinateDirection_eq_basis (i : Fin 2) :
    coordinateDirection i = Module.Basis.finTwoProd ℝ i := by
  fin_cases i <;> simp [coordinateDirection]

theorem wordValues_injective (k : ℕ) : Function.Injective (wordValues k) := by
  intro D E h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => Module.Basis.finTwoProd ℝ)
  intro α
  change D (fun i => Module.Basis.finTwoProd ℝ (α i)) =
    E (fun i => Module.Basis.finTwoProd ℝ (α i))
  simpa only [wordValues, LinearMap.coe_mk, AddHom.coe_mk,
    coordinateDirection_eq_basis] using congrFun h α

instance instFiniteDimensionalFullDerivative (k : ℕ) : FiniteDimensional ℝ (FullDerivative k) :=
  FiniteDimensional.of_injective (wordValues k) (wordValues_injective k)

noncomputable def fullJet (k : ℕ) (u : SmoothNlsPath) : C(ℝ × ℝ, FullDerivative k) :=
  ⟨iteratedFDeriv ℝ k u.toFun,
    u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)⟩

/-- Coordinate-word convergence controls the entire differential: the
finite-dimensional coordinate-value map is an embedding. -/
theorem continuous_fullJet (k : ℕ) : Continuous (fullJet k) := by
  let e : C(FullDerivative k, (Fin k → Fin 2) → ℂ) :=
    ⟨wordValues k, (wordValues k).continuous_of_finiteDimensional⟩
  have he : Topology.IsEmbedding e :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
      (wordValues_injective k))).isEmbedding
  apply (ContinuousMap.isEmbedding_postcomp e he).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun α => continuous_mixedPartial_apply ⟨k, α⟩

theorem isEmbedding_fullJet :
    Topology.IsEmbedding (fun u : SmoothNlsPath => fun k => fullJet k u) := by
  let g : (∀ k, C(ℝ × ℝ, FullDerivative k)) → (JetIndex → C(ℝ × ℝ, ℂ)) :=
    fun j α => ⟨fun z => j α.1 z (fun i => coordinateDirection (α.2 i)),
      (continuous_eval_const _).comp (j α.1).continuous⟩
  have hg : Continuous g := by
    apply continuous_pi
    intro α
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun z : (∀ k, C(ℝ × ℝ, FullDerivative k)) × (ℝ × ℝ) =>
        z.1 α.1 z.2) :=
      (show Continuous (fun j : ∀ k, C(ℝ × ℝ, FullDerivative k) => j α.1) from
        continuous_apply α.1).fst'.eval continuous_snd
    exact (continuous_eval_const _).comp h
  exact isEmbedding_jet.of_comp (continuous_pi continuous_fullJet) hg

/-- The Fréchet derivative graph is closed for local uniform convergence.
The codomain may itself be a space of multilinear differentials. -/
theorem isClosed_fderivativeGraph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed {fg : C(ℝ × ℝ, F) × C(ℝ × ℝ, (ℝ × ℝ) →L[ℝ] F) |
      ∀ x, HasFDerivAt fg.1 (fg.2 x) x} := by
  apply IsSeqClosed.isClosed
  intro f g hf hfg x
  have h₀ := continuous_fst.tendsto g |>.comp hfg
  have h₁ := continuous_snd.tendsto g |>.comp hfg
  exact hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h₁).tendstoLocallyUniformlyOn
    (fun n y _ => hf n y)
    (fun y _ => (continuous_eval_const y).tendsto g.1 |>.comp h₀) (Set.mem_univ x)

/-- A compatible continuous full jet comes from a smooth path. -/
theorem exists_fullJet_of_compatible (j : ∀ k, C(ℝ × ℝ, FullDerivative k))
    (hj : ∀ k x, HasFDerivAt (j k) (j (k + 1) x).curryLeft x) :
    ∃ u : SmoothNlsPath, ∀ k, fullJet k u = j k := by
  let f : ℝ × ℝ → ℂ := fun x => (j 0 x).curry0
  have hp : HasFTaylorSeriesUpTo (∞ : ℕ∞ω) f (fun x k => j k x) :=
    ⟨fun _ => rfl, fun k _ x => hj k x, fun k _ => (j k).continuous⟩
  refine ⟨⟨f, hp.contDiff⟩, fun k => ?_⟩
  apply ContinuousMap.ext
  intro x
  have he := (hp.hasFTaylorSeriesUpToOn Set.univ).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := k) (by exact_mod_cast le_top) uniqueDiffOn_univ (Set.mem_univ x)
  change iteratedFDeriv ℝ k f x = j k x
  simpa only [iteratedFDerivWithin_univ] using he.symm

noncomputable def curryLeftMap (k : ℕ) :
    C(FullDerivative (k + 1), (ℝ × ℝ) →L[ℝ] FullDerivative k) :=
  ⟨fun D => D.curryLeft,
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => ℝ × ℝ) ℂ).continuous⟩

theorem isClosed_range_fullJet :
    IsClosed (Set.range (fun u : SmoothNlsPath => fun k => fullJet k u)) := by
  have heq : Set.range (fun u : SmoothNlsPath => fun k => fullJet k u) =
      {j : ∀ k, C(ℝ × ℝ, FullDerivative k) |
        ∀ k x, HasFDerivAt (j k) (j (k + 1) x).curryLeft x} := by
    ext j
    constructor
    · rintro ⟨u, rfl⟩ k x
      exact u.contDiff.ftaylorSeries.fderiv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) x
    · intro hj
      obtain ⟨u, hu⟩ := exists_fullJet_of_compatible j hj
      exact ⟨u, funext hu⟩
  rw [heq]
  have heq' : {j : ∀ k, C(ℝ × ℝ, FullDerivative k) |
      ∀ k x, HasFDerivAt (j k) (j (k + 1) x).curryLeft x} =
      ⋂ k : ℕ, (fun j : ∀ k, C(ℝ × ℝ, FullDerivative k) =>
        (j k, (curryLeftMap k).comp (j (k + 1)))) ⁻¹'
        {fg : C(ℝ × ℝ, FullDerivative k) × C(ℝ × ℝ, (ℝ × ℝ) →L[ℝ] FullDerivative k) |
          ∀ x, HasFDerivAt fg.1 (fg.2 x) x} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      ContinuousMap.comp_apply]
    rfl
  rw [heq']
  apply isClosed_iInter
  intro k
  apply (isClosed_fderivativeGraph (FullDerivative k)).preimage
  exact (continuous_apply k).prodMk
    ((ContinuousMap.continuous_postcomp _).comp (continuous_apply (k + 1)))

/-- The same admitted mixed-jet topology is Polish, by the closed full-jet
embedding. Coordinate values and full differentials have equivalent topologies. -/
theorem polishSpace_smoothNlsPath : PolishSpace SmoothNlsPath := by
  have hp (k : ℕ) : PolishSpace C(ℝ × ℝ, FullDerivative k) := by
    have : SecondCountableTopology (FullDerivative k) := inferInstance
    have : CompleteSpace (FullDerivative k) := inferInstance
    have : CompleteSpace C(ℝ × ℝ, FullDerivative k) := inferInstance
    have : Filter.IsCountablyGenerated (𝓤 C(ℝ × ℝ, FullDerivative k)) := inferInstance
    have : T0Space C(ℝ × ℝ, FullDerivative k) := inferInstance
    exact { toSecondCountableTopology := inferInstance
            toIsCompletelyMetrizableSpace :=
              @TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
                C(ℝ × ℝ, FullDerivative k) inferInstance inferInstance inferInstance inferInstance }
  let : ∀ k, PolishSpace C(ℝ × ℝ, FullDerivative k) := hp
  exact (show Topology.IsClosedEmbedding (fun u : SmoothNlsPath => fun k => fullJet k u) from
    ⟨isEmbedding_fullJet, isClosed_range_fullJet⟩).polishSpace

theorem iteratedDeriv_line (u : SmoothNlsPath) (k : ℕ) (z v : ℝ × ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => u.toFun (z + s • v)) t =
      iteratedFDeriv ℝ k u.toFun (z + t • v) (fun _ => v) := by
  let g : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hc : ContDiff ℝ ∞ (fun w : ℝ × ℝ => u.toFun (z + w)) :=
    u.contDiff.comp (contDiff_const.add contDiff_id)
  have he := g.iteratedFDeriv_comp_right hc t (i := k) (by exact_mod_cast le_top)
  have he' := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ =>
    D (fun _ => 1)) he
  simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def, g,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] using he'

theorem iteratedDeriv_spatial_slice (u : SmoothNlsPath) (k : ℕ) (t x : ℝ) :
    iteratedDeriv k (fun y => u.toFun (t, y)) x =
      iteratedFDeriv ℝ k u.toFun (t, x) (fun _ => (0, 1)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk,
    add_zero, zero_add] using iteratedDeriv_line u k (t, 0) (0, 1) x

theorem deriv_time_slice (u : SmoothNlsPath) (t x : ℝ) :
    deriv (fun s => u.toFun (s, x)) t =
      iteratedFDeriv ℝ 1 u.toFun (t, x) (fun _ => (1, 0)) := by
  simpa only [iteratedDeriv_one, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one,
    Prod.mk_add_mk, add_zero, zero_add] using iteratedDeriv_line u 1 (0, x) (1, 0) t

end SmoothNlsPath

namespace Nls

theorem mixedPartial_pathShift (α : SmoothNlsPath.JetIndex) (s y θ : ℝ)
    (u : SmoothNlsPath) (z : ℝ × ℝ) :
    (pathShift s y θ u).mixedPartial α z =
      Complex.exp (θ * Complex.I) * u.mixedPartial α (z + (s, y)) := by
  have hc : ContDiff ℝ α.1 (fun w : ℝ × ℝ => u.toFun (w + (s, y))) :=
    (u.contDiff.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast le_top)
  change (iteratedFDeriv ℝ α.1
    (fun w : ℝ × ℝ => Complex.exp (θ * Complex.I) • u.toFun (w + (s, y))) z)
      (fun i => SmoothNlsPath.coordinateDirection (α.2 i)) = _
  rw [iteratedFDeriv_const_smul_apply' hc.contDiffAt]
  simp only [smul_apply, iteratedFDeriv_comp_add_right,
    smul_eq_mul, SmoothNlsPath.mixedPartial]

theorem continuous_pathShift :
    Continuous (fun z : (ℝ × ℝ × ℝ) × SmoothNlsPath =>
      pathShift z.1.1 z.1.2.1 z.1.2.2 z.2) := by
  apply SmoothNlsPath.isEmbedding_jet.continuous_iff.mpr
  apply continuous_pi
  intro α
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : ((ℝ × ℝ × ℝ) × SmoothNlsPath) × (ℝ × ℝ) =>
    (pathShift z.1.1.1 z.1.1.2.1 z.1.1.2.2 z.1.2).mixedPartial α z.2)
  simp_rw [mixedPartial_pathShift]
  have hp : Continuous (fun z : ((ℝ × ℝ × ℝ) × SmoothNlsPath) × (ℝ × ℝ) =>
      z.2 + (z.1.1.1, z.1.1.2.1)) := by fun_prop
  have hu := (SmoothNlsPath.continuous_mixedPartial_apply α).comp
    (continuous_fst.snd.prodMk hp)
  exact (by fun_prop : Continuous (fun z : ((ℝ × ℝ × ℝ) × SmoothNlsPath) × (ℝ × ℝ) =>
    Complex.exp (z.1.1.2.2 * Complex.I))).mul hu

theorem pathShift_zero (u : SmoothNlsPath) : pathShift 0 0 0 u = u := by
  apply SmoothNlsPath.ext
  funext z
  simp [pathShift]

theorem pathShift_comp (s y θ s' y' θ' : ℝ) (u : SmoothNlsPath) :
    pathShift s y θ (pathShift s' y' θ' u) = pathShift (s + s') (y + y') (θ + θ') u := by
  apply SmoothNlsPath.ext
  funext z
  simp only [pathShift, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc, add_assoc]

/-- Every fixed shift has the exact inverse prescribed in the source. -/
noncomputable def pathShiftHomeomorph (s y θ : ℝ) : SmoothNlsPath ≃ₜ SmoothNlsPath where
  toFun := pathShift s y θ
  invFun := pathShift (-s) (-y) (-θ)
  left_inv u := by rw [pathShift_comp]; simpa only [neg_add_cancel] using pathShift_zero u
  right_inv u := by rw [pathShift_comp]; simpa only [add_neg_cancel] using pathShift_zero u
  continuous_toFun := continuous_pathShift.comp
    (show Continuous (fun u : SmoothNlsPath => ((s, y, θ), u)) from
      continuous_const.prodMk continuous_id)
  continuous_invFun := continuous_pathShift.comp
    (show Continuous (fun u : SmoothNlsPath => ((-s, -y, -θ), u)) from
      continuous_const.prodMk continuous_id)

/-- Time evaluation is continuous into the actual admitted smooth-field topology. -/
theorem continuous_evaluate : Continuous (fun z : ℝ × SmoothNlsPath => evaluate z.1 z.2) := by
  apply SmoothField.isEmbedding_jet.continuous_iff.mpr
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (ℝ × SmoothNlsPath) × (Set.univ : Set ℝ) =>
    iteratedDeriv k (fun x => z.1.2.toFun (z.1.1, x)) z.2.val)
  simp_rw [SmoothNlsPath.iteratedDeriv_spatial_slice]
  have hc : Continuous (fun z : (ℝ × SmoothNlsPath) × (Set.univ : Set ℝ) =>
      SmoothNlsPath.fullJet k z.1.2 (z.1.1, z.2.val)) :=
    ((SmoothNlsPath.continuous_fullJet k).comp continuous_fst.snd).eval
      (continuous_fst.fst.prodMk (continuous_subtype_val.comp continuous_snd))
  exact (continuous_eval_const (fun _ : Fin k => (0, 1))).comp hc

/-- Closedness uses actual spatial and time derivatives of the path. -/
theorem isClosed_isSolution : IsClosed {u : SmoothNlsPath | IsSolution u} := by
  have heq : {u : SmoothNlsPath | IsSolution u} =
      ⋂ t : ℝ, ⋂ x : ℝ, {u : SmoothNlsPath |
        Complex.I * deriv (fun s => u.toFun (s, x)) t +
          iteratedDeriv 2 (fun y => u.toFun (t, y)) x -
            2 * u.toFun (t, x) ^ 2 * star (u.toFun (t, x)) = 0} := by
    ext u
    simp only [IsSolution, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [heq]
  apply isClosed_iInter
  intro t
  apply isClosed_iInter
  intro x
  apply isClosed_eq _ continuous_const
  simp_rw [SmoothNlsPath.deriv_time_slice, SmoothNlsPath.iteratedDeriv_spatial_slice]
  have h (k : ℕ) (v : Fin k → ℝ × ℝ) :
      Continuous (fun u : SmoothNlsPath => iteratedFDeriv ℝ k u.toFun (t, x) v) :=
    (continuous_eval_const v).comp
      ((continuous_eval_const (t, x)).comp (SmoothNlsPath.continuous_fullJet k))
  have hval : Continuous (fun u : SmoothNlsPath => u.toFun (t, x)) :=
    SmoothNlsPath.continuous_toFun_apply.comp (continuous_id.prodMk continuous_const)
  exact ((continuous_const.mul (h 1 (fun _ => (1, 0)))).add
    (h 2 (fun _ => (0, 1)))).sub ((continuous_const.mul (hval.pow 2)).mul hval.star)

/-- NS-06, at the independently approved exact type. -/
theorem polish_pathSpace_and_continuous_evaluation :
    PolishSpace SmoothLocal ∧ PolishSpace SmoothNlsPath ∧
    Continuous (fun z : ℝ × SmoothNlsPath => evaluate z.1 z.2) ∧
    (∀ s y θ : ℝ, ∃ h : SmoothNlsPath ≃ₜ SmoothNlsPath,
      ∀ u : SmoothNlsPath, h u = pathShift s y θ u) ∧
    Continuous (fun z : (ℝ × ℝ × ℝ) × SmoothNlsPath =>
      pathShift z.1.1 z.1.2.1 z.1.2.2 z.2) ∧
    IsClosed {u : SmoothNlsPath | IsSolution u} :=
  ⟨SmoothField.polishSpace_smoothLocal, SmoothNlsPath.polishSpace_smoothNlsPath,
    continuous_evaluate, fun s y θ => ⟨pathShiftHomeomorph s y θ, fun _ => rfl⟩,
    continuous_pathShift, isClosed_isSolution⟩

end Nls
end NlsGge.InfiniteVolume
