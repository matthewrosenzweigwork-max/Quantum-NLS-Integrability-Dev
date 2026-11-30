import NlsGge.InfiniteVolume.Nls.PathSpacesTopology

/-!
# CP7 HI-11: compatible smooth hierarchy paths and exact finite-support shifts


The LevelPath, IsCompatible, FiniteTimes and rawShift definitions are the literal
independently approved HI-11 packet. Finite-dimensional smooth Polishness uses
the closed full-jet construction of certified NS-06. Every shifted component may
be evaluated at any sufficiently large input level; the construction therefore
retains all higher nonzero finite-support time coordinates. Full joint Borel
measurability follows from the countable closed support pieces.
-/

noncomputable section
open scoped ContDiff Topology Uniformity
open NlsGge.InfiniteVolume

namespace NlsGge.InfiniteVolume.Hierarchy

/-- The first n+1 variables are times; the last variable is space. -/
structure LevelPath (n : ℕ) where
  toFun : (Fin (n + 1) → ℝ) × ℝ → ℂ
  contDiff : ContDiff ℝ ∞ toFun

namespace LevelPath
abbrev JetIndex (n : ℕ) := Σ k : ℕ, Fin k → Fin (n + 2)

def coordinateDirection {n : ℕ} (i : Fin (n + 2)) : (Fin (n + 1) → ℝ) × ℝ :=
  (fun j => if i.val = j.val then 1 else 0, if i.val = n + 1 then 1 else 0)

def jet {n : ℕ} (α : JetIndex n) (u : LevelPath n) :
    C((Fin (n + 1) → ℝ) × ℝ, ℂ) :=
  ⟨fun z => iteratedFDeriv ℝ α.1 u.toFun z (fun i => coordinateDirection (α.2 i)),
    (continuous_eval_const _).comp
      (u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top))⟩

instance {n : ℕ} : TopologicalSpace (LevelPath n) :=
  TopologicalSpace.induced (fun u α => u.jet α) inferInstance

instance {n : ℕ} : MeasurableSpace (LevelPath n) := borel _
instance {n : ℕ} : BorelSpace (LevelPath n) := ⟨rfl⟩
end LevelPath

/-- Adjacent compatibility sets the newly added last time to zero. -/
def IsCompatible (f : ∀ n, LevelPath n) : Prop :=
  ∀ n (t : Fin (n + 1) → ℝ) (x : ℝ),
    (f (n + 1)).toFun (Fin.lastCases 0 t, x) = (f n).toFun (t, x)

abbrev CompatiblePath := {f : ∀ n, LevelPath n // IsCompatible f}

def evaluateZero (f : CompatiblePath) : SmoothLocal :=
  SmoothField.ofContDiff (fun x => (f.val 0).toFun ((fun _ => 0), x))
    ((f.val 0).contDiff.comp (contDiff_const.prodMk contDiff_id))

/-- Actual finite-support sequences, as an additive subgroup of the product. -/
def finiteTimesSubgroup : AddSubgroup (ℕ → ℝ) where
  carrier := {h | ∃ d : ℕ, ∀ j, d < j → h j = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro h k ⟨d, hd⟩ ⟨e, he⟩
    refine ⟨max d e, fun j hj => ?_⟩
    change h j + k j = 0
    rw [hd j (lt_of_le_of_lt (le_max_left _ _) hj),
      he j (lt_of_le_of_lt (le_max_right _ _) hj), add_zero]
  neg_mem' := by
    rintro h ⟨d, hd⟩
    refine ⟨d, fun j hj => ?_⟩
    change -h j = 0
    rw [hd j hj, neg_zero]

abbrev FiniteTimes := finiteTimesSubgroup

-- The measurable structure is explicitly the trace of the product Borel structure.
instance : MeasurableSpace FiniteTimes :=
  MeasurableSpace.comap (fun h : FiniteTimes => h.val) inferInstance

def FiniteTimes.supportBound (h : FiniteTimes) : ℕ := by
  classical
  exact Nat.find h.property

def FiniteTimes.piece (d : ℕ) : Set FiniteTimes := {h | ∀ j, d < j → h.val j = 0}

/-- Exact raw component formula, retaining every higher nonzero time shift.
Its compatible smooth realization is a conclusion of the theorem below. -/
def rawShift (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) (n : ℕ)
    (t : Fin (n + 1) → ℝ) (x : ℝ) : ℂ :=
  let m := max n (FiniteTimes.supportBound h)
  (f.val m).toFun
    ((fun i : Fin (m + 1) =>
      (if hi : i.val < n + 1 then t ⟨i.val, hi⟩ else 0) + h.val i.val), x + y)

namespace LevelPath

variable {n : ℕ}

@[ext] theorem ext {u v : LevelPath n} (h : u.toFun = v.toFun) : u = v := by
  cases u
  cases v
  cases h
  rfl

def zeroJetIndex (n : ℕ) : JetIndex n := ⟨0, Fin.elim0⟩

@[simp] theorem jet_zero_apply (u : LevelPath n) (z : (Fin (n + 1) → ℝ) × ℝ) :
    u.jet (zeroJetIndex n) z = u.toFun z := rfl

theorem jet_injective : Function.Injective (fun u : LevelPath n => fun α => u.jet α) := by
  intro u v huv
  apply ext
  funext z
  exact congrArg (fun j : JetIndex n → C((Fin (n + 1) → ℝ) × ℝ, ℂ) =>
    j (zeroJetIndex n) z) huv

theorem isEmbedding_jet : Topology.IsEmbedding (fun u : LevelPath n => fun α => u.jet α) :=
  jet_injective.isEmbedding_induced

instance : SecondCountableTopology (LevelPath n) :=
  TopologicalSpace.secondCountableTopology_induced _ _
    (fun u : LevelPath n => fun α => u.jet α)

instance : T2Space (LevelPath n) := isEmbedding_jet.t2Space

theorem continuous_jet (α : JetIndex n) : Continuous (fun u : LevelPath n => u.jet α) :=
  (continuous_apply α).comp isEmbedding_jet.continuous

theorem continuous_jet_apply (α : JetIndex n) :
    Continuous (fun z : LevelPath n × ((Fin (n + 1) → ℝ) × ℝ) => z.1.jet α z.2) :=
  (continuous_jet α).fst'.eval continuous_snd

theorem continuous_toFun_apply :
    Continuous (fun z : LevelPath n × ((Fin (n + 1) → ℝ) × ℝ) => z.1.toFun z.2) :=
  continuous_jet_apply (zeroJetIndex n)

abbrev FullDerivative (n k : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin k => (Fin (n + 1) → ℝ) × ℝ) ℂ

def wordValues (n k : ℕ) : FullDerivative n k →ₗ[ℝ] ((Fin k → Fin (n + 2)) → ℂ) where
  toFun D α := D (fun i => coordinateDirection (α i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def coordinateBasis (n : ℕ) :
    Module.Basis (Fin (n + 1) ⊕ Unit) ℝ ((Fin (n + 1) → ℝ) × ℝ) :=
  (Pi.basisFun ℝ (Fin (n + 1))).prod (Module.Basis.singleton Unit ℝ)

def directionIndex (n : ℕ) : Fin (n + 1) ⊕ Unit → Fin (n + 2) :=
  Sum.elim Fin.castSucc (fun _ => Fin.last (n + 1))

theorem coordinateBasis_eq_direction (i : Fin (n + 1) ⊕ Unit) :
    coordinateBasis n i = coordinateDirection (directionIndex n i) := by
  cases i with
  | inl i =>
    ext j
    · simp [coordinateBasis, Module.Basis.prod_apply, Pi.single_apply,
        coordinateDirection, directionIndex, Fin.ext_iff, eq_comm]
      rfl
    · simp [coordinateBasis, Module.Basis.prod_apply, coordinateDirection, directionIndex,
        Nat.ne_of_lt i.isLt]
  | inr i =>
    ext j
    · simp [coordinateBasis, Module.Basis.prod_apply, coordinateDirection, directionIndex,
        Nat.ne_of_gt j.isLt]
    · simp [coordinateBasis, Module.Basis.prod_apply, coordinateDirection, directionIndex]

theorem wordValues_injective (n k : ℕ) : Function.Injective (wordValues n k) := by
  intro D E h
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => coordinateBasis n)
  intro α
  change D (fun i => coordinateBasis n (α i)) = E (fun i => coordinateBasis n (α i))
  simpa only [coordinateBasis_eq_direction] using
    (show D (fun i => coordinateDirection (directionIndex n (α i))) =
      E (fun i => coordinateDirection (directionIndex n (α i))) from
      congrFun h (fun i => directionIndex n (α i)))

instance instFiniteDimensionalFullDerivative (n k : ℕ) :
    FiniteDimensional ℝ (FullDerivative n k) :=
  FiniteDimensional.of_injective (wordValues n k) (wordValues_injective n k)

noncomputable def fullJet (k : ℕ) (u : (LevelPath n)) : C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) :=
  ⟨iteratedFDeriv ℝ k u.toFun,
    u.contDiff.continuous_iteratedFDeriv (by exact_mod_cast le_top)⟩

/-- Coordinate-word convergence controls the entire differential: the
finite-dimensional coordinate-value map is an embedding. -/
theorem continuous_fullJet (k : ℕ) : Continuous (fullJet (n := n) k) := by
  let e : C(FullDerivative n k, (Fin k → Fin (n + 2)) → ℂ) :=
    ⟨wordValues n k, (wordValues n k).continuous_of_finiteDimensional⟩
  have he : Topology.IsEmbedding e :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.mpr
      (wordValues_injective n k))).isEmbedding
  apply (ContinuousMap.isEmbedding_postcomp e he).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun α => continuous_jet_apply ⟨k, α⟩

theorem isEmbedding_fullJet :
    Topology.IsEmbedding (fun u : (LevelPath n) => fun k => fullJet k u) := by
  let g : (∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k)) → (JetIndex n → C(((Fin (n + 1) → ℝ) × ℝ), ℂ)) :=
    fun j α => ⟨fun z => j α.1 z (fun i => coordinateDirection (α.2 i)),
      (continuous_eval_const _).comp (j α.1).continuous⟩
  have hg : Continuous g := by
    apply continuous_pi
    intro α
    apply ContinuousMap.continuous_of_continuous_uncurry
    have h : Continuous (fun z : (∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k)) × (((Fin (n + 1) → ℝ) × ℝ)) =>
        z.1 α.1 z.2) :=
      (show Continuous (fun j : ∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) => j α.1) from
        continuous_apply α.1).fst'.eval continuous_snd
    exact (continuous_eval_const _).comp h
  exact isEmbedding_jet.of_comp (continuous_pi continuous_fullJet) hg

/-- The Fréchet derivative graph is closed for local uniform convergence.
The codomain may itself be a space of multilinear differentials. -/
theorem isClosed_fderivativeGraph (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    IsClosed {fg : C(((Fin (n + 1) → ℝ) × ℝ), F) × C(((Fin (n + 1) → ℝ) × ℝ), (((Fin (n + 1) → ℝ) × ℝ)) →L[ℝ] F) |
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
theorem exists_fullJet_of_compatible (j : ∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k))
    (hj : ∀ k x, HasFDerivAt (j k) (j (k + 1) x).curryLeft x) :
    ∃ u : (LevelPath n), ∀ k, fullJet k u = j k := by
  let f : ((Fin (n + 1) → ℝ) × ℝ) → ℂ := fun x => (j 0 x).curry0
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
    C(FullDerivative n (k + 1), (((Fin (n + 1) → ℝ) × ℝ)) →L[ℝ] FullDerivative n k) :=
  ⟨fun D => D.curryLeft,
    (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (k + 1) => ((Fin (n + 1) → ℝ) × ℝ)) ℂ).continuous⟩

theorem isClosed_range_fullJet :
    IsClosed (Set.range (fun u : (LevelPath n) => fun k => fullJet k u)) := by
  have heq : Set.range (fun u : (LevelPath n) => fun k => fullJet k u) =
      {j : ∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) |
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
  have heq' : {j : ∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) |
      ∀ k x, HasFDerivAt (j k) (j (k + 1) x).curryLeft x} =
      ⋂ k : ℕ, (fun j : ∀ k, C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) =>
        (j k, (curryLeftMap k).comp (j (k + 1)))) ⁻¹'
        {fg : C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) × C(((Fin (n + 1) → ℝ) × ℝ), (((Fin (n + 1) → ℝ) × ℝ)) →L[ℝ] FullDerivative n k) |
          ∀ x, HasFDerivAt fg.1 (fg.2 x) x} := by
    ext j
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      ContinuousMap.comp_apply]
    rfl
  rw [heq']
  apply isClosed_iInter
  intro k
  apply (isClosed_fderivativeGraph (FullDerivative n k)).preimage
  exact (continuous_apply k).prodMk
    ((ContinuousMap.continuous_postcomp _).comp (continuous_apply (k + 1)))

/-- The same admitted mixed-jet topology is Polish, by the closed full-jet
embedding. Coordinate values and full differentials have equivalent topologies. -/
theorem polishSpace_levelPath : PolishSpace (LevelPath n) := by
  have hp (k : ℕ) : PolishSpace C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) := by
    have : SecondCountableTopology (FullDerivative n k) := inferInstance
    have : CompleteSpace (FullDerivative n k) := inferInstance
    have : CompleteSpace C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) := inferInstance
    have : Filter.IsCountablyGenerated (𝓤 C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k)) := inferInstance
    have : T0Space C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) := inferInstance
    exact { toSecondCountableTopology := inferInstance
            toIsCompletelyMetrizableSpace :=
              @TopologicalSpace.IsCompletelyMetrizableSpace.of_completeSpace_metrizable
                C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) inferInstance inferInstance inferInstance inferInstance }
  let : ∀ k, PolishSpace C(((Fin (n + 1) → ℝ) × ℝ), FullDerivative n k) := hp
  exact (show Topology.IsClosedEmbedding (fun u : (LevelPath n) => fun k => fullJet k u) from
    ⟨isEmbedding_fullJet, isClosed_range_fullJet⟩).polishSpace


instance : PolishSpace (LevelPath n) := polishSpace_levelPath

theorem iteratedDeriv_line (u : LevelPath n) (k : ℕ)
    (z v : (Fin (n + 1) → ℝ) × ℝ) (t : ℝ) :
    iteratedDeriv k (fun s : ℝ => u.toFun (z + s • v)) t =
      iteratedFDeriv ℝ k u.toFun (z + t • v) (fun _ => v) := by
  let g : ℝ →L[ℝ] (Fin (n + 1) → ℝ) × ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hc : ContDiff ℝ ∞ (fun w : (Fin (n + 1) → ℝ) × ℝ => u.toFun (z + w)) :=
    u.contDiff.comp (contDiff_const.add contDiff_id)
  have he := g.iteratedFDeriv_comp_right hc t (i := k) (by exact_mod_cast le_top)
  have he' := congrArg (fun D : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) ℂ =>
    D (fun _ => 1)) he
  simpa only [iteratedDeriv_eq_iteratedFDeriv, Function.comp_def, g,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] using he'

theorem iteratedDeriv_spatial_slice (u : LevelPath n) (k : ℕ)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    iteratedDeriv k (fun y => u.toFun (t, y)) x =
      iteratedFDeriv ℝ k u.toFun (t, x) (fun _ => (0, 1)) := by
  simpa only [Prod.smul_mk, smul_eq_mul, smul_zero, mul_one, Prod.mk_add_mk,
    add_zero, zero_add] using iteratedDeriv_line u k (t, 0) (0, 1) x

theorem coordinateDirection_last :
    coordinateDirection (Fin.last (n + 1)) = ((0 : Fin (n + 1) → ℝ), (1 : ℝ)) := by
  ext j
  · simp [coordinateDirection, Nat.ne_of_gt j.isLt]
  · simp [coordinateDirection]

/-- Smooth pullback along a fixed linear slice, with a variable translation. -/
def pullback {m : ℕ} (L : ((Fin (n + 1) → ℝ) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ))
    (b : (Fin (m + 1) → ℝ) × ℝ) (u : LevelPath m) : LevelPath n where
  toFun z := u.toFun (L z + b)
  contDiff := u.contDiff.comp (L.contDiff.add contDiff_const)

theorem fullJet_pullback {m : ℕ}
    (L : ((Fin (n + 1) → ℝ) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ))
    (b : (Fin (m + 1) → ℝ) × ℝ) (u : LevelPath m) (k : ℕ)
    (z : (Fin (n + 1) → ℝ) × ℝ) :
    fullJet k (pullback L b u) z =
      (fullJet k u (L z + b)).compContinuousLinearMap (fun _ => L) := by
  change iteratedFDeriv ℝ k ((fun w => u.toFun (w + b)) ∘ L) z = _
  have hc : ContDiff ℝ ∞ (fun w => u.toFun (w + b)) :=
    u.contDiff.comp (contDiff_id.add contDiff_const)
  rw [L.iteratedFDeriv_comp_right (f := fun w => u.toFun (w + b))
    hc z (i := k) (by exact_mod_cast le_top)]
  simp only [iteratedFDeriv_comp_add_right, fullJet, ContinuousMap.coe_mk]

theorem continuous_pullback {m : ℕ}
    (L : ((Fin (n + 1) → ℝ) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ)) :
    Continuous (fun z : ((Fin (m + 1) → ℝ) × ℝ) × LevelPath m => pullback L z.1 z.2) := by
  apply isEmbedding_fullJet.continuous_iff.mpr
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : (((Fin (m + 1) → ℝ) × ℝ) × LevelPath m) ×
    ((Fin (n + 1) → ℝ) × ℝ) => fullJet k (pullback L z.1.1 z.1.2) z.2)
  simp_rw [fullJet_pullback]
  have hu : Continuous (fun z : (((Fin (m + 1) → ℝ) × ℝ) × LevelPath m) ×
      ((Fin (n + 1) → ℝ) × ℝ) => fullJet k z.1.2 (L z.2 + z.1.1)) :=
    ((continuous_fullJet k).comp continuous_fst.snd).eval
      ((L.continuous.comp continuous_snd).add continuous_fst.fst)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin k => L)).continuous.comp hu

end LevelPath

theorem isClosed_isCompatible : IsClosed {f : ∀ n, LevelPath n | IsCompatible f} := by
  change IsClosed {f : ∀ n, LevelPath n | ∀ n t x,
    (f (n + 1)).toFun (Fin.lastCases 0 t, x) = (f n).toFun (t, x)}
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun n => isClosed_iInter fun t => isClosed_iInter fun x => ?_
  exact isClosed_eq
    ((LevelPath.continuous_toFun_apply).comp ((continuous_apply (n + 1)).prodMk continuous_const))
    ((LevelPath.continuous_toFun_apply).comp ((continuous_apply n).prodMk continuous_const))

instance : PolishSpace CompatiblePath := isClosed_isCompatible.polishSpace

theorem continuous_evaluateZero : Continuous evaluateZero := by
  apply SmoothField.isEmbedding_wholeJet.continuous_iff.mpr
  apply continuous_pi
  intro k
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun z : CompatiblePath × ℝ =>
    iteratedDeriv k (fun x => (z.1.val 0).toFun ((fun _ => 0), x)) z.2)
  simp_rw [LevelPath.iteratedDeriv_spatial_slice]
  have hc : Continuous (fun z : CompatiblePath × ℝ =>
      (z.1.val 0, ((fun _ : Fin 1 => (0 : ℝ)), z.2))) :=
    (((continuous_apply 0).comp (continuous_subtype_val :
      Continuous (fun f : CompatiblePath => f.val))).comp continuous_fst).prodMk
      (continuous_const.prodMk continuous_snd)
  have h := (LevelPath.continuous_jet_apply (n := 0) ⟨k, fun _ => Fin.last 1⟩).comp hc
  simpa only [LevelPath.jet, ContinuousMap.coe_mk, LevelPath.coordinateDirection_last, Function.comp_def] using h


/-- Zero padding the low time vector into an arbitrary finite level. -/
def timeLift (n m : ℕ) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) where
  toFun t i := if hi : i.val < n + 1 then t ⟨i.val, hi⟩ else 0
  map_add' t s := by
    ext i
    change (if hi : i.val < n + 1 then t ⟨i.val, hi⟩ + s ⟨i.val, hi⟩ else 0) =
      (if hi : i.val < n + 1 then t ⟨i.val, hi⟩ else 0) +
      (if hi : i.val < n + 1 then s ⟨i.val, hi⟩ else 0)
    split_ifs <;> simp_all
  map_smul' c t := by
    ext i
    change (if hi : i.val < n + 1 then c * t ⟨i.val, hi⟩ else 0) =
      c * (if hi : i.val < n + 1 then t ⟨i.val, hi⟩ else 0)
    split_ifs <;> simp_all
  cont := by
    apply continuous_pi
    intro i
    split_ifs
    · exact continuous_apply _
    · exact continuous_const

@[simp] theorem timeLift_apply (n m : ℕ) (t : Fin (n + 1) → ℝ) (i : Fin (m + 1)) :
    timeLift n m t i = if hi : i.val < n + 1 then t ⟨i.val, hi⟩ else 0 := rfl

@[simp] theorem timeLift_self (n : ℕ) (t : Fin (n + 1) → ℝ) : timeLift n n t = t := by
  ext i
  simp only [timeLift_apply, dite_eq_left i.isLt]

 theorem timeLift_comp {n l : ℕ} (hnl : n ≤ l) (m : ℕ) (t : Fin (n + 1) → ℝ) :
    timeLift l m (timeLift n l t) = timeLift n m t := by
  ext i
  by_cases hil : i.val < l + 1
  · simp only [timeLift_apply, dite_eq_left hil]
  · have hin : ¬ i.val < n + 1 := by omega
    simp only [timeLift_apply, dite_eq_right hil, dite_eq_right hin]

 theorem timeLift_succ {n m : ℕ} (hnm : n ≤ m) (t : Fin (n + 1) → ℝ) :
    timeLift n (m + 1) t = Fin.lastCases 0 (timeLift n m t) := by
  ext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp only [timeLift_apply, Fin.val_last, Fin.lastCases_last]
    exact dite_eq_right (by omega)
  · simp only [timeLift_apply, Fin.val_castSucc, Fin.lastCases_castSucc]

 theorem timeLift_lastCases (n m : ℕ) (t : Fin (n + 1) → ℝ) :
    timeLift (n + 1) m (Fin.lastCases 0 t) = timeLift n m t := by
  ext i
  by_cases hi : i.val < n + 1
  · have hi' : i.val < n + 1 + 1 := by omega
    simp only [timeLift_apply, dite_eq_left hi, dite_eq_left hi']
    have he : (⟨i.val, hi'⟩ : Fin (n + 2)) =
        (⟨i.val, hi⟩ : Fin (n + 1)).castSucc := rfl
    rw [he, Fin.lastCases_castSucc]
  · by_cases hi' : i.val < n + 1 + 1
    · have he : i.val = n + 1 := by omega
      simp only [timeLift_apply, dite_eq_left hi', dite_eq_right hi]
      have he' : (⟨i.val, hi'⟩ : Fin (n + 1 + 1)) = Fin.last (n + 1) := Fin.ext he
      rw [he', Fin.lastCases_last]
    · simp only [timeLift_apply, dite_eq_right hi', dite_eq_right hi]

 theorem compatible_eval (f : CompatiblePath) {n m : ℕ} (hnm : n ≤ m)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    (f.val m).toFun (timeLift n m t, x) = (f.val n).toFun (t, x) := by
  induction m with
  | zero =>
    have hn : n = 0 := by omega
    subst n
    rw [timeLift_self]
  | succ m ih =>
    by_cases hn : n = m + 1
    · subst n
      rw [timeLift_self]
    · have hn' : n ≤ m := by omega
      rw [timeLift_succ hn', f.property m]
      exact ih hn'

 theorem supportBound_spec (h : FiniteTimes) :
    ∀ j, FiniteTimes.supportBound h < j → h.val j = 0 := by
  classical
  exact Nat.find_spec h.property

 theorem supportBound_le {h : FiniteTimes} {d : ℕ} (hd : h ∈ FiniteTimes.piece d) :
    FiniteTimes.supportBound h ≤ d := by
  classical
  exact Nat.find_min' h.property hd

 theorem timeLift_translation (h : FiniteTimes) {l : ℕ}
    (hl : FiniteTimes.supportBound h ≤ l) (m : ℕ) :
    timeLift l m (fun i : Fin (l + 1) => h.val i.val) =
      (fun i : Fin (m + 1) => h.val i.val) := by
  ext i
  by_cases hi : i.val < l + 1
  · simp only [timeLift_apply, dite_eq_left hi]
  · simp only [timeLift_apply, dite_eq_right hi]
    exact (supportBound_spec h i.val (by omega)).symm

/-- The raw shift may be computed at any sufficiently large input level. -/
theorem rawShift_eq_at_level (h : FiniteTimes) (y : ℝ) (f : CompatiblePath)
    (n m : ℕ) (hn : n ≤ m) (hh : FiniteTimes.supportBound h ≤ m)
    (t : Fin (n + 1) → ℝ) (x : ℝ) :
    rawShift h y f n t x =
      (f.val m).toFun (timeLift n m t + (fun i => h.val i.val), x + y) := by
  let l := max n (FiniteTimes.supportBound h)
  have hnl : n ≤ l := le_max_left _ _
  have hhl : FiniteTimes.supportBound h ≤ l := le_max_right _ _
  have hlm : l ≤ m := max_le hn hh
  change (f.val l).toFun (timeLift n l t + (fun i => h.val i.val), x + y) = _
  rw [← compatible_eval f hlm (timeLift n l t + (fun i : Fin (l + 1) => h.val i.val)) (x + y)]
  rw [map_add, timeLift_comp hnl, timeLift_translation h hhl]

/-- The linear part of the source affine restriction. -/
def levelLift (n m : ℕ) : ((Fin (n + 1) → ℝ) × ℝ) →L[ℝ] ((Fin (m + 1) → ℝ) × ℝ) :=
  (timeLift n m).prodMap (ContinuousLinearMap.id ℝ ℝ)

/-- The actual smooth output component of the raw shift formula. -/
def shiftedLevel (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) (n : ℕ) : LevelPath n :=
  let m := max n (FiniteTimes.supportBound h)
  LevelPath.pullback (levelLift n m) ((fun i => h.val i.val), y) (f.val m)

@[simp] theorem shiftedLevel_apply (h : FiniteTimes) (y : ℝ) (f : CompatiblePath)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    (shiftedLevel h y f n).toFun (t, x) = rawShift h y f n t x := rfl

theorem shiftedLevel_compatible (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) :
    IsCompatible (shiftedLevel h y f) := by
  intro n t x
  simp only [shiftedLevel_apply]
  let m := max (n + 1) (FiniteTimes.supportBound h)
  have hn : n + 1 ≤ m := le_max_left _ _
  have hh : FiniteTimes.supportBound h ≤ m := le_max_right _ _
  rw [rawShift_eq_at_level h y f (n + 1) m hn hh,
    rawShift_eq_at_level h y f n m (by omega) hh, timeLift_lastCases]

/-- The one compatible shift map required by HI-11. -/
def shift (h : FiniteTimes) (y : ℝ) (f : CompatiblePath) : CompatiblePath :=
  ⟨shiftedLevel h y f, shiftedLevel_compatible h y f⟩

@[simp] theorem shift_apply (h : FiniteTimes) (y : ℝ) (f : CompatiblePath)
    (n : ℕ) (t : Fin (n + 1) → ℝ) (x : ℝ) :
    ((shift h y f).val n).toFun (t, x) = rawShift h y f n t x := rfl

theorem shift_zero (f : CompatiblePath) : shift 0 0 f = f := by
  apply Subtype.ext
  funext n
  apply LevelPath.ext
  funext ⟨t, x⟩
  change rawShift 0 0 f n t x = _
  have hzero : FiniteTimes.supportBound 0 ≤ n :=
    supportBound_le (h := 0) (d := n) (fun _ _ => rfl)
  rw [rawShift_eq_at_level 0 0 f n n le_rfl hzero, timeLift_self]
  change (f.val n).toFun (t + 0, x + 0) = _
  rw [add_zero, add_zero]

theorem shift_comp (h k : FiniteTimes) (y z : ℝ) (f : CompatiblePath) :
    shift h y (shift k z f) = shift (h + k) (y + z) f := by
  apply Subtype.ext
  funext n
  apply LevelPath.ext
  funext ⟨t, x⟩
  let m := max n (max (FiniteTimes.supportBound h) (FiniteTimes.supportBound k))
  have hn : n ≤ m := le_max_left _ _
  have hh : FiniteTimes.supportBound h ≤ m :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hk : FiniteTimes.supportBound k ≤ m :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hhk : FiniteTimes.supportBound (h + k) ≤ m := by
    apply supportBound_le
    intro j hj
    change h.val j + k.val j = 0
    rw [supportBound_spec h j (by omega), supportBound_spec k j (by omega), add_zero]
  change rawShift h y (shift k z f) n t x = rawShift (h + k) (y + z) f n t x
  rw [rawShift_eq_at_level h y (shift k z f) n m hn hh]
  change rawShift k z f m (timeLift n m t + (fun i => h.val i.val)) (x + y) = _
  rw [rawShift_eq_at_level k z f m m le_rfl hk, timeLift_self,
    rawShift_eq_at_level (h + k) (y + z) f n m hn hhk]
  congr 1
  apply Prod.ext
  · ext i
    change timeLift n m t i + h.val i.val + k.val i.val =
      timeLift n m t i + (h.val i.val + k.val i.val)
    exact add_assoc _ _ _
  · exact add_assoc _ _ _

/-- On each fixed support piece all output levels use a fixed input level. -/
theorem continuous_shift_piece (d : ℕ) :
    Continuous (fun z :
      ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath =>
        shift z.1.1.val z.1.2 z.2) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro n
  change Continuous (fun z :
    ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath =>
      (shift z.1.1.val z.1.2 z.2).val n)
  let m := max n d
  have he (z : ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath) :
      (shift z.1.1.val z.1.2 z.2).val n =
        LevelPath.pullback (levelLift n m) ((fun i => z.1.1.val.val i.val), z.1.2) (z.2.val m) := by
    apply LevelPath.ext
    funext ⟨t, x⟩
    exact rawShift_eq_at_level _ _ _ n m (le_max_left _ _)
      ((supportBound_le z.1.1.property).trans (le_max_right _ _)) t x
  simp_rw [he]
  have hc : Continuous (fun z :
      ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath =>
        (((fun i : Fin (m + 1) => z.1.1.val.val i.val), z.1.2), z.2.val m)) := by
    apply Continuous.prodMk
    · apply Continuous.prodMk
      · apply continuous_pi
        intro i
        exact (continuous_apply i.val).comp
          (((continuous_subtype_val : Continuous (fun h : FiniteTimes => h.val)).comp
            continuous_fst.fst.subtype_val))
      · exact continuous_fst.snd
    · exact (continuous_apply m).comp continuous_snd.subtype_val
  exact (LevelPath.continuous_pullback (levelLift n m)).comp hc

theorem continuous_shift (h : FiniteTimes) (y : ℝ) : Continuous (shift h y) := by
  let d := FiniteTimes.supportBound h
  have hd : h ∈ FiniteTimes.piece d := supportBound_spec h
  exact (continuous_shift_piece d).comp
    ((continuous_const : Continuous (fun _ : CompatiblePath => ((⟨h, hd⟩, y) :
      {h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ))).prodMk continuous_id)

def shiftHomeomorph (h : FiniteTimes) (y : ℝ) : CompatiblePath ≃ₜ CompatiblePath where
  toFun := shift h y
  invFun := shift (-h) (-y)
  left_inv f := by rw [shift_comp, neg_add_cancel, neg_add_cancel, shift_zero]
  right_inv f := by rw [shift_comp, add_neg_cancel, add_neg_cancel, shift_zero]
  continuous_toFun := continuous_shift h y
  continuous_invFun := continuous_shift (-h) (-y)

instance : BorelSpace FiniteTimes :=
  inferInstanceAs (BorelSpace (Subtype (fun h : ℕ → ℝ => h ∈ finiteTimesSubgroup)))

theorem isClosed_finiteTimes_piece (d : ℕ) : IsClosed (FiniteTimes.piece d) := by
  change IsClosed {h : FiniteTimes | ∀ j, d < j → h.val j = 0}
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

/-- Countably many closed support pieces give full joint Borel measurability. -/
theorem measurable_shift :
    Measurable (fun z : (FiniteTimes × ℝ) × CompatiblePath => shift z.1.1 z.1.2 z.2) := by
  let S (d : ℕ) : Set ((FiniteTimes × ℝ) × CompatiblePath) :=
    {z | z.1.1 ∈ FiniteTimes.piece d}
  have hs (d : ℕ) : MeasurableSet (S d) :=
    ((isClosed_finiteTimes_piece d).preimage continuous_fst.fst).measurableSet
  have hc (d : ℕ) : Continuous (fun z : S d => shift z.val.1.1 z.val.1.2 z.val.2) := by
    have hl : Continuous (fun z : S d =>
        (((⟨z.val.1.1, z.property⟩ : {h : FiniteTimes // h ∈ FiniteTimes.piece d}),
          z.val.1.2), z.val.2)) := by
      exact ((continuous_subtype_val.fst.fst.subtype_mk (fun z => z.property)).prodMk
        continuous_subtype_val.fst.snd).prodMk continuous_subtype_val.snd
    exact (continuous_shift_piece d).comp hl
  intro U hU
  have he : (fun z : (FiniteTimes × ℝ) × CompatiblePath => shift z.1.1 z.1.2 z.2) ⁻¹' U =
      ⋃ d : ℕ, (Subtype.val : S d → (FiniteTimes × ℝ) × CompatiblePath) ''
        ((fun z : S d => shift z.val.1.1 z.val.1.2 z.val.2) ⁻¹' U) := by
    ext z
    constructor
    · intro hz
      apply Set.mem_iUnion.mpr
      refine ⟨FiniteTimes.supportBound z.1.1, ?_⟩
      exact ⟨⟨z, supportBound_spec z.1.1⟩, hz, rfl⟩
    · intro hz
      obtain ⟨d, w, hw, rfl⟩ := Set.mem_iUnion.mp hz
      exact hw
  rw [he]
  exact MeasurableSet.iUnion fun d => (hs d).subtype_image ((hc d).measurable hU)

theorem polish_compatiblePath_and_finite_shifts :
    (∀ n : ℕ, PolishSpace (LevelPath n)) ∧
    IsClosed {f : ∀ n, LevelPath n | IsCompatible f} ∧
    PolishSpace CompatiblePath ∧
    Continuous evaluateZero ∧
    ∃ shift : FiniteTimes → ℝ → CompatiblePath → CompatiblePath,
      (∀ h y f n t x, ((shift h y f).val n).toFun (t, x) = rawShift h y f n t x) ∧
      (∀ h y, ∃ H : CompatiblePath ≃ₜ CompatiblePath, ∀ f, H f = shift h y f) ∧
      (∀ h k y z f, shift h y (shift k z f) = shift (h + k) (y + z) f) ∧
      (∀ f, shift 0 0 f = f) ∧
      (∀ d : ℕ, Continuous (fun z :
        ({h : FiniteTimes // h ∈ FiniteTimes.piece d} × ℝ) × CompatiblePath =>
          shift z.1.1.val z.1.2 z.2)) ∧
      Measurable (fun z : (FiniteTimes × ℝ) × CompatiblePath => shift z.1.1 z.1.2 z.2) := by
  refine ⟨fun _ => inferInstance, isClosed_isCompatible, inferInstance, continuous_evaluateZero,
    shift, shift_apply, ?_, shift_comp, shift_zero, continuous_shift_piece, measurable_shift⟩
  intro h y
  exact ⟨shiftHomeomorph h y, fun _ => rfl⟩

end NlsGge.InfiniteVolume.Hierarchy
