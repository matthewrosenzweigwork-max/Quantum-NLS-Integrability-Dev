import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNBridgeCarrier

/-! LLFP-EXT-BETHE (support F1), bridge layer 2: for `N = 2` the form `formQN`, its form domain `H¹`
and the symmetric sector correspond, through the carrier bijection `finToTwo`, exactly to the accepted
A-002 objects `A002.formQ`, `A002.IsH1`, `A002.IsSymmetric`; hence `hamOpN L 2 ε` and the accepted
`A002.hamOp L ε` have corresponding domains and actions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.A009 LLFP.A009Reuse

variable (L : ℝ) [Fact (0 < L)]

/-- Reindexing of the `Fin 2` mode lattice by the pair of integer modes. -/
def idx2 : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun m := (m 0, m 1)
  invFun p := ![p.1, p.2]
  left_inv m := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

/-- The A-002 Fourier coefficient is the carrier Fourier coefficient. -/
theorem coef_finToTwo (g : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) (p : ℤ × ℤ) :
    A002.coef L (finToTwo L g) p = (fourierBasisN L 2).repr g ![p.1, p.2] := by
  unfold A002.coef
  rw [coefN_eq, ← twoToFin_mode, ← (twoToFin L).inner_map_map, twoToFin_finToTwo]

theorem finTwo_perm_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  decide +revert

theorem sym_iff_two (c : (Fin 2 → ℤ) → ℂ) :
    (∀ (σ : Equiv.Perm (Fin 2)) (m : Fin 2 → ℤ), c (fun i => m (σ i)) = c m) ↔
      ∀ p : ℤ × ℤ, c ![p.2, p.1] = c ![p.1, p.2] := by
  constructor
  · intro h p
    have := h (Equiv.swap 0 1) ![p.1, p.2]
    convert this using 2
    funext i; fin_cases i <;> simp
  · intro h σ m
    rcases finTwo_perm_cases σ with rfl | rfl
    · rfl
    · have := h (m 0, m 1)
      convert this using 2
      · funext i; fin_cases i <;> simp
      · funext i; fin_cases i <;> rfl

/-- Symmetry of the A-002 vector is membership of the carrier vector in the symmetric sector. -/
theorem isSymmetric_finToTwo_iff (g : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) :
    A002.IsSymmetric L (finToTwo L g) ↔
      g ∈ SymmetricSectorSpace (volume : Measure (AddCircle L)) 2 := by
  rw [A002.isSymmetric_iff, mem_symmetricSectorSpace_iff_coefN, sym_iff_two]
  simp only [coef_finToTwo]
  rfl

theorem wtN_two (m : Fin 2 → ℤ) : wtN L 2 m = A002.w2 L (m 0, m 1) := by
  unfold wtN A002.w2
  rw [Fin.sum_univ_two]
  rfl

theorem isH1_finToTwo_iff (g : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) :
    A002.IsH1 L (finToTwo L g) ↔
      Summable fun m : Fin 2 → ℤ => wtN L 2 m * ‖(fourierBasisN L 2).repr g m‖ ^ 2 := by
  unfold A002.IsH1
  rw [← (idx2.symm.summable_iff (f := fun m : Fin 2 → ℤ =>
    wtN L 2 m * ‖(fourierBasisN L 2).repr g m‖ ^ 2))]
  refine summable_congr fun p => ?_
  simp only [Function.comp, coef_finToTwo, idx2, Equiv.coe_fn_symm_mk, wtN_two]
  rfl

/-! ### The pair channel of `N = 2` -/

/-- The unique pair channel `(0,1)` of `N = 2`. -/
def p0 : PairIdx 2 := ⟨(0, 1), by decide⟩

theorem pairIdx_two_unique (p : PairIdx 2) : p = p0 := by
  obtain ⟨⟨a, b⟩, h⟩ := p
  have : a = 0 ∧ b = 1 := by
    revert a b; decide
  obtain ⟨rfl, rfl⟩ := this
  rfl

theorem sum_pairIdx_two {M : Type*} [AddCommMonoid M] (F : PairIdx 2 → M) : ∑ p, F p = F p0 :=
  Fintype.sum_eq_single p0 fun p hp => absurd (pairIdx_two_unique p) hp

/-- `PairLat 2 1 ≃ ℤ`: the merged total momentum. -/
def pairLat2 : PairLat 2 1 ≃ ℤ where
  toFun r := r.1 0
  invFun M := ⟨![M, 0], rfl⟩
  left_inv r := by
    refine Subtype.ext (funext fun i => ?_)
    fin_cases i
    · rfl
    · exact r.2.symm
  right_inv M := rfl

theorem pairSplit_two (r : PairLat 2 1) (n : ℤ) :
    pairSplit 0 1 (by decide) (r, n) = ![r.1 0 - n, n] := by
  funext i
  fin_cases i
  · simp [pairSplit]
  · simp [pairSplit]

theorem diagTraceN_two (u : SymSec L 2) (r : PairLat 2 1) :
    diagTraceN L 2 p0 u r = A002.trace L (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) (r.1 0) := by
  unfold diagTraceN A002.trace
  refine tsum_congr fun n => ?_
  rw [coef_finToTwo]
  show (fourierBasisN L 2).repr (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))
    (pairSplit 0 1 (by decide) (r, n)) = _
  rw [pairSplit_two]

/-- **Form correspondence for `N = 2`.** The N-particle form equals the accepted A-002 form
through the carrier bijection. -/
theorem formQN_two (ε : ℝ) (u v : SymSec L 2) :
    formQN L 2 ε u v = A002.formQ L ε (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)))
      (finToTwo L (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) := by
  unfold formQN A002.formQ
  congr 1
  · rw [← idx2.symm.tsum_eq]
    refine tsum_congr fun p => ?_
    simp only [idx2, Equiv.coe_fn_symm_mk, coef_finToTwo, wtN_two]
    rfl
  · rw [sum_pairIdx_two]
    have h : ∑' r : PairLat 2 1, conj (diagTraceN L 2 p0 v r) * diagTraceN L 2 p0 u r =
        ∑' M : ℤ, conj (A002.trace L (finToTwo L (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) M) *
          A002.trace L (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) M := by
      rw [← pairLat2.tsum_eq]
      refine tsum_congr fun r => ?_
      rw [diagTraceN_two, diagTraceN_two]
      rfl
    show ((2 * ε / L : ℝ) : ℂ) * ∑' r : PairLat 2 1, _ = _
    rw [h]
    push_cast
    rfl

theorem inner_finToTwo (g h : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) :
    ⟪finToTwo L g, finToTwo L h⟫_ℂ = ⟪g, h⟫_ℂ := (finToTwo L).inner_map_map g h

theorem symmetric_twoToFin {w : PhysicalTwoParticleL2 L} (hw : A002.IsSymmetric L w) :
    twoToFin L w ∈ SymmetricSectorSpace (volume : Measure (AddCircle L)) 2 :=
  (isSymmetric_finToTwo_iff L _).1 (by rw [finToTwo_twoToFin]; exact hw)

theorem isH1N_iff_two (u : SymSec L 2) :
    IsH1N L 2 u ↔ A002.IsH1 L (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) :=
  (isH1_finToTwo_iff L _).symm

/-- Transfer of the form identity between the two carriers. -/
theorem form_transfer (ε : ℝ) (u f : SymSec L 2) :
    (∀ v : SymSec L 2, IsH1N L 2 v → formQN L 2 ε u v = ⟪v, f⟫_ℂ) ↔
      ∀ v' : PhysicalTwoParticleL2 L, A002.IsSymmetric L v' → A002.IsH1 L v' →
        A002.formQ L ε (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) v' =
          ⟪v', finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ := by
  constructor
  · intro h v' hs hh
    let v : SymSec L 2 := ⟨twoToFin L v', symmetric_twoToFin L hs⟩
    have hv : IsH1N L 2 v := (isH1N_iff_two L v).2 (by
      show A002.IsH1 L (finToTwo L (twoToFin L v'))
      rw [finToTwo_twoToFin]; exact hh)
    have := h v hv
    rw [formQN_two] at this
    have e : finToTwo L (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) = v' :=
      finToTwo_twoToFin L v'
    rw [e] at this
    rw [this]
    calc ⟪v, f⟫_ℂ = ⟪(v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
          (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ := rfl
      _ = ⟪finToTwo L (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
          finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))⟫_ℂ :=
        (inner_finToTwo L _ _).symm
      _ = _ := by rw [e]
  · intro h v hv
    have := h (finToTwo L (v : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)))
      ((isSymmetric_finToTwo_iff L _).2 v.2) ((isH1N_iff_two L v).1 hv)
    rw [formQN_two, this, inner_finToTwo]
    rfl

/-- The Kato domains correspond. -/
theorem inKato_two_iff (ε : ℝ) (u : SymSec L 2) :
    InKatoDomainN L 2 ε u ↔
      A002.InKatoDomain L ε (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) := by
  constructor
  · rintro ⟨hu, f, hf⟩
    exact ⟨(isSymmetric_finToTwo_iff L _).2 u.2, (isH1N_iff_two L u).1 hu,
      finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
      (isSymmetric_finToTwo_iff L _).2 f.2, (form_transfer L ε u f).1 hf⟩
  · rintro ⟨-, hh, f', hfs, hf'⟩
    let f : SymSec L 2 := ⟨twoToFin L f', symmetric_twoToFin L hfs⟩
    refine ⟨(isH1N_iff_two L u).2 hh, f, (form_transfer L ε u f).2 ?_⟩
    have e : finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) = f' :=
      finToTwo_twoToFin L f'
    rw [e]; exact hf'

/-- **Bridge, domain.** For `N = 2` and `0 ≤ ε`, `u` is in the domain of `hamOpN` iff its image
under the carrier bijection is in the domain of the accepted A-002 operator `hamOp`. -/
theorem hamOpN_two_domain (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L 2) :
    u ∈ (hamOpN L 2 ε hε).domain ↔
      finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) ∈
        (A002.hamOp L ε).domain := by
  rw [← kato_iff_domainN ε hε, ← A002.kato_iff_domain]
  exact inKato_two_iff L ε u

/-- **Bridge, action.** `hamOpN L 2 ε` corresponds to `A002.hamOp L ε` through `finToTwo`. -/
theorem hamOpN_two_apply (ε : ℝ) (hε : 0 ≤ ε) (u : (hamOpN L 2 ε hε).domain) :
    finToTwo L (hamOpN L 2 ε hε u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) =
      A002.hamOp L ε ⟨finToTwo L ((u : SymSec L 2) : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
        (hamOpN_two_domain L ε hε u).1 u.2⟩ := by
  symm
  rw [A002.hamOp_eq_iff_form]
  refine ⟨(isSymmetric_finToTwo_iff L _).2 (hamOpN L 2 ε hε u).2, ?_⟩
  exact (form_transfer L ε u (hamOpN L 2 ε hε u)).1
    (((hamOpN_eq_iff_form ε hε u _).1 rfl))

/-- Every vector of the A-002 domain comes from the domain of `hamOpN`. -/
theorem exists_hamOpN_two_of_mem (ε : ℝ) (hε : 0 ≤ ε) {w : PhysicalTwoParticleL2 L}
    (hw : w ∈ (A002.hamOp L ε).domain) :
    ∃ u : (hamOpN L 2 ε hε).domain,
      finToTwo L ((u : SymSec L 2) : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) = w := by
  have hs : A002.IsSymmetric L w := ((A002.mem_hamOp_domain_iff L ε w).1 hw).1
  let u : SymSec L 2 := ⟨twoToFin L w, symmetric_twoToFin L hs⟩
  have e : finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) = w :=
    finToTwo_twoToFin L w
  refine ⟨⟨u, (hamOpN_two_domain L ε hε u).2 (by rw [e]; exact hw)⟩, e⟩

/-- **The symmetric-carrier bijection**: `Sym² L²(𝕋_L)` as the symmetric part of the accepted
two-particle torus space. -/
def symSecTwoEquiv : SymSec L 2 ≃ {w : PhysicalTwoParticleL2 L // A002.IsSymmetric L w} where
  toFun u := ⟨finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
    (isSymmetric_finToTwo_iff L _).2 u.2⟩
  invFun w := ⟨twoToFin L w.1, symmetric_twoToFin L w.2⟩
  left_inv u := Subtype.ext (twoToFin_finToTwo L _)
  right_inv w := Subtype.ext (finToTwo_twoToFin L _)

/-- **Bridge, graphs.** `hamOpN L 2 ε` and `A002.hamOp L ε` have corresponding graphs under the
carrier bijection. -/
theorem hamOpN_two_graph (ε : ℝ) (hε : 0 ≤ ε) (u f : SymSec L 2) :
    (u, f) ∈ (hamOpN L 2 ε hε).graph ↔
      (finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
        finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2))) ∈
        (A002.hamOp L ε).graph := by
  rw [LinearPMap.mem_graph_iff', LinearPMap.mem_graph_iff']
  constructor
  · rintro ⟨y, hy⟩
    have hyu : (y : SymSec L 2) = u := congrArg Prod.fst hy
    have hyf : hamOpN L 2 ε hε y = f := congrArg Prod.snd hy
    refine ⟨⟨finToTwo L ((y : SymSec L 2) : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
      (hamOpN_two_domain L ε hε y).1 y.2⟩, ?_⟩
    refine Prod.ext ?_ ?_
    · show finToTwo L ((y : SymSec L 2) : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) = _
      rw [hyu]
    · exact (hamOpN_two_apply L ε hε y).symm.trans (by rw [hyf])
  · rintro ⟨y', hy'⟩
    have h1 : (y' : PhysicalTwoParticleL2 L) =
        finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) := congrArg Prod.fst hy'
    have h2 : A002.hamOp L ε y' =
        finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) := congrArg Prod.snd hy'
    have hu : u ∈ (hamOpN L 2 ε hε).domain := (hamOpN_two_domain L ε hε u).2 (h1 ▸ y'.2)
    refine ⟨⟨u, hu⟩, ?_⟩
    have h3 := hamOpN_two_apply L ε hε ⟨u, hu⟩
    have h4 : A002.hamOp L ε ⟨finToTwo L (u : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)),
        (hamOpN_two_domain L ε hε u).1 hu⟩ = A002.hamOp L ε y' := by
      congr 1
      exact Subtype.ext h1.symm
    have h5 : finToTwo L (hamOpN L 2 ε hε ⟨u, hu⟩ : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) =
        finToTwo L (f : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) := by
      rw [h3, h4, h2]
    have h6 : hamOpN L 2 ε hε ⟨u, hu⟩ = f := Subtype.ext ((finToTwo L).injective h5)
    rw [h6]

end LiebLiniger.FixedPeriod.EXT.HamN
