import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNTrace
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNKatoClosed

/-! LLFP-EXT-BETHE (support F1): the `N`-particle Lieb–Liniger Kato operator `hamOpN` on the symmetric
sector `Sym^N L²(𝕋_L)`.

**Carrier.** `SymSec L N = SymmetricSector (volume : Measure (AddCircle L)) N`, the accepted closed
subspace of permutation-invariant vectors of `L²((𝕋_L)^N, volume^N)` (unnormalized product volume,
mass `L^N`, no `N!`). This is the accepted physical carrier; the interval carrier
`circleIntervalSymmetricSectorEquiv` is a unitary image of it and is only used by consumers.

**Form.** For `u, v` in the form domain `H¹_sym`,
`q_ε(u,v) = Σ_a ⟨∂_a u, ∂_a v⟩ + 2ε Σ_{a<b} ∫_{𝕋_L^{N-1}} conj(v|_{x_a=x_b}) u|_{x_a=x_b}`
is realized in the physical Fourier basis `e_m = L^{-N/2} e^{i Σ_i k_{m_i} x_i}`, `k_n = 2πn/L`:
* `H¹_sym = {u ∈ Sym : Σ_m (Σ_i k_{m_i}²) |û_m|² < ∞}` (`IsH1N`);
* `Σ_a ‖∂_a u‖² = Σ_m (Σ_i k_{m_i}²) |û_m|²` (Parseval; `∂_a e_m = i k_{m_a} e_m`);
* the diagonal trace of the pair `a<b` has Fourier coefficients (in the other modes and the merged
  total momentum `r_a`) `Σ_n û(pairSplit (r,n))` (`diagTraceN`), and
  `∫ conj(v|diag) u|diag = L⁻¹ Σ_r conj(tr v (r)) tr u (r)`: `diag_integral_diagTraceN`
  (`LLFP_EXT_BetheHamNRestrictForm`) proves `∫_{𝕋_L^N} |u(x_b := x_a)|² dx = Σ_r |tr u (r)|²` for
  every vector with finite Fourier support (the integrand does not depend on `x_b`, which accounts for
  the factor `L`); for general `H¹` vectors the trace is the continuous extension of this
  restriction, bounded by `formNormN_equiv` (the N-fold diagonal-trace bound).

`hamOpN L N ε hε` is the form-representation (Kato) operator of this closed nonnegative form
(`0 ≤ ε`), a `LinearPMap` on the carrier. We prove (see the end of the file) that its domain is the
Kato domain, that it is symmetric, nonnegative, densely defined and self-adjoint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators LinearPMap

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum

variable (L : ℝ) [Fact (0 < L)] (N : ℕ)

/-- The physical carrier `Sym^N L²(𝕋_L)`. -/
abbrev SymSec : Type := SymmetricSector (volume : Measure (AddCircle L)) N

/-- Index set of the pair channels `a < b`. -/
abbrev PairIdx : Type := {p : Fin N × Fin N // p.1 < p.2}

/-- Fourier coefficient `û_m = ⟨e_m, u⟩` of a vector of the carrier. -/
def coefSec (u : SymSec L N) (m : Fin N → ℤ) : ℂ := cSector L N u m

/-- `u ∈ H¹_sym`: `Σ_m (Σ_i k_{m_i}²) |û_m|² < ∞`. -/
def IsH1N (u : SymSec L N) : Prop := Summable fun m => wtN L N m * ‖coefSec L N u m‖ ^ 2

/-- Fourier coefficient at `r` (other modes, merged total momentum of the pair) of the restriction
of `u` to the diagonal `x_a = x_b` of the pair channel `p = (a,b)`: `Σ_n û(pairSplit (r,n))`. -/
def diagTraceN (p : PairIdx N) (u : SymSec L N) (r : PairLat N p.1.2) : ℂ :=
  ∑' n : ℤ, coefSec L N u (pairSplit p.1.1 p.1.2 (ne_of_lt p.2) (r, n))

/-- The `N`-particle Lieb–Liniger quadratic form `q_ε` in Fourier variables:
`Σ_m (Σ_i k_{m_i}²) conj(v̂_m) û_m + (2ε/L) Σ_{a<b} Σ_r conj(tr_{ab} v (r)) tr_{ab} u (r)`. -/
def formQN (ε : ℝ) (u v : SymSec L N) : ℂ :=
  ∑' m, (wtN L N m : ℂ) * (conj (coefSec L N v m) * coefSec L N u m) +
    ∑ p : PairIdx N, ((2 * ε / L : ℝ) : ℂ) *
      ∑' r : PairLat N p.1.2, conj (diagTraceN L N p v r) * diagTraceN L N p u r

/-- The Kato (form-representation) domain: `u ∈ H¹_sym` and some `f` of the carrier satisfies
`q_ε(u,v) = ⟨v,f⟩` for every `v ∈ H¹_sym`. -/
def InKatoDomainN (ε : ℝ) (u : SymSec L N) : Prop :=
  IsH1N L N u ∧ ∃ f : SymSec L N, ∀ v : SymSec L N, IsH1N L N v →
    formQN L N ε u v = ⟪v, f⟫_ℂ

/-- The Kato data of the `N`-particle form: Fourier coefficients, kinetic symbol and the pair
diagonal-trace channels with coupling `2ε/L`. -/
def hamKato (ε : ℝ) (hε : 0 ≤ ε) : KatoData (SymSec L N) where
  ι := Fin N → ℤ
  cI := cSector L N
  wt := wtN L N
  wt_nonneg := wtN_nonneg L N
  J := PairIdx N
  fin := inferInstance
  R := fun p => PairLat N p.1.2
  φ := fun p => pairSplit p.1.1 p.1.2 (ne_of_lt p.2)
  c := fun _ => 2 * ε / L
  c_nonneg := fun _ => by
    have : 0 < L := Fact.out
    positivity
  B := ∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹
  B_nonneg := tsum_nonneg fun n => inv_nonneg.2 (by positivity)
  fibre_bound := fun p r F => pair_fibre_bound L Fact.out p.1.1 p.1.2 (ne_of_lt p.2) r F

variable {L N}

theorem hamKato_isH1_iff (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L N) :
    (hamKato L N ε hε).IsH1 u ↔ IsH1N L N u := Iff.rfl

theorem hamKato_formQ (ε : ℝ) (hε : 0 ≤ ε) (u v : SymSec L N) :
    (hamKato L N ε hε).formQ u v = formQN L N ε u v := rfl

theorem hamKato_mem_domH1 (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L N) :
    u ∈ (hamKato L N ε hε).domH1 ↔ IsH1N L N u := Iff.rfl

/-! ### Density of the form domain -/

/-- The cube of modes `|m_i| ≤ n`. -/
def boxN (N n : ℕ) : Finset (Fin N → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n

theorem boxN_mono (N : ℕ) : Monotone (boxN N) := by
  intro n n' h
  refine Fintype.piFinset_subset _ _ fun i => ?_
  intro x hx
  simp only [Finset.mem_Icc] at hx ⊢
  omega

theorem exists_mem_boxN (N : ℕ) (m : Fin N → ℤ) : ∃ n, m ∈ boxN N n := by
  refine ⟨∑ i, (m i).natAbs, ?_⟩
  simp only [boxN, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have h : (m i).natAbs ≤ ∑ j, (m j).natAbs :=
    Finset.single_le_sum (f := fun j => (m j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

theorem mem_boxN_comp (N n : ℕ) (σ : Equiv.Perm (Fin N)) (m : Fin N → ℤ) :
    (fun i => m (σ i)) ∈ boxN N n ↔ m ∈ boxN N n := by
  simp only [boxN, Fintype.mem_piFinset]
  exact ⟨fun h i => by simpa using h (σ.symm i), fun h i => h (σ i)⟩

/-- The `n`-th Fourier truncation of a vector of the carrier. -/
def truncN (u : SymSec L N) (n : ℕ) :
    ProductL2 (volume : Measure (AddCircle L)) (Fin N) :=
  ∑ m ∈ boxN N n, (fourierBasisN L N).repr (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N)) m •
    fourierVecN L N m

theorem repr_truncN (u : SymSec L N) (n : ℕ) (m' : Fin N → ℤ) :
    (fourierBasisN L N).repr (truncN u n) m' =
      if m' ∈ boxN N n then cSector L N u m' else 0 := by
  rw [coefN_eq]
  unfold truncN
  rw [inner_sum]
  simp only [inner_smul_right, inner_fourierVecN, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  rfl

theorem truncN_mem (u : SymSec L N) (n : ℕ) :
    truncN u n ∈ SymmetricSectorSpace (volume : Measure (AddCircle L)) N := by
  rw [mem_symmetricSectorSpace_iff_coefN]
  intro σ m
  rw [repr_truncN, repr_truncN]
  by_cases h : m ∈ boxN N n
  · have h' := (mem_boxN_comp N n σ m).2 h
    simp only [h, h', ite_true]
    exact cSector_symm L N u σ m
  · have h' : ¬ (fun i => m (σ i)) ∈ boxN N n := fun h2 => h ((mem_boxN_comp N n σ m).1 h2)
    simp [h, h']

theorem truncN_tendsto (u : SymSec L N) :
    Filter.Tendsto (fun n => truncN u n) Filter.atTop
      (nhds (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))) := by
  have h := (fourierBasisN L N).hasSum_repr (u : ProductL2 (volume : Measure (AddCircle L)) (Fin N))
  have hb := Filter.tendsto_atTop_finset_of_monotone (boxN_mono N) (exists_mem_boxN N)
  have := h.comp hb
  simpa [truncN, Function.comp_def] using this

theorem dense_domH1 (ε : ℝ) (hε : 0 ≤ ε) : Dense ((hamKato L N ε hε).domH1 : Set (SymSec L N)) := by
  intro u
  let un : ℕ → SymSec L N := fun n => ⟨truncN u n, truncN_mem u n⟩
  have hlim : Filter.Tendsto un Filter.atTop (nhds u) :=
    tendsto_subtype_rng.2 (truncN_tendsto u)
  refine mem_closure_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
  refine (hamKato_mem_domH1 ε hε (un n)).2 ?_
  show Summable fun m => wtN L N m * ‖cSector L N (un n) m‖ ^ 2
  refine summable_of_ne_finset_zero (s := boxN N n) fun m hm => ?_
  have : cSector L N (un n) m = 0 := by
    show (fourierBasisN L N).repr (truncN u n) m = 0
    rw [repr_truncN]; simp [hm]
  simp [this]

/-! ### The operator -/

variable (L N) in
/-- **The `N`-particle Lieb–Liniger Hamiltonian** `-Σ_a ∂_a² + 2ε Σ_{a<b} δ(x_a - x_b)` on
`Sym^N L²(𝕋_L)`, defined as the Kato (form-representation) operator of the closed nonnegative
form `formQN`. -/
def hamOpN (ε : ℝ) (hε : 0 ≤ ε) : SymSec L N →ₗ.[ℂ] SymSec L N := (hamKato L N ε hε).katoOp

/-- The domain of `hamOpN` is exactly the Kato domain of the form. -/
theorem kato_iff_domainN (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L N) :
    InKatoDomainN L N ε u ↔ u ∈ (hamOpN L N ε hε).domain := by
  have hD := dense_domH1 (L := L) (N := N) ε hε
  unfold hamOpN
  rw [(hamKato L N ε hε).mem_katoOp_domain_iff hD]
  constructor
  · rintro ⟨hu, f, hf⟩
    exact ⟨hu, f, fun v => hf v.1 v.2⟩
  · rintro ⟨hu, f, hf⟩
    exact ⟨hu, f, fun v hv => hf ⟨v, hv⟩⟩

/-- `H u = f` iff the form identity holds against every test vector of `H¹_sym`. -/
theorem hamOpN_eq_iff_form (ε : ℝ) (hε : 0 ≤ ε) (u : (hamOpN L N ε hε).domain) (f : SymSec L N) :
    hamOpN L N ε hε u = f ↔ ∀ v : SymSec L N, IsH1N L N v → formQN L N ε u v = ⟪v, f⟫_ℂ := by
  have hD := dense_domH1 (L := L) (N := N) ε hε
  exact ((hamKato L N ε hε).katoOp_eq_iff hD u f).trans
    ⟨fun h v hv => h ⟨v, hv⟩, fun h v => h v.1 v.2⟩

/-- `hamOpN` is a nonnegative operator. -/
theorem hamOpN_nonneg (ε : ℝ) (hε : 0 ≤ ε) (u : (hamOpN L N ε hε).domain) :
    0 ≤ (⟪(u : SymSec L N), hamOpN L N ε hε u⟫_ℂ).re ∧
      (⟪(u : SymSec L N), hamOpN L N ε hε u⟫_ℂ).im = 0 :=
  (hamKato L N ε hε).katoOp_nonneg (dense_domH1 ε hε) u

/-- `hamOpN` is symmetric. -/
theorem hamOpN_symmetric (ε : ℝ) (hε : 0 ≤ ε) (u v : (hamOpN L N ε hε).domain) :
    ⟪hamOpN L N ε hε u, (v : SymSec L N)⟫_ℂ = ⟪(u : SymSec L N), hamOpN L N ε hε v⟫_ℂ :=
  (hamKato L N ε hε).katoOp_symmetric (dense_domH1 ε hε) u v

/-- `hamOpN` is densely defined. -/
theorem hamOpN_dense_domain (ε : ℝ) (hε : 0 ≤ ε) :
    Dense ((hamOpN L N ε hε).domain : Set (SymSec L N)) :=
  (hamKato L N ε hε).dense_katoOp_domain (dense_domH1 ε hε)

/-- **`hamOpN` is self-adjoint**: `hamOpN† = hamOpN` (Mathlib `LinearPMap.adjoint`). -/
theorem hamOpN_isSelfAdjoint (ε : ℝ) (hε : 0 ≤ ε) : IsSelfAdjoint (hamOpN L N ε hε) :=
  (hamKato L N ε hε).katoOp_isSelfAdjoint (dense_domH1 ε hε)

/-- `hamOpN + 1` is onto. -/
theorem hamOpN_add_one_surj (ε : ℝ) (hε : 0 ≤ ε) (g : SymSec L N) :
    ∃ u : (hamOpN L N ε hε).domain, hamOpN L N ε hε u + (u : SymSec L N) = g :=
  (hamKato L N ε hε).katoOp_add_one_surj (dense_domH1 ε hε) g

/-! ### Closedness of the form -/

/-- The squared form norm `Re q_ε(u,u) + ‖u‖²`. -/
def formNormN (L : ℝ) [Fact (0 < L)] (N : ℕ) (ε : ℝ) (u : SymSec L N) : ℝ :=
  (formQN L N ε u u).re + ‖u‖ ^ 2

theorem formQN_self_nonneg (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L N) :
    0 ≤ (formQN L N ε u u).re ∧ (formQN L N ε u u).im = 0 :=
  (hamKato L N ε hε).formQ_self_nonneg u

theorem formQN_conj (ε : ℝ) (hε : 0 ≤ ε) (u v : SymSec L N) (hu : IsH1N L N u)
    (hv : IsH1N L N v) : formQN L N ε v u = conj (formQN L N ε u v) :=
  (hamKato L N ε hε).formQ_conj ⟨u, hu⟩ ⟨v, hv⟩

/-- The `H¹` norm squared `Σ_m (1 + Σ_i k_{m_i}²) |û_m|²`. -/
def h1NormSqN (L : ℝ) [Fact (0 < L)] (N : ℕ) (u : SymSec L N) : ℝ :=
  ∑' m, (1 + wtN L N m) * ‖coefSec L N u m‖ ^ 2

/-- **Norm equivalence.** On `H¹_sym` the form norm is equivalent to the `H¹` norm; the constants are
explicit and independent of `u`:
`‖u‖²_{H¹} ≤ Re q_ε(u,u) + ‖u‖² ≤ (1 + C(N,2) · (2ε/L) · B) ‖u‖²_{H¹}`,
`B = Σ_n (1 + k_n²)⁻¹`. This is the N-fold diagonal-trace bound. -/
theorem formNormN_equiv (ε : ℝ) (hε : 0 ≤ ε) (u : SymSec L N) (hu : IsH1N L N u) :
    h1NormSqN L N u ≤ formNormN L N ε u ∧
      formNormN L N ε u ≤ (1 + (Fintype.card (PairIdx N) : ℝ) * (2 * ε / L) *
        ∑' n : ℤ, (1 + waveNumber L n ^ 2)⁻¹) * h1NormSqN L N u := by
  have h1 : h1NormSqN L N u = ‖(hamKato L N ε hε).xi ⟨u, hu⟩‖ ^ 2 :=
    ((hamKato L N ε hε).norm_sq_xi ⟨u, hu⟩).symm
  have hfn : formNormN L N ε u = (hamKato L N ε hε).formNorm u := rfl
  refine ⟨?_, ?_⟩
  · rw [h1, hfn]; exact (hamKato L N ε hε).sq_norm_xi_le_formNorm ⟨u, hu⟩
  · rw [h1, hfn]
    have := (hamKato L N ε hε).formNorm_le ⟨u, hu⟩
    have hsum : (∑ j, (hamKato L N ε hε).c j) = (Fintype.card (PairIdx N) : ℝ) * (2 * ε / L) := by
      show ∑ _j : PairIdx N, (2 * ε / L) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsum] at this
    exact this

/-- **The form is closed.** Every sequence in `H¹_sym` that is Cauchy for the form norm converges,
in the form norm, to an element of `H¹_sym`. -/
theorem formQN_closed (ε : ℝ) (hε : 0 ≤ ε) (u : ℕ → SymSec L N) (hu : ∀ n, IsH1N L N (u n))
    (hc : ∀ δ > 0, ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, formNormN L N ε (u m - u n) < δ) :
    ∃ v : SymSec L N, IsH1N L N v ∧
      ∀ δ > 0, ∃ M : ℕ, ∀ n ≥ M, formNormN L N ε (u n - v) < δ := by
  obtain ⟨v, hv⟩ := (hamKato L N ε hε).formNorm_complete (fun n => ⟨u n, hu n⟩) hc
  exact ⟨v, v.2, hv⟩

end LiebLiniger.FixedPeriod.EXT.HamN
