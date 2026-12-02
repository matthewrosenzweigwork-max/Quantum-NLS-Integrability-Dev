/-
Candidate provider for LLFP-EXT-CHARGES; not accepted or rooted.
Frozen source 85-100, SHA256 25a483881c26ee04fa800ee5334abf5af5accd89bdc1f84459e09cafd36fd561:
"The exact conserved operator Qhat_(2j)(eps) has eigenvalue sum_a k_a^(2j)" on the SAME periodic Bethe
basis.  Here the basis is the family `LLFPB5_G_psi` over `LLFPB4_B5_AdmissibleLabels N` of `llfp_ext_bethe`
(orthonormal AND complete, both proved there), the eigenvalue is `q_j(I) = sum_a k(I)_a^(2j)` with the
unique ordered real roots `k(I) = LLFPB5_G_canonicalRoots`, and `Qhat_(2j)` is the accepted maximal diagonal
multiplier `A009.diagonalOperator` of that Hilbert basis (diagonal self-adjoint spectral realization; NOT a
normal-ordered differential polynomial).  The vacuum (`N = 0`) has eigenvalue `0` for every `j`.
`Qhat_0` is the number operator (`N` on the sector `N`) and `Qhat_2 = hamOpN` (equality of linear
partial maps: equal domains and action).  No hypothesis beyond `L > 0`, `eps > 0`, `N`.
The full exponent `K` (eigenvalue `eps * sum_a W(k_a)`) is NOT part of this node.
-/
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BETHE
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_009MultiplierDomain

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace lp ENNReal LinearPMap
namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.Spectral

/-! ### Generic diagonal self-adjoint operator of a Hilbert basis (no provider) -/

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H) (q : ι → ℝ)

/-- The diagonal operator with eigenvalue `q i` on the basis vector `b i`: the accepted maximal diagonal
multiplier of `LLFP_A_009DiagonalMultiplier`. -/
def LLFPExtDiag : H →ₗ.[ℂ] H := LiebLiniger.FixedPeriod.A009.diagonalOperator b q

theorem LLFPExtDiag_mem_domain_iff (u : H) :
    u ∈ (LLFPExtDiag b q).domain ↔ Summable (fun i => q i ^ 2 * ‖⟪b i, u⟫_ℂ‖ ^ 2) := by
  unfold LLFPExtDiag
  rw [LiebLiniger.FixedPeriod.A009.mem_diagonalDomain_iff_summable]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

theorem LLFPExtDiag_coeff (u : (LLFPExtDiag b q).domain) (i : ι) :
    ⟪b i, LLFPExtDiag b q u⟫_ℂ = (q i : ℂ) * ⟪b i, (u : H)⟫_ℂ :=
  LiebLiniger.FixedPeriod.A009.diagonalOperator_coeff b q u i

theorem LLFPExtDiag_eigen (i : ι) :
    ∃ h : b i ∈ (LLFPExtDiag b q).domain, LLFPExtDiag b q ⟨b i, h⟩ = (q i : ℂ) • b i :=
  ⟨LiebLiniger.FixedPeriod.A009.basis_mem_diagonalDomain b q i,
    LiebLiniger.FixedPeriod.A009.diagonalOperator_basis b q i⟩

theorem LLFPExtDiag_symmetric : (LLFPExtDiag b q).IsFormalAdjoint (LLFPExtDiag b q) :=
  LiebLiniger.FixedPeriod.A009.diagonalOperator_formalAdjoint b q

theorem LLFPExtDiag_isSelfAdjoint : IsSelfAdjoint (LLFPExtDiag b q) :=
  LiebLiniger.FixedPeriod.A009.diagonalOperator_isSelfAdjoint b q

theorem LLFPExtDiag_isClosed : (LLFPExtDiag b q).IsClosed :=
  (LLFPExtDiag_isSelfAdjoint b q).isClosed

theorem LLFPExtDiag_quadraticForm (u : (LLFPExtDiag b q).domain) :
    HasSum (fun i => q i * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2) (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).re := by
  have hs := b.hasSum_inner_mul_inner (u : H) (LLFPExtDiag b q u)
  have ht (i : ι) :
      (⟪(u : H), b i⟫_ℂ * ⟪b i, LLFPExtDiag b q u⟫_ℂ).re = q i * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 := by
    rw [LLFPExtDiag_coeff, ← inner_conj_symm (u : H) (b i)]
    rw [show starRingEnd ℂ ⟪b i, (u : H)⟫_ℂ * ((q i : ℂ) * ⟪b i, (u : H)⟫_ℂ) =
        (q i : ℂ) * (starRingEnd ℂ ⟪b i, (u : H)⟫_ℂ * ⟪b i, (u : H)⟫_ℂ) by ring]
    rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
    rfl
  have hr := Complex.hasSum_re hs
  simpa only [ht] using hr

theorem LLFPExtDiag_inner_im_eq_zero (u : (LLFPExtDiag b q).domain) :
    (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).im = 0 := by
  have h := LLFPExtDiag_symmetric b q u u
  have h2 : starRingEnd ℂ ⟪(u : H), LLFPExtDiag b q u⟫_ℂ = ⟪(u : H), LLFPExtDiag b q u⟫_ℂ := by
    rw [inner_conj_symm]; exact h
  exact Complex.conj_eq_iff_im.mp h2

theorem LLFPExtDiag_nonneg (hq : ∀ i, 0 ≤ q i) (u : (LLFPExtDiag b q).domain) :
    0 ≤ (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).re ∧ (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).im = 0 :=
  ⟨(LLFPExtDiag_quadraticForm b q u).nonneg (fun i => mul_nonneg (hq i) (sq_nonneg _)),
    LLFPExtDiag_inner_im_eq_zero b q u⟩

/-- Uniqueness: a self-adjoint operator having every `b i` in its domain with `T (b i) = q i • b i`
is the diagonal operator. -/
theorem LLFPExtDiag_unique (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)
    (hb : ∀ i, ∃ h : b i ∈ T.domain, T ⟨b i, h⟩ = (q i : ℂ) • b i) :
    T = LLFPExtDiag b q := by
  have hTd : T† = T := hT
  have hdense : Dense (T.domain : Set H) := hT.dense_domain
  have hsym : T.IsFormalAdjoint T := by
    have := LinearPMap.adjoint_isFormalAdjoint hdense
    rwa [hTd] at this
  have hcoef : ∀ (x : T.domain) (i : ι), ⟪b i, T x⟫_ℂ = (q i : ℂ) * ⟪b i, (x : H)⟫_ℂ := by
    intro x i
    obtain ⟨h, he⟩ := hb i
    have h1 := hsym ⟨b i, h⟩ x
    rw [he, inner_smul_left] at h1
    simpa only [Complex.conj_ofReal] using h1.symm
  have hmem : ∀ x : T.domain, (x : H) ∈ (LLFPExtDiag b q).domain :=
    fun x => ⟨T x, fun i => hcoef x i⟩
  have hagree : ∀ x : T.domain, T x = LLFPExtDiag b q ⟨(x : H), hmem x⟩ := by
    intro x
    apply LiebLiniger.FixedPeriod.A009.basis_ext b
    intro i
    rw [hcoef x i]
    exact (LLFPExtDiag_coeff b q ⟨(x : H), hmem x⟩ i).symm
  have hle : T ≤ LLFPExtDiag b q := by
    refine ⟨fun x hx => hmem ⟨x, hx⟩, ?_⟩
    intro x y hxy
    have : y = ⟨(x : H), hmem x⟩ := Subtype.ext hxy.symm
    rw [this]; exact hagree x
  have hdom : (LLFPExtDiag b q).domain ≤ T.domain := by
    intro u hu
    have hu' : u ∈ T†.domain := by
      apply LinearPMap.mem_adjoint_domain_of_exists
      refine ⟨LLFPExtDiag b q ⟨u, hu⟩, fun x => ?_⟩
      have h1 := LLFPExtDiag_symmetric b q ⟨u, hu⟩ ⟨(x : H), hmem x⟩
      rw [← hagree x] at h1
      exact h1
    rwa [hTd] at hu'
  exact LinearPMap.eq_of_le_of_domain_eq hle (le_antisymm hle.1 hdom)

theorem LLFPExtDiag_inner_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (x y : E) (c : ℂ) : ⟪x, c • y⟫_ℂ = c * ⟪x, y⟫_ℂ :=
  inner_smul_right x y c

/-- A diagonal operator with constant eigenvalue `c` is `c` times the identity on all of `H`. -/
theorem LLFPExtDiag_const_domain (c : ℝ) (hc : ∀ i, q i = c) (ψ : H) :
    ψ ∈ (LLFPExtDiag b q).domain := by
  refine (LLFPExtDiag_mem_domain_iff b q ψ).mpr ?_
  have hs := (lp.memℓp (b.repr ψ)).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
  have hs' : Summable (fun i => ‖⟪b i, ψ⟫_ℂ‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply] using hs
  simpa only [hc] using hs'.mul_left (c ^ 2)

theorem LLFPExtDiag_const_apply (c : ℝ) (hc : ∀ i, q i = c) (u : (LLFPExtDiag b q).domain) :
    LLFPExtDiag b q u = (c : ℂ) • (u : H) := by
  apply LiebLiniger.FixedPeriod.A009.basis_ext b
  intro i
  rw [LLFPExtDiag_coeff, hc, LLFPExtDiag_inner_smul]

/-! The same statements for a family `v` that equals the basis (for stating results on named vectors). -/

theorem LLFPExtDiag_mem_domain_iff_of_eq (v : ι → H) (hv : ⇑b = v) (u : H) :
    u ∈ (LLFPExtDiag b q).domain ↔ Summable (fun i => q i ^ 2 * ‖⟪v i, u⟫_ℂ‖ ^ 2) := by
  subst hv; exact LLFPExtDiag_mem_domain_iff b q u

theorem LLFPExtDiag_eigen_of_eq (v : ι → H) (hv : ⇑b = v) (i : ι) :
    ∃ h : v i ∈ (LLFPExtDiag b q).domain, LLFPExtDiag b q ⟨v i, h⟩ = (q i : ℂ) • v i := by
  subst hv; exact LLFPExtDiag_eigen b q i

theorem LLFPExtDiag_unique_of_eq (v : ι → H) (hv : ⇑b = v) (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T)
    (hb : ∀ i, ∃ h : v i ∈ T.domain, T ⟨v i, h⟩ = (q i : ℂ) • v i) :
    T = LLFPExtDiag b q := by
  subst hv; exact LLFPExtDiag_unique b q T hT hb

end Generic

/-! ### The charges on the Bethe basis of `llfp_ext_bethe` -/

section Bethe
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε)

/-- The charge eigenvalue `q_j(I) = sum_a k(I)_a^(2j)` of the admissible label `I`, with the unique
ordered real roots `k(I)` of `llfp_ext_bethe`; `j = 0` gives the particle number. -/
def LLFPExtChargeEigenvalue {N : ℕ} (j : ℕ) (I : LLFPB4_B5_AdmissibleLabels N) : ℝ :=
  ∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ (2 * j)

/-- The Bethe family of `llfp_ext_bethe` as a Hilbert basis of `Sym^N L²(T_L)` (orthonormality and
completeness are the first two conjuncts of `llfp_ext_bethe`). -/
def LLFPExtChargeBasis (N : ℕ) :
    HilbertBasis (LLFPB4_B5_AdmissibleLabels N) ℂ
      (SymmetricSector (volume : Measure (AddCircle L)) N) :=
  HilbertBasis.mk (LLFPB5_G_psi_orthonormal L ε hε) (llfp_ext_bethe L ε hε N).2.1.ge

theorem LLFPExtChargeBasis_coe (N : ℕ) :
    ⇑(LLFPExtChargeBasis L ε hε N) = fun I : LLFPB4_B5_AdmissibleLabels N => LLFPB5_G_psi L ε hε I :=
  HilbertBasis.coe_mk _ _

/-- `Qhat_(2j)(eps)` on the sector `Sym^N L²(T_L)`: the diagonal self-adjoint operator of the Bethe
basis with eigenvalue `sum_a k_a^(2j)`. -/
def LLFPExtChargeOp (N : ℕ) (j : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) N →ₗ.[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) N :=
  LLFPExtDiag (LLFPExtChargeBasis L ε hε N) (LLFPExtChargeEigenvalue L ε hε j)

theorem LLFPExtChargeEigenvalue_nonneg {N : ℕ} (j : ℕ) (I : LLFPB4_B5_AdmissibleLabels N) :
    0 ≤ LLFPExtChargeEigenvalue L ε hε j I :=
  Finset.sum_nonneg fun _ _ => (even_two_mul j).pow_nonneg _

theorem LLFPExtChargeEigenvalue_zero {N : ℕ} (I : LLFPB4_B5_AdmissibleLabels N) :
    LLFPExtChargeEigenvalue L ε hε 0 I = N := by
  simp [LLFPExtChargeEigenvalue]

theorem LLFPExtChargeEigenvalue_one {N : ℕ} (I : LLFPB4_B5_AdmissibleLabels N) :
    LLFPExtChargeEigenvalue L ε hε 1 I = ∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ 2 := by
  simp [LLFPExtChargeEigenvalue]

theorem LLFPExtChargeEigenvalue_vacuum (j : ℕ) (I : LLFPB4_B5_AdmissibleLabels 0) :
    LLFPExtChargeEigenvalue L ε hε j I = 0 := by
  simp [LLFPExtChargeEigenvalue]

/-- The Bethe vectors of all finite occupations in the Fock space: `(N, I) ↦ Psi_I` placed in the
`N`-particle summand of `lp (Sym^N L²(T_L)) 2`. -/
def LLFPExtChargeFockVec (i : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N) :
    FockSpace (volume : Measure (AddCircle L)) :=
  lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 i.1
    (LLFPB5_G_psi L ε hε i.2)

/-- The direct sum of the sector Bethe bases is a Hilbert basis of the Fock space (accepted E5 assembly
`LLFPB4_B5_directSumBasis`). -/
def LLFPExtChargeFockBasis :
    HilbertBasis (Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N) ℂ
      (FockSpace (volume : Measure (AddCircle L))) :=
  LLFPB4_B5_directSumBasis (volume : Measure (AddCircle L))
    (fun N => LLFPExtChargeBasis L ε hε N)

theorem LLFPExtChargeFockBasis_coe :
    ⇑(LLFPExtChargeFockBasis L ε hε) = LLFPExtChargeFockVec L ε hε := by
  funext i
  obtain ⟨N, I⟩ := i
  unfold LLFPExtChargeFockBasis
  rw [LLFPB4_B5_directSumBasis_apply]
  unfold LLFPExtChargeFockVec
  rw [LLFPExtChargeBasis_coe]

/-- `Qhat_(2j)(eps)` on the Fock space: the diagonal self-adjoint operator of the Fock Bethe basis with
eigenvalue `sum_a k_a^(2j)` on `(N, I)` (`0` on the vacuum). -/
def LLFPExtChargeFockOp (j : ℕ) :
    FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ] FockSpace (volume : Measure (AddCircle L)) :=
  LLFPExtDiag (LLFPExtChargeFockBasis L ε hε) (fun i => LLFPExtChargeEigenvalue L ε hε j i.2)

/-- Particle number on the sector (aux): every vector is in the domain of `Qhat_0`. -/
theorem LLFPExtCharge_aux_number_domain (N : ℕ) (ψ : SymmetricSector (volume : Measure (AddCircle L)) N) :
    ψ ∈ (LLFPExtChargeOp L ε hε N 0).domain :=
  LLFPExtDiag_const_domain (LLFPExtChargeBasis L ε hε N) (LLFPExtChargeEigenvalue L ε hε 0)
    (N : ℝ) (fun I => LLFPExtChargeEigenvalue_zero L ε hε I) ψ

theorem LLFPExtCharge_aux_number_apply (N : ℕ) (u : (LLFPExtChargeOp L ε hε N 0).domain) :
    LLFPExtChargeOp L ε hε N 0 u = (N : ℂ) • (u : SymmetricSector (volume : Measure (AddCircle L)) N) := by
  have h := LLFPExtDiag_const_apply (LLFPExtChargeBasis L ε hε N) (LLFPExtChargeEigenvalue L ε hε 0)
    (N : ℝ) (fun I => LLFPExtChargeEigenvalue_zero L ε hε I) u
  rw [Complex.ofReal_natCast] at h
  exact h

/-- The Fock Bethe basis coefficient of `psi` at `(N, I)` is the sector coefficient of its `N`-th component. -/
theorem LLFPExtCharge_aux_fock_coeff (i : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N)
    (ψ : FockSpace (volume : Measure (AddCircle L))) :
    ⟪LLFPExtChargeFockVec L ε hε i, ψ⟫_ℂ = ⟪LLFPB5_G_psi L ε hε i.2, ψ i.1⟫_ℂ := by
  unfold LLFPExtChargeFockVec
  rw [lp.inner_single_left]

theorem LLFPExtCharge_aux_fockbasis_coeff (i : Σ N : ℕ, LLFPB4_B5_AdmissibleLabels N)
    (ψ : FockSpace (volume : Measure (AddCircle L))) :
    ⟪LLFPExtChargeFockBasis L ε hε i, ψ⟫_ℂ = ⟪LLFPB5_G_psi L ε hε i.2, ψ i.1⟫_ℂ :=
  (congrArg (fun v => ⟪v, ψ⟫_ℂ) (congrFun (LLFPExtChargeFockBasis_coe L ε hε) i)).trans
    (LLFPExtCharge_aux_fock_coeff L ε hε i ψ)

/-- Fock number operator: componentwise multiplication by `n`. -/
theorem LLFPExtCharge_aux_fock_number_apply (u : (LLFPExtChargeFockOp L ε hε 0).domain) (n : ℕ) :
    (LLFPExtChargeFockOp L ε hε 0 u) n =
      (n : ℂ) • (u : FockSpace (volume : Measure (AddCircle L))) n := by
  apply LiebLiniger.FixedPeriod.A009.basis_ext (LLFPExtChargeBasis L ε hε n)
  intro I
  have h := LLFPExtDiag_coeff (LLFPExtChargeFockBasis L ε hε)
    (fun i => LLFPExtChargeEigenvalue L ε hε 0 i.2) u ⟨n, I⟩
  have h1 : ⟪LLFPB5_G_psi L ε hε I, (LLFPExtChargeFockOp L ε hε 0 u) n⟫_ℂ =
      ((n : ℝ) : ℂ) * ⟪LLFPB5_G_psi L ε hε I, (u : FockSpace (volume : Measure (AddCircle L))) n⟫_ℂ :=
    ((LLFPExtCharge_aux_fockbasis_coeff L ε hε ⟨n, I⟩ _).symm.trans h).trans
      (congrArg₂ (· * ·) (by rw [LLFPExtChargeEigenvalue_zero]) 
        (LLFPExtCharge_aux_fockbasis_coeff L ε hε ⟨n, I⟩ _))
  rw [Complex.ofReal_natCast] at h1
  have e := congrFun (LLFPExtChargeBasis_coe L ε hε n) I
  refine (congrArg (fun v => ⟪v, (LLFPExtChargeFockOp L ε hε 0 u) n⟫_ℂ) e).trans
    (h1.trans ((LLFPExtDiag_inner_smul _ _ _).symm.trans
      (congrArg (fun v => ⟪v, (n : ℂ) • (u : FockSpace (volume : Measure (AddCircle L))) n⟫_ℂ) e.symm)))

end Bethe

/-! ### The export -/

/-- **LLFP-EXT-CHARGES.**  On the same periodic Bethe basis `Psi_I = LLFPB5_G_psi` (`I` an admissible
label of `N` particles; orthonormal and complete by `llfp_ext_bethe`), with `k(I)` its unique ordered real
roots, for every `j >= 0`, the diagonal self-adjoint spectral charge `Qhat_(2j)` with eigenvalue
`sum_a k(I)_a^(2j)` on `Psi_I`:

* sector level (`Sym^N L²(T_L)`, every `j`): self-adjoint, closed, nonnegative (real nonnegative quadratic
  form), domain exactly `{psi | sum_I q_j(I)^2 |<Psi_I, psi>|^2 < infinity}`, every `Psi_I` is in the domain
  with eigenvalue `sum_a k_a^(2j)`, and it is the only self-adjoint operator with these eigenvectors;
* `Qhat_0` is the number operator: domain everything, acts as multiplication by `N` (so `0` for `N = 0`);
* `Qhat_2 = hamOpN L N eps` as linear partial maps (same domain, same action);
* Fock level (index `Sigma N, AdmissibleLabels N`, vectors `lp.single N Psi_I`, every `j`): the same
  list; `Qhat_0` has domain `{psi | sum_N N² ‖psi_N‖² < infinity}` and acts by `(Qhat_0 psi)_N = N psi_N`
  (the particle-number operator of the Fock space); on the vacuum sector every `Qhat_(2j)` has
  eigenvalue `0`.
No hypothesis beyond `L > 0`, `eps > 0`, `N`. -/
theorem llfp_ext_charges (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    (∀ j : ℕ,
      IsSelfAdjoint (LLFPExtChargeOp L ε hε N j) ∧
      (LLFPExtChargeOp L ε hε N j).IsClosed ∧
      (∀ u : (LLFPExtChargeOp L ε hε N j).domain,
        0 ≤ (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
          LLFPExtChargeOp L ε hε N j u⟫_ℂ).re ∧
        (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
          LLFPExtChargeOp L ε hε N j u⟫_ℂ).im = 0) ∧
      (∀ ψ : SymmetricSector (volume : Measure (AddCircle L)) N,
        ψ ∈ (LLFPExtChargeOp L ε hε N j).domain ↔
          Summable (fun I : LLFPB4_B5_AdmissibleLabels N =>
            (∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ (2 * j)) ^ 2 *
              ‖⟪LLFPB5_G_psi L ε hε I, ψ⟫_ℂ‖ ^ 2)) ∧
      (∀ I : LLFPB4_B5_AdmissibleLabels N,
        ∃ h : LLFPB5_G_psi L ε hε I ∈ (LLFPExtChargeOp L ε hε N j).domain,
          LLFPExtChargeOp L ε hε N j ⟨LLFPB5_G_psi L ε hε I, h⟩ =
            ((∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ (2 * j) : ℝ) : ℂ) •
              LLFPB5_G_psi L ε hε I) ∧
      (∀ T : SymmetricSector (volume : Measure (AddCircle L)) N →ₗ.[ℂ]
          SymmetricSector (volume : Measure (AddCircle L)) N,
        IsSelfAdjoint T →
        (∀ I : LLFPB4_B5_AdmissibleLabels N,
          ∃ h : LLFPB5_G_psi L ε hε I ∈ T.domain,
            T ⟨LLFPB5_G_psi L ε hε I, h⟩ =
              ((∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ (2 * j) : ℝ) : ℂ) •
                LLFPB5_G_psi L ε hε I) →
        T = LLFPExtChargeOp L ε hε N j)) ∧
    ((LLFPExtChargeOp L ε hε N 0).domain = ⊤ ∧
      ∀ u : (LLFPExtChargeOp L ε hε N 0).domain,
        LLFPExtChargeOp L ε hε N 0 u =
          (N : ℂ) • (u : SymmetricSector (volume : Measure (AddCircle L)) N)) ∧
    LLFPExtChargeOp L ε hε N 1 = HamN.hamOpN L N ε hε.le ∧
    (∀ j : ℕ,
      IsSelfAdjoint (LLFPExtChargeFockOp L ε hε j) ∧
      (LLFPExtChargeFockOp L ε hε j).IsClosed ∧
      (∀ u : (LLFPExtChargeFockOp L ε hε j).domain,
        0 ≤ (⟪(u : FockSpace (volume : Measure (AddCircle L))),
          LLFPExtChargeFockOp L ε hε j u⟫_ℂ).re ∧
        (⟪(u : FockSpace (volume : Measure (AddCircle L))),
          LLFPExtChargeFockOp L ε hε j u⟫_ℂ).im = 0) ∧
      (∀ ψ : FockSpace (volume : Measure (AddCircle L)),
        ψ ∈ (LLFPExtChargeFockOp L ε hε j).domain ↔
          Summable (fun i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M =>
            (∑ a, (LLFPB5_G_canonicalRoots L ε hε i.2 a) ^ (2 * j)) ^ 2 *
              ‖⟪lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), ψ⟫_ℂ‖ ^ 2)) ∧
      (∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
        ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
              2 i.1 (LLFPB5_G_psi L ε hε i.2) ∈ (LLFPExtChargeFockOp L ε hε j).domain,
          LLFPExtChargeFockOp L ε hε j
              ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), h⟩ =
            ((∑ a, (LLFPB5_G_canonicalRoots L ε hε i.2 a) ^ (2 * j) : ℝ) : ℂ) •
              lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2)) ∧
      (∀ T : FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
          FockSpace (volume : Measure (AddCircle L)),
        IsSelfAdjoint T →
        (∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
          ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2) ∈ T.domain,
            T ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), h⟩ =
              ((∑ a, (LLFPB5_G_canonicalRoots L ε hε i.2 a) ^ (2 * j) : ℝ) : ℂ) •
                lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                  2 i.1 (LLFPB5_G_psi L ε hε i.2)) →
        T = LLFPExtChargeFockOp L ε hε j) ∧
      (∀ I : LLFPB4_B5_AdmissibleLabels 0,
        ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
              2 0 (LLFPB5_G_psi L ε hε I) ∈ (LLFPExtChargeFockOp L ε hε j).domain,
          LLFPExtChargeFockOp L ε hε j
              ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 0 (LLFPB5_G_psi L ε hε I), h⟩ = 0)) ∧
    ((∀ ψ : FockSpace (volume : Measure (AddCircle L)),
        ψ ∈ (LLFPExtChargeFockOp L ε hε 0).domain ↔
          Summable (fun n : ℕ => (n : ℝ) ^ 2 * ‖ψ n‖ ^ 2)) ∧
      ∀ (u : (LLFPExtChargeFockOp L ε hε 0).domain) (n : ℕ),
        (LLFPExtChargeFockOp L ε hε 0 u) n = (n : ℂ) • (u : FockSpace (volume : Measure (AddCircle L))) n) := by
  have hbasis := LLFPExtChargeBasis_coe L ε hε N
  have hbfock := LLFPExtChargeFockBasis_coe L ε hε
  have hfib : ∀ (n : ℕ) (x : SymmetricSector (volume : Measure (AddCircle L)) n),
      HasSum (fun I : LLFPB4_B5_AdmissibleLabels n => ‖⟪LLFPB5_G_psi L ε hε I, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
    intro n x
    have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num)
      ((LLFPExtChargeBasis L ε hε n).repr x)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, HilbertBasis.repr_apply_apply,
      LinearIsometryEquiv.norm_map, LLFPExtChargeBasis_coe] using h
  refine ⟨fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_,
    fun j => ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact LLFPExtDiag_isSelfAdjoint _ _
  · exact LLFPExtDiag_isClosed _ _
  · exact fun u => LLFPExtDiag_nonneg (LLFPExtChargeBasis L ε hε N)
      (LLFPExtChargeEigenvalue L ε hε j) (fun I => LLFPExtChargeEigenvalue_nonneg L ε hε j I) u
  · exact fun ψ => LLFPExtDiag_mem_domain_iff_of_eq (LLFPExtChargeBasis L ε hε N)
      (LLFPExtChargeEigenvalue L ε hε j) _ hbasis ψ
  · exact fun I => LLFPExtDiag_eigen_of_eq (LLFPExtChargeBasis L ε hε N)
      (LLFPExtChargeEigenvalue L ε hε j) _ hbasis I
  · exact fun T hT hb => LLFPExtDiag_unique_of_eq (LLFPExtChargeBasis L ε hε N)
      (LLFPExtChargeEigenvalue L ε hε j) _ hbasis T hT hb
  · exact Submodule.eq_top_iff'.mpr (LLFPExtCharge_aux_number_domain L ε hε N)
  · exact LLFPExtCharge_aux_number_apply L ε hε N
  · refine (LLFPExtDiag_unique_of_eq _ _ _ hbasis (HamN.hamOpN L N ε hε.le)
      (HamN.hamOpN_isSelfAdjoint ε hε.le) fun I => ?_).symm
    obtain ⟨hdom, hh⟩ := ((llfp_ext_bethe L ε hε N).2.2.1 I).2.2.2.2.2
    refine ⟨hdom, hh.trans ?_⟩
    rw [LLFPExtChargeEigenvalue_one]
  · exact LLFPExtDiag_isSelfAdjoint (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2)
  · exact LLFPExtDiag_isClosed (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2)
  · exact fun u => LLFPExtDiag_nonneg (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2)
      (fun i => LLFPExtChargeEigenvalue_nonneg L ε hε j i.2) u
  · exact fun ψ => LLFPExtDiag_mem_domain_iff_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) _ hbfock ψ
  · exact fun i => LLFPExtDiag_eigen_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) _ hbfock i
  · exact fun T hT hb => LLFPExtDiag_unique_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) _ hbfock T hT hb
  · intro I
    obtain ⟨h, he⟩ := LLFPExtDiag_eigen_of_eq _ _ _ hbfock (⟨0, I⟩ : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M)
    refine ⟨h, he.trans ?_⟩
    simp [LLFPExtChargeEigenvalue_vacuum]
  · intro ψ
    refine (LLFPExtDiag_mem_domain_iff_of_eq _ _ _ hbfock ψ).trans ?_
    have hf : ∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
        LLFPExtChargeEigenvalue L ε hε 0 i.2 ^ 2 * ‖⟪LLFPExtChargeFockVec L ε hε i, ψ⟫_ℂ‖ ^ 2 =
          (i.1 : ℝ) ^ 2 * ‖⟪LLFPB5_G_psi L ε hε i.2, ψ i.1⟫_ℂ‖ ^ 2 := fun i => by
      rw [LLFPExtCharge_aux_fock_coeff, LLFPExtChargeEigenvalue_zero]
    have hfib' : ∀ n : ℕ, HasSum (fun I : LLFPB4_B5_AdmissibleLabels n =>
        (n : ℝ) ^ 2 * ‖⟪LLFPB5_G_psi L ε hε I, ψ n⟫_ℂ‖ ^ 2) ((n : ℝ) ^ 2 * ‖ψ n‖ ^ 2) :=
      fun n => (hfib n (ψ n)).mul_left _
    show Summable (fun i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M =>
      LLFPExtChargeEigenvalue L ε hε 0 i.2 ^ 2 * ‖⟪LLFPExtChargeFockVec L ε hε i, ψ⟫_ℂ‖ ^ 2) ↔ _
    simp only [hf]
    rw [summable_sigma_of_nonneg (fun i => by positivity)]
    constructor
    · rintro ⟨-, h2⟩
      simpa only [fun n => (hfib' n).tsum_eq] using h2
    · intro h
      exact ⟨fun n => (hfib' n).summable, by simpa only [fun n => (hfib' n).tsum_eq] using h⟩
  · exact fun u n => LLFPExtCharge_aux_fock_number_apply L ε hε u n

end LiebLiniger.FixedPeriod.Quantum
