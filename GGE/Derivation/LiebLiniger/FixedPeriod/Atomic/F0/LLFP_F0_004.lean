import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_008

/-!
LLFP-F0-004 (exact candidate). *The complete quantum exponent `K` and its positive coefficient lower
bounds `K ≥ ε β_j Qhat_(2j)`.*

Source statement: for `W` entire in the frozen class and a finite root list, `λ(n) = ε ∑ₐ W(k_a)` is finite
and nonnegative; `K` is its diagonal self-adjoint realization with vacuum value `0`; for every `j`,
`K ≥ ε β_j Qhat_(2j)` as quadratic forms in the common basis.

Reading (no provider or contract hypotheses; the only inputs are `L > 0`, `ε > 0`, and the frozen coefficient
class `CoefficientBounds c`, i.e. `0 < c₋ ≤ c j ≤ c₊`):

* `W = NlsGge.weight c`, `W(r) = ∑ⱼ β_j r^(2j)`, `β_j = coefficient c j = c j / (j!)^4`.
  "Entire": `complexWeight c` is a differentiable `ℂ → ℂ` function restricting to `W` on `ℝ`.
* "Finite root list": any `k : Fin n → ℝ` (generic statement), and in particular the roots
  `k(I) = LLFPB5_G_canonicalRoots` of every admissible label `I` of the accepted Bethe family, at every particle
  number `N` including the vacuum `N = 0`.
* `K` is **the same object as in LLFP-A-008**: `A008.sectorK` (sector `Sym^N L²`) and `A008.fockK` (Fock space),
  the accepted diagonal self-adjoint operator `LLFPExtDiag` of the common Bethe Hilbert basis with eigenvalue
  `A008.kEigenvalue = ε ∑ₐ W(k_a(I))` (empty sum `= 0` on the vacuum).
* `Qhat_(2j)` is the accepted `LLFPExtChargeOp` / `LLFPExtChargeFockOp` (`LLFP_EXT_CHARGES`), eigenvalue
  `∑ₐ k_a^(2j)` on the same basis.
* "`K ≥ ε β_j Qhat_(2j)` as quadratic forms in the common basis" is proved in two accompanying forms.
  (i) `DiagFormLE`: for every vector `ψ` with `∑ᵢ |λ_i| |⟨b_i,ψ⟩|² < ∞` (the form domain of `K`), also
  `∑ᵢ |ε β_j q_j(i)| |⟨b_i,ψ⟩|² < ∞` (form domain of `Qhat_(2j)`) and
  `∑ᵢ ε β_j q_j(i) |⟨b_i,ψ⟩|² ≤ ∑ᵢ λ_i |⟨b_i,ψ⟩|²`.
  (ii) On operator domains: `D(K) ⊆ D(Qhat_(2j))` and `ε β_j Re⟨u, Qhat_(2j) u⟩ ≤ Re⟨u, K u⟩` for `u ∈ D(K)`;
  and, for a nonnegative diagonal operator, `Re⟨u, T u⟩` is exactly the diagonal form value
  (`diag_form_link`), so (i) and (ii) are the same inequality.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Real BigOperators LinearPMap lp
namespace LiebLiniger.FixedPeriod.F0004
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.EXT LiebLiniger.FixedPeriod.A008
  NlsGge NlsGge.Weights

/-! ### Generic diagonal quadratic forms of a Hilbert basis -/

section Generic
variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (b : HilbertBasis ι ℂ H)

/-- Form domain of the diagonal form with symbol `q`: `∑ᵢ |q i| |⟨bᵢ, ψ⟩|² < ∞`. -/
def DiagFormDom (q : ι → ℝ) : Set H := {ψ | Summable fun i => |q i| * ‖⟪b i, ψ⟫_ℂ‖ ^ 2}

/-- Value of the diagonal form with symbol `q`: `∑ᵢ q i |⟨bᵢ, ψ⟩|²`. -/
def DiagFormVal (q : ι → ℝ) (ψ : H) : ℝ := ∑' i, q i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2

/-- `p ≤ q` as diagonal quadratic forms in the basis `b`: the form domain of `q` lies in that of `p` and the
values compare. -/
def DiagFormLE (p q : ι → ℝ) : Prop :=
  ∀ ψ ∈ DiagFormDom b q, ψ ∈ DiagFormDom b p ∧ DiagFormVal b p ψ ≤ DiagFormVal b q ψ

/-- For symbols `0 ≤ p ≤ q`: `p ≤ q` as diagonal forms. -/
theorem diag_formLE (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hpq : ∀ i, p i ≤ q i) :
    DiagFormLE b p q := by
  have hq : ∀ i, 0 ≤ q i := fun i => (hp i).trans (hpq i)
  intro ψ hψ
  have hψ' : Summable fun i => |q i| * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := hψ
  have hsq : Summable fun i => q i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
    simpa only [abs_of_nonneg (hq _)] using hψ'
  have hs : Summable fun i => p i * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hp i) (sq_nonneg _))
      (fun i => mul_le_mul_of_nonneg_right (hpq i) (sq_nonneg _)) hsq
  refine ⟨?_, hs.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right (hpq i) (sq_nonneg _)) hsq⟩
  show Summable fun i => |p i| * ‖⟪b i, ψ⟫_ℂ‖ ^ 2
  simpa only [abs_of_nonneg (hp _)] using hs

/-- Operator-domain comparison: if `0 ≤ p` and `s * p ≤ q` with `s > 0`, then `D(Diag q) ⊆ D(Diag p)` and
`s Re⟨u, Diag p u⟩ ≤ Re⟨u, Diag q u⟩` for `u ∈ D(Diag q)`. -/
theorem diag_scaled (s : ℝ) (hs : 0 < s) (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpq : ∀ i, s * p i ≤ q i) (u : (LLFPExtDiag b q).domain) :
    ∃ hu : (u : H) ∈ (LLFPExtDiag b p).domain,
      s * (⟪(u : H), LLFPExtDiag b p ⟨u, hu⟩⟫_ℂ).re ≤ (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).re := by
  have hu : (u : H) ∈ (LLFPExtDiag b p).domain := by
    have h1 := ((LLFPExtDiag_mem_domain_iff b q u).1 u.2).mul_left (s⁻¹ ^ 2)
    refine (LLFPExtDiag_mem_domain_iff b p u).2 ?_
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i => ?_) h1
    have hle : p i ≤ s⁻¹ * q i := by
      rw [le_inv_mul_iff₀ hs]; exact hpq i
    calc p i ^ 2 * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2
        ≤ (s⁻¹ * q i) ^ 2 * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hp i) hle 2) (sq_nonneg _)
      _ = s⁻¹ ^ 2 * (q i ^ 2 * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2) := by ring
  refine ⟨hu, ?_⟩
  exact hasSum_le (fun i => by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hpq i) (sq_nonneg _))
    ((LLFPExtDiag_quadraticForm b p ⟨u, hu⟩).mul_left s) (LLFPExtDiag_quadraticForm b q u)

/-- For a nonnegative symbol, the operator quadratic form `Re⟨u, T u⟩` on `D(T)` is the diagonal form
value, and `D(T)` lies in the form domain. -/
theorem diag_form_link (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i) (u : (LLFPExtDiag b q).domain) :
    (u : H) ∈ DiagFormDom b q ∧ DiagFormVal b q u = (⟪(u : H), LLFPExtDiag b q u⟫_ℂ).re := by
  have h := LLFPExtDiag_quadraticForm b q u
  refine ⟨?_, h.tsum_eq⟩
  have hs : Summable fun i => q i * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2 := h.summable
  show Summable fun i => |q i| * ‖⟪b i, (u : H)⟫_ℂ‖ ^ 2
  simpa only [abs_of_nonneg (hq _)] using hs

end Generic

/-! ### The weight: entire, finite, nonnegative, termwise lower bounds -/

section Weight
variable {c : ℕ → ℝ}

theorem weight_entire (hc : CoefficientBounds c) :
    Differentiable ℂ (complexWeight c) ∧ ∀ r : ℝ, complexWeight c (r : ℂ) = (weight c r : ℂ) :=
  ⟨fun w => (complexWeight_hasDerivAt hc.lower hc.upper c hc.lower_pos hc.lower_le hc.le_upper
      w).differentiableAt,
   fun r => complexWeight_ofReal hc.lower hc.upper c hc.lower_pos hc.lower_le hc.le_upper r⟩

theorem weight_summable (hc : CoefficientBounds c) (r : ℝ) : Summable (weightTerm c r) :=
  weightTerm_summable hc.lower hc.upper c hc.lower_pos hc.lower_le hc.le_upper r

theorem weight_hasSum (hc : CoefficientBounds c) (r : ℝ) :
    HasSum (fun j : ℕ => coefficient c j * r ^ (2 * j)) (weight c r) :=
  (weight_summable hc r).hasSum

theorem weight_nonneg_of_bounds (hc : CoefficientBounds c) (r : ℝ) : 0 ≤ weight c r :=
  tsum_nonneg fun j => weightTerm_nonneg hc.lower c hc.lower_pos hc.lower_le r j

theorem coefficient_term_le_weight (hc : CoefficientBounds c) (r : ℝ) (j : ℕ) :
    coefficient c j * r ^ (2 * j) ≤ weight c r :=
  (weight_summable hc r).le_tsum j
    (fun i _ => weightTerm_nonneg hc.lower c hc.lower_pos hc.lower_le r i)

theorem coefficient_nonneg_of_bounds (hc : CoefficientBounds c) (j : ℕ) : 0 ≤ coefficient c j :=
  (coefficient_pos hc.lower c hc.lower_pos hc.lower_le j).le

/-- Finite root lists: `λ = ε ∑ₐ W(k_a)` is a finite real number, nonnegative, and dominates
`ε β_j ∑ₐ k_a^(2j)` for every `j`. -/
theorem lambda_finite_list (hc : CoefficientBounds c) (ε : ℝ) (hε : 0 < ε) {n : ℕ} (k : Fin n → ℝ) :
    0 ≤ ε * ∑ a, weight c (k a) ∧
    ∀ j : ℕ, ε * coefficient c j * ∑ a, k a ^ (2 * j) ≤ ε * ∑ a, weight c (k a) := by
  refine ⟨mul_nonneg hε.le (Finset.sum_nonneg fun a _ => weight_nonneg_of_bounds hc _), fun j => ?_⟩
  rw [mul_assoc, Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun a _ => coefficient_term_le_weight hc (k a) j) hε.le

end Weight

/-! ### Bethe eigenvalue comparison -/

section Bethe
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ}

/-- Coefficientwise lower bound in the Bethe basis: `ε β_j q_j(I) ≤ λ(I)`. -/
theorem lowerSymbol_le (hc : CoefficientBounds c) (j : ℕ) {N : ℕ}
    (I : LLFPB4_B5_AdmissibleLabels N) :
    ε * coefficient c j * LLFPExtChargeEigenvalue L ε hε j I ≤ kEigenvalue L ε hε c I :=
  (lambda_finite_list hc ε hε (LLFPB5_G_canonicalRoots L ε hε I)).2 j

theorem lowerSymbol_nonneg (hc : CoefficientBounds c) (j : ℕ) {N : ℕ}
    (I : LLFPB4_B5_AdmissibleLabels N) :
    0 ≤ ε * coefficient c j * LLFPExtChargeEigenvalue L ε hε j I :=
  mul_nonneg (mul_nonneg hε.le (coefficient_nonneg_of_bounds hc j))
    (LLFPExtChargeEigenvalue_nonneg L ε hε j I)

theorem kEigenvalue_nonneg (hc : CoefficientBounds c) {N : ℕ} (I : LLFPB4_B5_AdmissibleLabels N) :
    0 ≤ kEigenvalue L ε hε c I :=
  (lambda_finite_list hc ε hε (LLFPB5_G_canonicalRoots L ε hε I)).1

end Bethe

end LiebLiniger.FixedPeriod.F0004

namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.F0004 LiebLiniger.FixedPeriod.A008 LiebLiniger.FixedPeriod.EXT NlsGge
  NlsGge.Weights

/-- **LLFP-F0-004.**  Fix `L > 0`, `ε > 0` and a frozen-class coefficient sequence `c` (`0 < c₋ ≤ c j ≤ c₊`),
`W = weight c`, `β_j = coefficient c j = c j / (j!)^4`.

1. `W` is entire: `complexWeight c` is differentiable on `ℂ` and equals `W` on `ℝ`.
2. For every real `r`, `W(r) = ∑ⱼ β_j r^(2j)` converges (finite), `W(r) ≥ 0`, and each term is `≤ W(r)`.
3. For every finite list `k : Fin n → ℝ`: `0 ≤ ε ∑ₐ W(k_a)` and `ε β_j ∑ₐ k_a^(2j) ≤ ε ∑ₐ W(k_a)` for all `j`.
4. For the roots `k(I)` of every admissible label of the common Bethe family, at every `N` (including the
   vacuum, where the value is `0`): `λ(I) = ε ∑ₐ W(k_a(I))` is `≥ 0` and `≥ ε β_j ∑ₐ k_a(I)^(2j)` (`j`
   arbitrary).
5. `K = fockK` (the A-008 object) is self-adjoint, has each Bethe vector `lp.single N Ψ_I` as an eigenvector
   with eigenvalue `λ(I)`, vacuum eigenvalue `0`, is the only self-adjoint operator with these eigenvectors, and
   has nonnegative real quadratic form on `D(K)`.
6. For every `j`: `ε β_j Qhat_(2j) ≤ K` as diagonal quadratic forms of the common Fock Bethe basis
   (`DiagFormLE`), and on operator domains `D(K) ⊆ D(Qhat_(2j))`, `ε β_j Re⟨u, Qhat_(2j) u⟩ ≤ Re⟨u, K u⟩`;
   `Re⟨u, K u⟩` and `Re⟨u, Qhat_(2j) u⟩` are the diagonal form values.
7. The same sector by sector: for every `N`, `sectorK` is self-adjoint, nonnegative, and (6) holds with
   `LLFPExtChargeOp N (2j)` and the sector Bethe basis `LLFPExtChargeBasis N`. -/
theorem llfp_f0_004 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    (Differentiable ℂ (complexWeight c) ∧ ∀ r : ℝ, complexWeight c (r : ℂ) = (weight c r : ℂ)) ∧
    (∀ r : ℝ, HasSum (fun j : ℕ => coefficient c j * r ^ (2 * j)) (weight c r) ∧ 0 ≤ weight c r ∧
      ∀ j : ℕ, coefficient c j * r ^ (2 * j) ≤ weight c r) ∧
    (∀ (n : ℕ) (k : Fin n → ℝ), 0 ≤ ε * ∑ a, weight c (k a) ∧
      ∀ j : ℕ, ε * coefficient c j * ∑ a, k a ^ (2 * j) ≤ ε * ∑ a, weight c (k a)) ∧
    (∀ (N : ℕ) (I : LLFPB4_B5_AdmissibleLabels N),
      0 ≤ ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε I a) ∧
      ∀ j : ℕ, ε * coefficient c j * ∑ a, (LLFPB5_G_canonicalRoots L ε hε I a) ^ (2 * j) ≤
        ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε I a)) ∧
    (IsSelfAdjoint (fockK L ε hε c) ∧
      (∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
        ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
              2 i.1 (LLFPB5_G_psi L ε hε i.2) ∈ (fockK L ε hε c).domain,
          fockK L ε hε c
              ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), h⟩ =
            ((ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a) : ℝ) : ℂ) •
              lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2)) ∧
      (∀ I : LLFPB4_B5_AdmissibleLabels 0,
        ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
              2 0 (LLFPB5_G_psi L ε hε I) ∈ (fockK L ε hε c).domain,
          fockK L ε hε c
              ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 0 (LLFPB5_G_psi L ε hε I), h⟩ = 0) ∧
      (∀ T : FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
          FockSpace (volume : Measure (AddCircle L)),
        IsSelfAdjoint T →
        (∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
          ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2) ∈ T.domain,
            T ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), h⟩ =
              ((ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a) : ℝ) : ℂ) •
                lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                  2 i.1 (LLFPB5_G_psi L ε hε i.2)) →
        T = fockK L ε hε c) ∧
      (∀ u : (fockK L ε hε c).domain,
        0 ≤ (⟪(u : FockSpace (volume : Measure (AddCircle L))), fockK L ε hε c u⟫_ℂ).re ∧
        (⟪(u : FockSpace (volume : Measure (AddCircle L))), fockK L ε hε c u⟫_ℂ).im = 0)) ∧
    (∀ j : ℕ,
      DiagFormLE (LLFPExtChargeFockBasis L ε hε)
        (fun i => ε * coefficient c j * LLFPExtChargeEigenvalue L ε hε j i.2)
        (fun i => kEigenvalue L ε hε c i.2) ∧
      (∀ u : (fockK L ε hε c).domain,
        ∃ hu : (u : FockSpace (volume : Measure (AddCircle L))) ∈
            (LLFPExtChargeFockOp L ε hε j).domain,
          ε * coefficient c j *
              (⟪(u : FockSpace (volume : Measure (AddCircle L))),
                LLFPExtChargeFockOp L ε hε j ⟨u, hu⟩⟫_ℂ).re ≤
            (⟪(u : FockSpace (volume : Measure (AddCircle L))), fockK L ε hε c u⟫_ℂ).re) ∧
      (∀ u : (fockK L ε hε c).domain,
        (u : FockSpace (volume : Measure (AddCircle L))) ∈
            DiagFormDom (LLFPExtChargeFockBasis L ε hε) (fun i => kEigenvalue L ε hε c i.2) ∧
          DiagFormVal (LLFPExtChargeFockBasis L ε hε) (fun i => kEigenvalue L ε hε c i.2) u =
            (⟪(u : FockSpace (volume : Measure (AddCircle L))), fockK L ε hε c u⟫_ℂ).re) ∧
      (∀ u : (LLFPExtChargeFockOp L ε hε j).domain,
        (u : FockSpace (volume : Measure (AddCircle L))) ∈
            DiagFormDom (LLFPExtChargeFockBasis L ε hε)
              (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) ∧
          DiagFormVal (LLFPExtChargeFockBasis L ε hε)
              (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) u =
            (⟪(u : FockSpace (volume : Measure (AddCircle L))),
              LLFPExtChargeFockOp L ε hε j u⟫_ℂ).re)) ∧
    (∀ N : ℕ,
      IsSelfAdjoint (sectorK L ε hε c N) ∧
      (∀ u : (sectorK L ε hε c N).domain,
        0 ≤ (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
          sectorK L ε hε c N u⟫_ℂ).re ∧
        (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
          sectorK L ε hε c N u⟫_ℂ).im = 0) ∧
      ∀ j : ℕ,
        DiagFormLE (LLFPExtChargeBasis L ε hε N)
          (fun I => ε * coefficient c j * LLFPExtChargeEigenvalue L ε hε j I)
          (kEigenvalue L ε hε c) ∧
        (∀ u : (sectorK L ε hε c N).domain,
          ∃ hu : (u : SymmetricSector (volume : Measure (AddCircle L)) N) ∈
              (LLFPExtChargeOp L ε hε N j).domain,
            ε * coefficient c j *
                (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
                  LLFPExtChargeOp L ε hε N j ⟨u, hu⟩⟫_ℂ).re ≤
              (⟪(u : SymmetricSector (volume : Measure (AddCircle L)) N),
                sectorK L ε hε c N u⟫_ℂ).re)) := by
  have hbfock := LLFPExtChargeFockBasis_coe L ε hε
  have hbsec := LLFPExtChargeBasis_coe L ε hε
  have hpos : ∀ j : ℕ, 0 < ε * coefficient c j := fun j =>
    mul_pos hε (coefficient_pos hc.lower c hc.lower_pos hc.lower_le j)
  have hkn : ∀ (M : ℕ) (I : LLFPB4_B5_AdmissibleLabels M), 0 ≤ kEigenvalue L ε hε c I :=
    fun M I => kEigenvalue_nonneg L ε hε hc I
  refine ⟨weight_entire hc,
    fun r => ⟨weight_hasSum hc r, weight_nonneg_of_bounds hc r, fun j => coefficient_term_le_weight hc r j⟩,
    fun n k => lambda_finite_list hc ε hε k,
    fun N I => lambda_finite_list hc ε hε (LLFPB5_G_canonicalRoots L ε hε I),
    ⟨?_, ?_, ?_, ?_, ?_⟩, fun j => ⟨?_, ?_, ?_, ?_⟩, fun N => ⟨?_, ?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact LLFPExtDiag_isSelfAdjoint _ _
  · intro i
    exact LLFPExtDiag_eigen_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock i
  · intro I
    obtain ⟨hd, he⟩ := LLFPExtDiag_eigen_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock (⟨0, I⟩ : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M)
    exact ⟨hd, he.trans (by simp [kEigenvalue_vacuum])⟩
  · intro T hT hb
    exact LLFPExtDiag_unique_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock T hT hb
  · intro u
    exact LLFPExtDiag_nonneg (LLFPExtChargeFockBasis L ε hε) (fun i => kEigenvalue L ε hε c i.2)
      (fun i => hkn _ i.2) u
  · exact diag_formLE (LLFPExtChargeFockBasis L ε hε) _ _
      (fun i => lowerSymbol_nonneg L ε hε hc j i.2) (fun i => lowerSymbol_le L ε hε hc j i.2)
  · intro u
    exact diag_scaled (LLFPExtChargeFockBasis L ε hε) _ (hpos j)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2) (fun i => kEigenvalue L ε hε c i.2)
      (fun i => LLFPExtChargeEigenvalue_nonneg L ε hε j i.2)
      (fun i => lowerSymbol_le L ε hε hc j i.2) u
  · intro u
    exact diag_form_link (LLFPExtChargeFockBasis L ε hε) (fun i => kEigenvalue L ε hε c i.2)
      (fun i => hkn _ i.2) u
  · intro u
    exact diag_form_link (LLFPExtChargeFockBasis L ε hε)
      (fun i => LLFPExtChargeEigenvalue L ε hε j i.2)
      (fun i => LLFPExtChargeEigenvalue_nonneg L ε hε j i.2) u
  · exact LLFPExtDiag_isSelfAdjoint _ _
  · intro u
    exact LLFPExtDiag_nonneg (LLFPExtChargeBasis L ε hε N) (kEigenvalue L ε hε c) (hkn N) u
  · exact diag_formLE (LLFPExtChargeBasis L ε hε N) _ _
      (fun I => lowerSymbol_nonneg L ε hε hc j I) (fun I => lowerSymbol_le L ε hε hc j I)
  · intro u
    exact diag_scaled (LLFPExtChargeBasis L ε hε N) _ (hpos j)
      (LLFPExtChargeEigenvalue L ε hε j) (kEigenvalue L ε hε c)
      (LLFPExtChargeEigenvalue_nonneg L ε hε j)
      (fun I => lowerSymbol_le L ε hε hc j I) u

end LiebLiniger.FixedPeriod.Quantum
end
