/-
Prop-valued provider contracts for LLFP-EXT-BETHE and LLFP-EXT-TRANSFER-EIGENVALUE (support-only,
not rooted, no node credit, no ledger credit).  Nothing here proves or discharges either provider node:
both stay OPEN.  Downstream results that take these contracts as hypotheses are CONDITIONAL.

Frozen source: `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex`
(SHA-256 25a48388...fd561); atomic records `LLFP-EXT-BETHE`, `LLFP-EXT-TRANSFER-EIGENVALUE`.

IDENTIFICATION OF "THE BETHE VECTOR" (the one design decision of this file).
The source (lines 83-97) says: for each finite occupation configuration `Psi_{eps,E}` denotes "a
normalized exact periodic Bethe vector with these roots", the roots solving the ordered Bethe equations
(`sp:eq:bethe`, lines 83-88).  We identify a Bethe vector with roots `k` with the CONCRETE coordinate Bethe
wave function: `LLFPB4_betheVec L eps k`, i.e. the chamber function
`chi_K(x) = sum_sigma sgn(sigma) prod_{a<b}(K(sigma b) - K(sigma a) - i eps) exp(i sum_a K(sigma a) x_a)`
(CONSULT-0014 conventions (14.1), increasing chamber, `h = i eps`) divided by its norm, transported to the
physical circle sector `SymmetricSector (volume : Measure (AddCircle L)) N` by
`circleIntervalSymmetricSectorEquiv`, up to a unimodular phase `c` (the source's `Psi` is only defined up to
phase).  This sector is literally the carrier on which `quantumTransferSector` acts, so the transfer operator
and the Bethe family use the SAME basis/space; no operator with assigned eigenvalues is involved.  This is
the batch-005 plan ("treat the explicit vectors betheVec(I) as THE periodic Bethe vectors").
The Hamiltonian clause is the only place where an operator `Hop` is a parameter (the base commit contains no
concrete `N`-particle Lieb-Liniger Hamiltonian; consumers must pass `EXT.HamN.hamOpN L N eps hε.le`, see the
docstring of `LLFPExtBetheHamiltonianContract`).

PROVIDER POLICY (revised after two independent reviews).  The only OPEN provider hypotheses are the clauses of
`LLFPExtBetheOpenContract` (`complete`, `hamiltonian`); a node whose statement needs only the Hamiltonian clause
takes `LLFPExtBetheHamiltonianContract` alone.  `roots_exist_unique`, `normalized`, `orthonormal_self` and
`orthogonal` of the source statement are theorems (`orthogonal` via E234 B4-0015-216); the transfer-eigenvalue statement is a theorem under the
identification above (`LLFPExtTransferEigenvalueStatement`), not a provider assumption.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part08
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09

noncomputable section
open MeasureTheory
open scoped LinearPMap
namespace LiebLiniger.FixedPeriod.Conditional

open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Spectral

/-- The physical carrier `Sym^N L^2(T_L)`: the very space on which `quantumTransferSector` acts. -/
abbrev LLFPCondSector (L : ℝ) [Fact (0 < L)] (N : ℕ) : Type :=
  SymmetricSector (volume : Measure (AddCircle L)) N

/-- Source label data (`sp:eq:bethe` and the sentence after it, source lines 83-90): `I_a` increasing by at
least one (strictly ordered Bethe integers), integers for odd `N` and half-integers for even `N`
(`BetheQuantumParity`: `I_a + (N+1)/2 ∈ ℤ`).  For `N = 0` both conditions are vacuous. -/
def LLFPBetheLabels {N : ℕ} (I : Fin N → ℝ) : Prop :=
  BetheQuantumParity I ∧ BetheAdjacentGaps I

/-- The ordered Bethe roots of the label set `I` (source lines 83-88, `sp:eq:bethe`):
`k_1 < ... < k_N` real and `L (k_a - p_a) = 2 sum_{b ≠ a} arctan(eps/(k_a - k_b))` with
`p_a = (2 pi / L)(I_a - a + (N+1)/2)` (`betheOccupationFrequency`, `betheResidual` is the difference of the
two sides).  Strict ordering is part of the solution. -/
def LLFPBetheRoots (L ε : ℝ) {N : ℕ} (I k : Fin N → ℝ) : Prop :=
  StrictMono k ∧ ∀ a, betheResidual L ε (betheOccupationFrequency L I) k a = 0

/-- The Bethe vector with roots `k`, IDENTIFIED as in the file docstring: a unimodular multiple of the
normalized coordinate wave function `LLFPB4_betheVec L eps k` on the physical circle sector. -/
def LLFPIsBetheVector (L : ℝ) [Fact (0 < L)] (ε : ℝ) {N : ℕ} (k : Fin N → ℝ)
    (ψ : LLFPCondSector L N) : Prop :=
  ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • LLFPB4_betheVec L ε (fun a => (k a : ℂ))

/-- The Bethe energy `sum_a k_a^2` (source line 92: `Q_{2j}` has eigenvalue `sum_a k_a^{2j}`, `j = 1`; also
the `H` eigenvalue of the atomic record). -/
def LLFPBetheEnergy {N : ℕ} (k : Fin N → ℝ) : ℝ := ∑ a, (k a) ^ 2

/-- The source transfer eigenvalue (`fld:eq:taueigen`, source lines 945-950):
`t(zeta) = exp(-i zeta L/2) prod_a (1 + i eps/(zeta - k_a)) + exp(i zeta L/2) prod_a (1 - i eps/(zeta - k_a))`.
The `A` gauge is `exp(-i zeta L/2)`, the `D` gauge `exp(+i zeta L/2)`; an empty product is `1`. -/
def LLFPTransferEigenvalue (L ε : ℝ) {N : ℕ} (k : Fin N → ℝ) (ζ : ℂ) : ℂ :=
  Complex.exp (-(Complex.I * ζ * (L : ℂ) / 2)) *
      ∏ a, (1 + Complex.I * (ε : ℂ) / (ζ - (k a : ℂ))) +
    Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
      ∏ a, (1 - Complex.I * (ε : ℂ) / (ζ - (k a : ℂ)))

/-- **EXT-BETHE, the full source-level basis statement** (source lines 83-97; atomic record `LLFP-EXT-BETHE`,
locator 85-100), for one fixed `L > 0`, `eps > 0`, `N >= 0`, WITHOUT the Hamiltonian clause.
This is the faithful STATEMENT, NOT an assumable hypothesis: four of its five fields are theorems for every
`N` and `eps > 0` (see `ProviderContractsNonVacuity.lean`) and only `complete` is open.  Consumers must not take
this structure (or `LLFPExtBetheContract`) as a hypothesis; they assume the open clauses they actually use
(`LLFPExtBetheHamiltonianContract`, `LLFPExtBetheOpenContract`), and this statement is recovered by
`LLFPExtBetheContract_of_open`.  Fields:
* `roots_exist_unique` (source lines 83-88: "the exact ordered Bethe roots", indexed by the strictly ordered
  label set `I`): each admissible `I` has exactly one strictly ordered real solution `k` of the arctangent
  Bethe equations.  PROVED for all `N`, `eps > 0` by `LLFPExtBethe_roots_exist_unique`, from
  `LiebLiniger.FixedPeriod.Spectral.auxiliary_bethe_exists_unique` (`Spectral/BetheMinimizer.lean`; the Yang-Yang
  minimizer, source line 303) and `Monotone (betheOccupationFrequency L I)` from `BetheAdjacentGaps I`;
* `normalized` (atomic record: "normalized ... eigenvectors"): `‖betheVec‖ = 1`.  PROVED
  (`LLFPExtBethe_normalized`);
* `orthonormal_self` (atomic record: "orthonormal basis"): `<betheVec I, betheVec I> = 1`; `k` is determined by
  `I` by `roots_exist_unique`.  PROVED (`LLFPExtBethe_orthonormal_self`), a consequence of the two previous
  fields;
* `orthogonal` (atomic record: "orthonormal basis"): `<betheVec I, betheVec J> = 0` for `I ≠ J`.  PROVED
  (`LLFPExtBethe_orthogonal`, via E234 `LLFPB4_B5_betheVec_orthogonal_labels`, B4-0015-216);
* `complete` (atomic record: "form an orthonormal basis of Sym^N L2(T_L)", "the vacuum is the unique N=0
  vector"): the closed linear span of the Bethe vectors is the whole sector.  For `N = 0` this says that
  the vacuum vector spans the one-dimensional `Sym^0 = ℂ`.  OPEN for `N >= 1`. -/
structure LLFPExtBetheBasisContract (L : ℝ) [Fact (0 < L)] (ε : ℝ) (N : ℕ) : Prop where
  roots_exist_unique : ∀ I : Fin N → ℝ, LLFPBetheLabels I → ∃! k : Fin N → ℝ, LLFPBetheRoots L ε I k
  normalized : ∀ (I k : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheRoots L ε I k →
    ‖LLFPB4_betheVec L ε (fun a => (k a : ℂ))‖ = 1
  orthonormal_self : ∀ (I k l : Fin N → ℝ), LLFPBetheLabels I →
    LLFPBetheRoots L ε I k → LLFPBetheRoots L ε I l →
    inner ℂ (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) (LLFPB4_betheVec L ε (fun a => (l a : ℂ))) = 1
  orthogonal : ∀ (I J k l : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheLabels J → I ≠ J →
    LLFPBetheRoots L ε I k → LLFPBetheRoots L ε J l →
    inner ℂ (LLFPB4_betheVec L ε (fun a => (k a : ℂ))) (LLFPB4_betheVec L ε (fun a => (l a : ℂ))) = 0
  complete : (Submodule.span ℂ {v : LLFPCondSector L N | ∃ I k : Fin N → ℝ, LLFPBetheLabels I ∧
    LLFPBetheRoots L ε I k ∧ v = LLFPB4_betheVec L ε (fun a => (k a : ℂ))}).topologicalClosure = ⊤

/-- **EXT-BETHE, Hamiltonian clause** (source lines 83-97 and the atomic record: "`H_{eps,L}` has eigenvalue
`sum_a k_a^2`"; `eq:hamiltonian`, source lines 89-91): every Bethe vector lies in the domain of the Hamiltonian
`Hop` of the sector and `Hop betheVec = (sum_a k_a^2) betheVec`.  OPEN (batch-005 completion map E1).

`Hop` is a PARAMETER: the base commit of this branch contains no concrete `N`-particle Lieb-Liniger operator.
MANDATORY INSTANTIATION: every consumer must pass the Kato operator
`LiebLiniger.FixedPeriod.EXT.HamN.hamOpN L N eps hε.le` (`hamOpN L N ε (hε : 0 ≤ ε)`, file
`LiebLiniger/FixedPeriod/Atomic/EXT/LLFP_EXT_BetheHamN.lean`, branch `origin/support/llfp-lean-snapshots-20261031`;
form `sum_a ‖∂_a u‖^2 + 2 eps sum_{a<b} ∫ |u|_{x_a=x_b}|^2`, i.e. `H = -sum ∂^2 + 2 eps sum_{a<b} δ(x_a - x_b)`).
Type fit (independent reviewer probe, compiled on that branch, exit 0): `hamOpN L N ε _ : SymSec L N →ₗ.[ℂ] SymSec L N`
has exactly the type `LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N`, both `SymSec` and `LLFPCondSector` being
abbreviations of `SymmetricSector (volume : Measure (AddCircle L)) N`.  That module is NOT in the base of this
branch, so no import and no compile-checked instantiation lemma is provided here.  With an arbitrary `Hop` the
clause constrains only that `Hop`; nothing ties it to the Lieb-Liniger Hamiltonian unless the consumer passes
`hamOpN`. -/
structure LLFPExtBetheHamiltonianContract (L : ℝ) [Fact (0 < L)] (ε : ℝ) (N : ℕ)
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N) : Prop where
  eigen : ∀ (I k : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheRoots L ε I k →
    ∃ hdom : LLFPB4_betheVec L ε (fun a => (k a : ℂ)) ∈ Hop.domain,
      Hop ⟨LLFPB4_betheVec L ε (fun a => (k a : ℂ)), hdom⟩ =
        ((LLFPBetheEnergy k : ℝ) : ℂ) • LLFPB4_betheVec L ε (fun a => (k a : ℂ))

/-- **LLFP-EXT-BETHE, the OPEN contract**: the provider hypothesis for downstream nodes that really use
`complete`.  It consists of exactly the two source clauses that are not theorems of the repo for `N >= 1`:
* `complete` (E5): the closed linear span of the Bethe vectors is the whole sector `Sym^N L^2(T_L)`;
* `hamiltonian` (E1): they are eigenvectors of `Hop` with eigenvalue `sum_a k_a^2`.
The remaining fields of the source statement (`roots_exist_unique`, `normalized`, `orthonormal_self`,
`orthogonal` (E3 is proved, E234)) are theorems for every `N` and `eps > 0`, and the full statement is
recovered by `LLFPExtBetheContract_of_open`.  A node that uses only the Hamiltonian clause must take
`LLFPExtBetheHamiltonianContract` instead of this structure.  Every consumer assumes `0 < eps`.
`Hop` must be instantiated by `EXT.HamN.hamOpN L N eps hε.le`; see `LLFPExtBetheHamiltonianContract`.
For `N = 0` the contract is satisfiable and true (`LLFPExtBetheOpenContract_zero`). -/
structure LLFPExtBetheOpenContract (L : ℝ) [Fact (0 < L)] (ε : ℝ) (N : ℕ)
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N) : Prop where
  complete : (Submodule.span ℂ {v : LLFPCondSector L N | ∃ I k : Fin N → ℝ, LLFPBetheLabels I ∧
    LLFPBetheRoots L ε I k ∧ v = LLFPB4_betheVec L ε (fun a => (k a : ℂ))}).topologicalClosure = ⊤
  hamiltonian : LLFPExtBetheHamiltonianContract L ε N Hop

/-- **LLFP-EXT-BETHE, the full source-level STATEMENT**: the basis part and the Hamiltonian part over `Hop`.
Not an assumable hypothesis (it contains theorem fields): it is recovered from the open contract by
`LLFPExtBetheContract_of_open`. -/
structure LLFPExtBetheContract (L : ℝ) [Fact (0 < L)] (ε : ℝ) (N : ℕ)
    (Hop : LLFPCondSector L N →ₗ.[ℂ] LLFPCondSector L N) : Prop where
  basis : LLFPExtBetheBasisContract L ε N
  hamiltonian : LLFPExtBetheHamiltonianContract L ε N Hop

/-- **LLFP-EXT-TRANSFER-EIGENVALUE, the statement** (source lines 944-957, `fld:eq:taueigen`; atomic record
`LLFP-EXT-TRANSFER-EIGENVALUE`) for fixed `L > 0`, `eps > 0`, `N`, over the same physical sector and the
literal transfer operator `quantumTransferSector L eps zeta N`.
THIS IS A THEOREM, NOT A PROVIDER ASSUMPTION: under the file's identification of Bethe vectors with
`c • LLFPB4_betheVec` (`LLFPIsBetheVector`, see the file docstring) it is proved for every `L > 0`, `eps > 0`,
`N` by `LLFPExtTransferEigenvalue_theorem` (`ProviderContractsNonVacuity.lean`).  The structure exists only as
the statement of that theorem; no downstream result should take it as a hypothesis.
* `bethe_equation`: the roots of the Bethe vector solve
  `exp(i k_l L) = prod_{j ≠ l} (k_l - k_j + i eps)/(k_l - k_j - i eps)`;
* `eigen`: for every normalized Bethe vector `ψ` with real roots `k` (`LLFPIsBetheVector`) and every nonreal
  `zeta`, `quantumTransferSector L eps zeta N ψ = t(zeta) ψ` with `t = LLFPTransferEigenvalue`.
The open content of the source (that this explicit vector is the Hamiltonian Bethe vector of the common family)
is NOT in this statement; it is the `hamiltonian`/`complete` fields of `LLFPExtBetheOpenContract`. -/
structure LLFPExtTransferEigenvalueStatement (L : ℝ) [Fact (0 < L)] (ε : ℝ) (N : ℕ) : Prop where
  bethe_equation : ∀ (I k : Fin N → ℝ), LLFPBetheLabels I → LLFPBetheRoots L ε I k →
    ∀ j : Fin N, Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
          ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))
  eigen : ∀ (I k : Fin N → ℝ) (ψ : LLFPCondSector L N), LLFPBetheLabels I →
    LLFPBetheRoots L ε I k → LLFPIsBetheVector L ε k ψ →
    ∀ ζ : ℂ, ζ.im ≠ 0 →
      quantumTransferSector L ε ζ N ψ = LLFPTransferEigenvalue L ε k ζ • ψ

end LiebLiniger.FixedPeriod.Conditional
