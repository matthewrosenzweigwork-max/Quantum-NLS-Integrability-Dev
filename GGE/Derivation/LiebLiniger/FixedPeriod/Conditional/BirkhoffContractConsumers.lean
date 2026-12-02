/-
PLAN-LEVEL statements for the first Birkhoff consumers (LLFP-F0-006, F0-007 and the derived action link); support-only, NOT proved here, NOT a
contract and NOT a provider hypothesis.  Only definitions and `Prop`-valued statements: no theorem about the
Birkhoff map is proved.  The period-`L` map is DEFINED from the unit-period `Phi` (source l.412 and the atomic
record `LLFP-F0-006`: `Phi_L(u)_n = L^(-1/2) Phi_1(L u(L .))_n`); it is never assumed.

`LLFPF0006ConditionalStatement` is the statement the F0-006 author should prove (see
`BirkhoffContract.CONSUMERS.md`); the F0-006 author may restate it.  It takes the whole shared contract; the
fields its proof really touches are `analytic`, `analytic_symm`, `mass`, `bracket_conj`, `bracket_zz`,
`fderiv_zero` (BK1-BK4), and NOT `sobolev` (BK5) nor `action` (BK6).
-/
import LiebLiniger.FixedPeriod.Conditional.BirkhoffContract
import LiebLiniger.FixedPeriod.Quantum.PeriodDiscriminantPoissonWhole
import LiebLiniger.FixedPeriod.Quantum.PeriodPhysicalRescalingSurjective
import LiebLiniger.FixedPeriod.Quantum.PeriodMonodromyRescalingWhole

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open NlsGge.SpectralFoundations
open scoped ComplexConjugate

/-- The period-`L` physical carrier `L^2(T_L; C)` (physical volume). -/
abbrev LLFPPeriodPhysicalL2 (L : ℝ) [Fact (0 < L)] : Type :=
  Lp ℂ 2 (volume : Measure (AddCircle L))

/-- The mass-normalized period-`L` Birkhoff map `Phi_L(u) = L^(-1/2) Phi_1(S_L u)`, `S_L u = L u(L .)`
(`periodPhysicalRescalingCLM`, the F0-021 object). -/
def LLFPBirkhoffPeriodMap (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (u : LLFPPeriodPhysicalL2 L) : LLFPBirkhoffCoordinates :=
  (((Real.sqrt L)⁻¹ : ℝ) : ℂ) • Φ (periodPhysicalRescalingCLM L u)

/-- The conclusion of `LLFP-F0-006` for a map `ΦL : L^2(T_L) → ell^2`: mass identity, real-analytic bijection
with real-analytic inverse, the canonical brackets for the physical bracket of the period-`L` volume, and
the derivative at zero equal to the reflected orthonormal Fourier coefficients (`periodReflectedFourier`,
F0-020). -/
structure LLFPPeriodBirkhoffNormalization (L : ℝ) [Fact (0 < L)]
    (ΦL : LLFPPeriodPhysicalL2 L → LLFPBirkhoffCoordinates) : Prop where
  mass : ∀ u : LLFPPeriodPhysicalL2 L, ‖ΦL u‖ = ‖u‖
  analytic : AnalyticOnNhd ℝ ΦL Set.univ
  exists_analytic_inverse : ∃ Ψ : LLFPBirkhoffCoordinates → LLFPPeriodPhysicalL2 L,
    Function.LeftInverse Ψ ΦL ∧ Function.RightInverse Ψ ΦL ∧ AnalyticOnNhd ℝ Ψ Set.univ
  bracket_conj : ∀ (u : LLFPPeriodPhysicalL2 L) (j k : ℤ),
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v : LLFPPeriodPhysicalL2 L => (ΦL v : ℤ → ℂ) j)
        (fun v : LLFPPeriodPhysicalL2 L => starRingEnd ℂ ((ΦL v : ℤ → ℂ) k)) u =
      if j = k then -Complex.I else 0
  bracket_zz : ∀ (u : LLFPPeriodPhysicalL2 L) (j k : ℤ),
    q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (fun v : LLFPPeriodPhysicalL2 L => (ΦL v : ℤ → ℂ) j)
        (fun v : LLFPPeriodPhysicalL2 L => (ΦL v : ℤ → ℂ) k) u = 0
  fderiv_zero : ∀ (h : LLFPPeriodPhysicalL2 L) (n : ℤ),
    (fderiv ℝ ΦL 0 h : ℤ → ℂ) n = periodReflectedFourier L h n

/-- **The conditional F0-006 statement** (to be proved by the F0-006 author; NOT proved here): every map
satisfying the shared unit-period contract has a period-`L` transport satisfying the period-`L`
normalization, for every `L > 0`. -/
def LLFPF0006ConditionalStatement (L : ℝ) [Fact (0 < L)] : Prop :=
  ∀ Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates, LLFPExtBirkhoffContract Φ →
    LLFPPeriodBirkhoffNormalization L (LLFPBirkhoffPeriodMap L Φ)

/-- The period-`L` gap action by the source's height formula (source l.409, `sp:eq:classicaltrace`):
`I_n^{(L)}(u) = (2L/pi) ∫_{g_n} v_u`, with the F0-005 objects `rescaledPeriodGap` and `rescaledPeriodHeight`.
Design decision DD1 of `BirkhoffContract.NOTES.md`: this, not `‖Phi_L(u)_n‖²`, is the period-`L` action. -/
def LLFPPeriodGapAction (L : ℝ) [Fact (0 < L)] (u : LLFPPeriodPhysicalL2 L) (n : ℤ) : ℝ :=
  (2 * L / Real.pi) * ∫ x in rescaledPeriodGap L u n, rescaledPeriodHeight L u x

/-- Plan statement for the first claim of `LLFP-F0-007`: `I_n(q) = L I_n(u)` for `q = L u(L .)`.  It mentions
no Birkhoff map; with DD1 it takes no contract hypothesis. -/
def LLFPF0007ActionScalingStatement (L : ℝ) [Fact (0 < L)] : Prop :=
  ∀ (u : LLFPPeriodPhysicalL2 L) (n : ℤ),
    actualGapActionAllE02_38 (periodRescaledPhysicalPotential L u) n = L * LLFPPeriodGapAction L u n

/-- Plan statement for the derived action link `K_L` (gap G1 of the notes): the period-`L` Birkhoff coordinates
square to the period-`L` actions.  Conditional on the contract (field `action` only) AND on F0-007. -/
def LLFPPeriodActionLinkStatement (L : ℝ) [Fact (0 < L)] : Prop :=
  ∀ Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates, LLFPExtBirkhoffContract Φ →
    LLFPF0007ActionScalingStatement L →
      ∀ (u : LLFPPeriodPhysicalL2 L) (n : ℤ),
        ‖(LLFPBirkhoffPeriodMap L Φ u : ℤ → ℂ) n‖ ^ 2 = LLFPPeriodGapAction L u n

end LiebLiniger.FixedPeriod.Conditional
