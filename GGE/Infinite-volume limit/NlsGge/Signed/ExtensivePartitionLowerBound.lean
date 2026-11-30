import NlsGge.Signed.ExtensivePartitionClauseSigned
import NlsGge.Signed.FP12PartitionBare
import NlsGge.Signed.FiniteGapLimitEnergy
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Signed.FiniteGapChart
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Sobolev.PhysicalProjection

/-! R47: FP-12 production file.  The definitions `FourierEnergySummable`, `fourierPartition`, `fourierRelNorm`,
`nonlinearRemainderV` and the statement body are byte-copied from the Terra-approved probe

Prop `ExtensiveReferencePartitionLowerStmt` (checked by `..._type_eq_approved`).  First branch: proved from clauses
(i)-(iii) and the bare partition pieces with `C := max C₁ C₂`.  Second branch: conditional only on the named Prop
`FP06ReferenceLimitClaim` (FP-04 prefix + FP-06 embeddings and relative-normalizer limit), which is the literal
text of those conclusions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace NlsGge.Signed.Periodic.CP7FP12Probe
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive

open NlsGge.Pilot (symmetricModes) in
/-- Domain witness: the complete charge series converges at every Fourier-plane field of `P_N`. -/
def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (N : ℕ) : Prop :=
  ∀ z : (symmetricModes N) → ℂ, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))

open NlsGge.Pilot (symmetricModes) in
/-- Fourier partition `∫ e^{-E_{S,L}(P_N)} ∏_{|n|≤N} d²z_n` (extended until finiteness is proved). -/
def fourierPartition (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (_hE : FourierEnergySummable β L N) : ℝ≥0∞ :=
  ∫⁻ z : (symmetricModes N) → ℂ, ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z)))))

open NlsGge.Pilot (symmetricModes) in
/-- Relative Fourier normalizer `Z^F_{S;S,L,N} = Z^F_{S,L,N}/∏_{|n|≤N}(π/S(2πn/L))`. -/
def fourierRelNorm (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) : ℝ :=
  (fourierPartition σ L N hE).toReal /
    ∏ n ∈ symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L))

/-- `V_{S,L}(P_N U) = ∑_j s_j R_{j,L}(P_N U)`, `R_{j,L} = Q_{2j,L} - ∫₀ᴸ |u^{(j)}|²` (DEF-SPECTRAL-REMAINDER),
for the finite Fourier field `P_N U = fourierPartial L N z` of the Gaussian coordinate sequence `z`
(`z ∼ fourierCoordinateLaw S L`, DEF-GAUSSIAN-WORD-SECTORS; only modes `|n| ≤ N` enter). -/
def nonlinearRemainderV (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (z : ℤ → ℂ) : ℝ :=
  ∑' j : ℕ, σ j * (periodCharge j L (fourierPartial L N z) -
    ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)

/-- `thm:FP-12`, exact approved type as a Prop. -/
def ExtensiveReferencePartitionLowerStmt (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η) : Prop :=
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
        ∀ (hSη : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r),
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
            ⟨fun ξ => lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le one_pos
              (factorialSymbol_one_le (b := b) (by linarith) ξ))) (hSη ξ)⟩
          IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) ∧
          -- (i) GENUINE nonnegative absolute energy: pointwise summable, Gaussian-integrable, with the
          -- spectral-sector bound `E ∑|s_j|Q_{2j}(P_N U) ≤ (B_S/η)(2N+1) + C L` (established first)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L ∧
          -- (ii) absolute quadratic part, expectation ≤ (B_S/η)(2N+1)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) ∧
          -- (iii) only now: the signed full energy and the sum of absolute remainders are integrable
          Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          Integrable (nonlinearRemainderV σ L N) (fourierCoordinateLaw (evenSeries σ) L) ∧
          |∫ z, nonlinearRemainderV σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L ∧
          ∃ hE : FourierEnergySummable σ L N,
            0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ ∧
            Real.exp (-(C * L)) ≤ fourierRelNorm σ L N hE) ∧
      (∀ (σ : ℕ → ℝ) (hσ : IsConvexReferenceWith p b σ B_S η),
        ∀ L : ℝ, 1 ≤ L → ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
          ⟨IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, hσ⟩⟩
        let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
          NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
        ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
          (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
          (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
          (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
          (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
            NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
          let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
            remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
          let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
          (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
                actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
              (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
              (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
            Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
          Integrable (fun z => Real.exp (-Rz z)) Γ ∧
          Real.exp (-(C * L)) ≤ Z ∧ Z ≤ 1)
/-- Named conditional (FP-04 rev3 prefix, FP-06 rev3 embeddings and relative-normalizer limit): the literal text of
those conclusions for the same `Γ ℓ Ψ`.  It is a hypothesis of the conditional theorem below, never an axiom. -/
def FP06ReferenceLimitClaim (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (_hL : 0 < L) (s : ℝ) (_hs1 : 1 / 2 < s)
    (_hs2 : s < 1 - 1 / p) : Prop :=
    letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
      ⟨IsConvexReference.evenSeries_pos (by linarith) hσ⟩
    let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
      NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
    ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
      (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
      (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
      IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
      (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
      (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
        NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
      let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
        remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
      let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      (∀ N : ℕ, ∃ e : ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s,
        ∀ z n, coeff (e z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) ∧
      (∀ (hE : ∀ N, FourierEnergySummable σ L N)
          (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
          (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
          (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ N z n, coeff (e N z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
        Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 Z))

/-- The approved FP-12 type, exactly. -/
theorem extensive_reference_partition_lower_type_eq_approved :
    (∀ (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η),
      ExtensiveReferencePartitionLowerStmt p b B_S η hp hb hB hη) =
    (∀ (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η),
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
        ∀ (hSη : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r),
        ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
          letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
            ⟨fun ξ => lt_of_lt_of_le (mul_pos hη (lt_of_lt_of_le one_pos
              (factorialSymbol_one_le (b := b) (by linarith) ξ))) (hSη ξ)⟩
          IsProbabilityMeasure (fourierCoordinateLaw (evenSeries σ) L) ∧
          -- (i) GENUINE nonnegative absolute energy: pointwise summable, Gaussian-integrable, with the
          -- spectral-sector bound `E ∑|s_j|Q_{2j}(P_N U) ≤ (B_S/η)(2N+1) + C L` (established first)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| * periodCharge j L (fourierPartial L N z))) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * periodCharge j L (fourierPartial L N z))
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) + C * L ∧
          -- (ii) absolute quadratic part, expectation ≤ (B_S/η)(2N+1)
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j| *
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          ∫ z, (∑' j : ℕ, |σ j| * ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)
              ∂(fourierCoordinateLaw (evenSeries σ) L) ≤ (B_S / η) * (2 * N + 1) ∧
          -- (iii) only now: the signed full energy and the sum of absolute remainders are integrable
          Integrable (fun z => ∑' j : ℕ, σ j * periodCharge j L (fourierPartial L N z))
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          (∀ z : ℤ → ℂ, Summable (fun j : ℕ => |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)) ∧
          Integrable (fun z => ∑' j : ℕ, |σ j * (periodCharge j L (fourierPartial L N z) -
            ∫ x in (0 : ℝ)..L, ‖iteratedDeriv j (fourierPartial L N z) x‖ ^ 2)|)
            (fourierCoordinateLaw (evenSeries σ) L) ∧
          Integrable (nonlinearRemainderV σ L N) (fourierCoordinateLaw (evenSeries σ) L) ∧
          |∫ z, nonlinearRemainderV σ L N z ∂(fourierCoordinateLaw (evenSeries σ) L)| ≤ C * L ∧
          ∃ hE : FourierEnergySummable σ L N,
            0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ ∧
            Real.exp (-(C * L)) ≤ fourierRelNorm σ L N hE) ∧
      (∀ (σ : ℕ → ℝ) (hσ : IsConvexReferenceWith p b σ B_S η),
        ∀ L : ℝ, 1 ≤ L → ∀ s : ℝ, 1 / 2 < s → s < 1 - 1 / p →
        letI : Fact (∀ ξ : ℝ, 0 < evenSeries σ ξ) :=
          ⟨IsConvexReference.evenSeries_pos (by linarith) ⟨B_S, η, hσ⟩⟩
        let coeff : GaussianHilbert (evenSeries σ) L s → ℤ → ℂ :=
          NlsGge.Probability.cmPhysicalCoefficients (evenSeries σ) L s
        ∃ (Γ : Measure (GaussianHilbert (evenSeries σ) L s))
          (ℓ : GaussianHilbert (evenSeries σ) L s →L[ℝ] lp (fun _ : ℤ => ℂ) 2)
          (Ψ : GaussianHilbert (evenSeries σ) L s → GaussianHilbert (evenSeries σ) L s),
          IsProbabilityMeasure Γ ∧ Γ.map coeff = fourierCoordinateLaw (evenSeries σ) L ∧
          (∀ x n, (ℓ x : ℤ → ℂ) n = coeff x n) ∧ Measurable Ψ ∧
          (∀ z n, coeff (Ψ z) n = -((Real.sqrt L : ℂ)⁻¹ *
            NlsGge.Birkhoff.fourierSeq38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) (-n))) ∧
          let Rz : GaussianHilbert (evenSeries σ) L s → ℝ := fun z =>
            remainderLFP (evenSeries σ) L (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z))
          let Z : ℝ := ∫ z, Real.exp (-Rz z) ∂Γ
          (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
                actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
              (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
              (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
            Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
              (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
          Integrable (fun z => Real.exp (-Rz z)) Γ ∧
          Real.exp (-(C * L)) ≤ Z ∧ Z ≤ 1)) := rfl

/-- **FP-12**, first branch proved, second branch conditional on the named `FP06ReferenceLimitClaim`.
`C = max C₁ C₂` is fixed before `σ, L, N`. -/
theorem extensive_reference_partition_lower_of_claim (p b B_S η : ℝ) (hp : 2 < p) (hb : 0 < b)
    (hB : 0 < B_S) (hη : 0 < η)
    (hClaim : ∀ (σ : ℕ → ℝ) (hσ : IsConvexReferenceWith p b σ B_S η) (L : ℝ) (hL : 1 ≤ L) (s : ℝ)
      (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
      FP06ReferenceLimitClaim p b hp hb σ ⟨B_S, η, hσ⟩ L (lt_of_lt_of_le zero_lt_one hL) s hs1 hs2) :
    ExtensiveReferencePartitionLowerStmt p b B_S η hp hb hB hη := by
  obtain ⟨C1, hC1, h12⟩ := extensive_clauses_i_ii p b B_S η hp hb hB hη
  obtain ⟨C2, hC2, h3⟩ := extensive_clause_iii p b B_S η hp hb hB hη
  have key : ∀ σ : ℕ → ℝ, (∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r) → ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
      ∃ hE : FourierEnergySummable σ L N,
        0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤ ∧
        Real.exp (-(max C1 C2 * L)) ≤ fourierRelNorm σ L N hE := by
    intro σ hc hSη L hL N
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
    obtain ⟨hs, hpos, hfin⟩ := fourier_partition_bare hp hb σ B_S η hη hc hSη L hL0 N
    obtain ⟨-, -, -, hVint, hVle⟩ := h3 σ hc hSη L hL N
    have hlow := relnorm_lower_of_remainder hp hb σ B_S η hη hc hSη L hL0 N C2 hVint hVle
    refine ⟨hs, hpos, hfin, le_trans (Real.exp_le_exp.2 ?_) hlow⟩
    have := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hL0.le
    linarith
  refine ⟨max C1 C2, le_trans hC1.le (le_max_left _ _), ?_, ?_⟩
  · intro σ hc hSη L hL N
    have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
    obtain ⟨hprob, hi1, hi2, hi3, hii1, hii2, hii3⟩ := h12 σ hc hSη L hL N
    obtain ⟨j1, j2, j3, j4, j5⟩ := h3 σ hc hSη L hL N
    have hm1 := mul_le_mul_of_nonneg_right (le_max_left C1 C2) hL0.le
    have hm2 := mul_le_mul_of_nonneg_right (le_max_right C1 C2) hL0.le
    exact ⟨hprob, hi1, hi2, le_trans hi3 (by linarith), hii1, hii2, hii3, j1, j2, j3, j4,
      le_trans j5 hm2, key σ hc hSη L hL N⟩
  · intro σ hσ L hL s hs1 hs2
    obtain ⟨Γ, ℓ, Ψ, h1, h2, h3', h4, h5, hae, hint, ⟨hm, hZ0, hZ1⟩, hemb, hlim⟩ :=
      hClaim σ hσ L hL s hs1 hs2
    have hc : ∀ j : ℕ, |σ j| ≤ B_S * factorialWeight p b j := hσ.2.2.1
    have hSη : ∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries σ r :=
      fun r => IsConvexReferenceWith.le_evenSeries (by linarith) hσ r
    choose hE hpos hfin hlow using fun N => key σ hc hSη L hL N
    choose e he using hemb
    have hT := hlim hE hpos hfin e (fun N z n => he N z n)
    exact ⟨Γ, ℓ, Ψ, h1, h2, h3', h4, h5, hae, hint, ge_of_tendsto' hT hlow, hZ1⟩

end NlsGge.Signed.Periodic.CP7FP12Probe
