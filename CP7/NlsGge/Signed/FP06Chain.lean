import NlsGge.Signed.FP14D1Normalizer
import NlsGge.Signed.FP06Reduction
import NlsGge.InfiniteVolume.Moments.MO13Root
import NlsGge.InfiniteVolume.Moments.MO01Root
import NlsGge.Signed.FixedChargeRoot

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.ThirdConsultation.PDE
noncomputable section
/-!
its seven definitions VERBATIM and its theorem type VERBATIM under `∀` of its verbatim binders. -/
namespace NlsGge.Signed.Periodic.FP06StmtD1
open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff
open NlsGge.Signed NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations NlsGge.Signed.Periodic.FiniteGap NlsGge.Hierarchy.Positive

/-- Physical spectral remainder `R_{S,L}` through the unit class `w` of the physical field:
`(2/(πL)) ∑ₙ ∫_{g_n}[S(2x/L) − S(2πn/L)] v(x) dx` (= `(2L/π)∑∫_{g_n/L}[S(2λ)−S(2πn/L)]v_L dλ`, `v_L(λ)=L⁻¹v(Lλ)`). -/
def remainderTermFP (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) (n : ℤ) : ℝ :=
  (2 / (Real.pi * L)) *
    ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
      (S (2 * x / L) - S (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x

/-- `R_{S,L}(w) = ∑ₙ remainderTermFP`; a genuine (nonnegative, absolutely convergent) sum only where the theorem below
asserts it. -/
def remainderLFP (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) : ℝ := ∑' n : ℤ, remainderTermFP S L w n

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
/-- Normalized planar coordinate measure of the Fourier ensemble, on its positive finite domain. -/
def fourierCoordinateMeasure (β : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable β L N)
    (_hpos : 0 < fourierPartition β L N hE) (_hfin : fourierPartition β L N hE < ⊤) :
    Measure ((symmetricModes N) → ℂ) :=
  (fourierPartition β L N hE)⁻¹ • (volume.withDensity fun z => ENNReal.ofReal (Real.exp
    (-NlsGge.Signed.chargeEnergy β (fun j =>
      periodCharge j L (fourierPartial L N (extZeroFun (symmetricModes N) z))))))

open NlsGge.Pilot (symmetricModes) in
/-- Relative Fourier normalizer `Z^F_{S;S,L,N} = Z^F_{S,L,N}/∏_{|n|≤N}(π/S(2πn/L))`. -/
def fourierRelNorm (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : FourierEnergySummable σ L N) : ℝ :=
  (fourierPartition σ L N hE).toReal /
    ∏ n ∈ symmetricModes N, (Real.pi / evenSeries σ (2 * Real.pi * n / L))

open NlsGge.Pilot (symmetricModes) in
/-- Lifted Fourier likelihood `f_{S;S,L,N}(x) = exp(-E_{S,L}(P_N x) + ∑_{|n|≤N} S(ξ_n)|x_n|²)` of the full
coefficient sequence `x` (physical orthonormal Fourier coefficients). -/
def fourierLikelihood (σ : ℕ → ℝ) (L : ℝ) (N : ℕ) (x : ℤ → ℂ) : ℝ :=
  Real.exp (-NlsGge.Signed.chargeEnergy σ (fun j => periodCharge j L (fourierPartial L N x)) +
    ∑ n ∈ symmetricModes N, evenSeries σ (2 * Real.pi * n / L) * ‖x n‖ ^ 2)

/-- the literal statement.lean theorem type -/
def StmtProp : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L) (s : ℝ) (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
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
      let μ : Measure (GaussianHilbert (evenSeries σ) L s) :=
        Measure.map Ψ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity fun z => ENNReal.ofReal (Real.exp (-Rz z)))
      (∀ᵐ z ∂Γ, (∀ n : ℤ, IntervalIntegrable (fun x => (evenSeries σ (2 * x / L) - evenSeries σ (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) x) MeasureTheory.volume
          (actualGapLowerAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)
          (actualGapUpperAllE02_38 (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n)) ∧
        Summable (fun n : ℤ => |remainderTermFP (evenSeries σ) L
          (physicalInverseBirkhoff ((Real.sqrt L : ℂ) • ℓ z)) n|) ∧ 0 ≤ Rz z) ∧
      Integrable (fun z => Real.exp (-Rz z)) Γ ∧
      (AEMeasurable Rz Γ ∧ 0 < Z ∧ Z ≤ 1) ∧
      -- full charge series of every Fourier-plane field summable (genuine, before any totalized tsum)
      (∀ N : ℕ, ∀ x : GaussianHilbert (evenSeries σ) L s,
        Summable (fun j : ℕ => σ j * periodCharge j L (fourierPartial L N (coeff x)))) ∧
      -- Fourier ensembles: guards established first (finite, positive partitions; characterized embeddings)
      (∀ N : ℕ, ∃ hE : FourierEnergySummable σ L N,
        0 < fourierPartition σ L N hE ∧ fourierPartition σ L N hE < ⊤) ∧
      (∀ N : ℕ, ∃ e : ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s,
        ∀ z n, coeff (e z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) ∧
      -- relative normalizers and Fourier laws converge (to Z and μ), in H and in every H^m
      (∀ (hE : ∀ N, FourierEnergySummable σ L N)
          (hpos : ∀ N, 0 < fourierPartition σ L N (hE N))
          (hfin : ∀ N, fourierPartition σ L N (hE N) < ⊤)
          (e : ∀ N, ((NlsGge.Pilot.symmetricModes N) → ℂ) → GaussianHilbert (evenSeries σ) L s),
          (∀ N z n, coeff (e N z) n = extZeroFun (NlsGge.Pilot.symmetricModes N) z n) →
        Tendsto (fun N => fourierRelNorm σ L N (hE N)) atTop (𝓝 Z) ∧
        (∀ G : BoundedContinuousFunction (GaussianHilbert (evenSeries σ) L s) ℝ,
          Tendsto (fun N => ∫ x, G x ∂(Measure.map (e N)
              (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
            atTop (𝓝 (∫ x, G x ∂μ))) ∧
        (∀ m : ℕ, 1 ≤ m → ∃ ιm : GaussianHilbert (evenSeries σ) L s →L[ℝ] PeriodicSobolev L m,
          (∀ x n, (show WeightedHilbert (physicalSobolevWeight L m) from ιm x) n = coeff x n) ∧
          ∀ G : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
            Tendsto (fun N => ∫ x, G (ιm x) ∂(Measure.map (e N)
                (fourierCoordinateMeasure σ L N (hE N) (hpos N) (hfin N))))
              atTop (𝓝 (∫ x, G (ιm x) ∂μ)))) ∧
      -- positive finite Borel likelihood, L¹(Γ) limit of the lifted Fourier likelihoods, μ = Z⁻¹ f Γ, equivalence
      (∃ f : GaussianHilbert (evenSeries σ) L s → ℝ, Measurable f ∧ (∀ᵐ x ∂Γ, 0 < f x) ∧
        Integrable f Γ ∧
        (∀ N : ℕ, Integrable (fun x => fourierLikelihood σ L N (coeff x)) Γ) ∧
        Tendsto (fun N : ℕ => ∫⁻ x, ENNReal.ofReal |fourierLikelihood σ L N (coeff x) - f x| ∂Γ)
          atTop (𝓝 0) ∧
        μ = (ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x)) ∧
        ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))) ≪ Γ ∧
        Γ ≪ ((ENNReal.ofReal Z)⁻¹ • Γ.withDensity (fun x => ENNReal.ofReal (f x))))

end NlsGge.Signed.Periodic.FP06StmtD1
end

/-!
185-209), in a fresh namespace.  `Lane.MO03Cond` cannot be imported together with production `MO01Root`: both declare the
byte-identical probe constants `CP7MO01Probe.correctedCoefficients/chargeMeanExt` (MO03Cond.lean:42-52 = MO01Root.lean:17-27),
so this copy elaborates against exactly the constants that `MO03Cond.MO01Statement` names. -/
namespace NlsGge.InfiniteVolume.Moments.MO03CondCopyD1
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal ContDiff
open NlsGge.Signed.Periodic.CP7FP01Probe

section
open NlsGge.Signed.Periodic.CP7MO01Probe
/-- MO-01, the exact approved proposition (explicit text). -/
def MO01Statement : Prop :=
    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1))
end
end NlsGge.InfiniteVolume.Moments.MO03CondCopyD1

/-! ===== FP-06 / MO-13 / MO-01 / FP-11 assembly (author fork/Claude, 2026-11-21). No statement is changed. -/
namespace NlsGge.Signed.Periodic.FP06ChainD1

/-- FP-06, unconditional. -/
theorem fp06_holds : NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement :=
  NlsGge.Signed.Periodic.FP06HC.fp06Statement_of_localized NlsGge.Signed.Periodic.FP06HC.fp06Prop1_holds
    NlsGge.Signed.Periodic.FP06HC.fp06Prop2_holds NlsGge.Signed.Periodic.FP14D1.fp06LocalizedNormalizer_holds

/-- pin: the approved FP-06 rev3 literal type (statement.lean e85b883c) IS `FixedChargeRoot.FP06Statement`. -/
theorem fp06_statement_pin :
    NlsGge.Signed.Periodic.FP06StmtD1.StmtProp = NlsGge.Signed.Periodic.FixedChargeRoot.FP06Statement := rfl

/-- FP-06 as the literal approved rev3 type. -/
theorem fp06_holds_literal : NlsGge.Signed.Periodic.FP06StmtD1.StmtProp := fp06_holds

/-- MO-13, unconditional. -/
theorem mo13_holds : NlsGge.InfiniteVolume.Moments.MO13Statement :=
  NlsGge.InfiniteVolume.Moments.MO13Reserves.all_index_reference_reserves_of_FP06 fp06_holds

/-- MO-01, unconditional. -/
theorem mo01_holds : NlsGge.InfiniteVolume.Moments.MO01Statement :=
  NlsGge.InfiniteVolume.Moments.MO01Root.MO01_of_MO13 mo13_holds

/-- pin: the MO01Statement of MO01Root is (the verbatim text of) the `MO03Cond.MO01Statement` consumed by SP-05 b5. -/
theorem mo01_statement_pin :
    NlsGge.InfiniteVolume.Moments.MO01Statement = NlsGge.InfiniteVolume.Moments.MO03CondCopyD1.MO01Statement := rfl

theorem mo01_holds_MO03Cond : NlsGge.InfiniteVolume.Moments.MO03CondCopyD1.MO01Statement := mo01_holds

/-- FP-11, unconditional. -/
theorem fp11_holds : NlsGge.Signed.Periodic.FP11Statement :=
  NlsGge.Signed.Periodic.FixedChargeRoot.fixed_charge_reference_reserve_of_FP04_FP06
    NlsGge.Signed.Periodic.fp04Statement_holds fp06_holds

end NlsGge.Signed.Periodic.FP06ChainD1

#print axioms NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.fp06_statement_pin
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.fp06_holds_literal
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.mo13_holds
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.mo01_statement_pin
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.mo01_holds_MO03Cond
#print axioms NlsGge.Signed.Periodic.FP06ChainD1.fp11_holds
