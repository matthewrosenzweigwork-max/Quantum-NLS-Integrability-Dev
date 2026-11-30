import NlsGge.Signed.SpectralRemainderUnitEnergy
import NlsGge.Signed.PeriodicGaussian
import NlsGge.ThirdConsultation.G6.BirkhoffBasic
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Birkhoff.S04Moments38
import NlsGge.ThirdConsultation.KO.Basic
import NlsGge.Measure.FiniteGaussian
import NlsGge.Birkhoff.BirkhoffInput38
import NlsGge.Spectral.ActualSpectralRemainderE02_38
import NlsGge.Signed.WeightedBirkhoff

/-! R49: FP-03 production file.  `remainderL`, `physicalCoeffs`, `smoothL2One`, `physicalRemainder`,
`SpectralRemainderUnit`, `SpectralRemainderPhysical` and the theorem signature are byte-copied by script from the

definitions come from the production `CP7PhysicalPeriodProbe`.  The theorem is proved from the unit/physical clause
lemmas of `SpectralRemainder*` relative to the COMPILED-BUT-UNCERTIFIED `weighted_birkhoff_smoothing`
(IN-WEIGHTED-BIRKHOFF) and `actual_birkhoff_interface` (IN-BIRKHOFF); certification of FP-03 is gated on them. -/
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
noncomputable section

namespace NlsGge.Signed.Periodic.CP7FP03Probe
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe
open NlsGge.InfiniteVolume.Moments.ReferenceReserves
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed

/-- Physical spectral remainder `R_{S,L}`, expressed through the unit-period gap data of the unit class `w`:
`R_{S,L} = (2L/π) ∑ₙ ∫_{g_n^L}[S(2λ) - S(2πn/L)] v_L dλ`, `g_n^L = g_n/L`, `v_L(λ) = L⁻¹ v(Lλ)`, i.e.
`(2/(πL)) ∑ₙ ∫_{g_n}[S(2x/L) - S(2πn/L)] v(x) dx`. -/
def remainderL (S : ℝ → ℝ) (L : ℝ) (w : PhysicalL2) : ℝ :=
  ∑' n : ℤ, (2 / (Real.pi * L)) *
    ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
      (S (2 * x / L) - S (2 * Real.pi * n / L)) * actualGapHeightE02_38 w x


/-- Orthonormal physical Fourier coefficients (`û_L(n)`) of the physical field with unit class `w`:
`û_L(n) = L^{-1/2} û_1(n)` and `fourierSeq38 w n = -û_1(-n)`. -/
def physicalCoeffs (L : ℝ) (w : PhysicalL2) : ℤ → ℂ :=
  fun n => -((Real.sqrt L : ℂ)⁻¹ * NlsGge.Birkhoff.fourierSeq38 w (-n))

open Filter Topology NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.InfiniteVolume NlsGge.Signed
open NlsGge.SpectralFoundations NlsGge.GKDefinitionDesign NlsGge.Hierarchy.Positive NlsGge.ThirdConsultation
open NlsGge.Signed.Periodic.CP7PhysicalPeriodProbe

/-- L² class of a smooth period-one field (the `L = 1` case of `unitL2`). -/
noncomputable def smoothL2One (u : SmoothPeriodic 1) : PhysicalL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (smoothCircle 1 u)

/-- Physical spectral remainder of a smooth `L`-periodic field (DEF-SPECTRAL-REMAINDER):
`R_{S,L}(u) = (2L/π) ∑ₙ ∫_{g_{n,L}} [S(2λ) − S(2πn/L)] v_L(λ) dλ`, with the physical gap
`g_{n,L} = [gapLower, gapUpper]` and height `v_L = physicalHeight`. -/
noncomputable def physicalRemainder (S : ℝ → ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  ∑' n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
    (S (2 * lam) - S (2 * Real.pi * n / L)) * physicalHeight L u lam

def SpectralRemainderUnit {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) : Prop :=
    -- (1) absolute convergence on 𝓕⁻¹𝓔_s and nonnegativity of R_S
    (∀ u : PhysicalL2,
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 u n‖ ^ 2) →
      (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x) - evenSeries sc (2 * Real.pi * n)) *
          actualGapHeightE02_38 u x) volume (actualGapLowerAllE02_38 u n) (actualGapUpperAllE02_38 u n)) ∧
      Summable (fun n : ℤ => |gapRemainderTermE02_38 (evenSeries sc) u n|) ∧
      0 ≤ ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n) ∧
    -- (2) continuity of R_S for the 𝓔_s topology (pulled back by 𝓕)
    (∀ u : PhysicalL2,
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 u n‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 v n‖ ^ 2) →
        ∑' n : ℤ, (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
          ‖fourierSeq38 (v - u) n‖ ^ 2 < δ →
        |∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) v n -
          ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) u n| < ε) ∧
    -- (3) summand bound on every bounded H¹ set
    (∀ B : ℝ, ∃ C : ℝ, ∀ u : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier u) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier u n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |gapRemainderTermE02_38 (evenSeries sc) u n| ≤
        C * evenSeries sc (2 * Real.pi * n) * actualGapActionAllE02_38 u n *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (4) exact energy identity whenever the absolute energy is finite (field then lies in 𝓕⁻¹𝓔_s);
    --     (5) in particular for every Fourier-plane (trigonometric polynomial) and finite-gap field
    (∀ u : SmoothPeriodic 1,
      (Summable (fun j : ℕ => |sc j * periodCharge j 1 u.val.toFun|) ∨
        {n : ℤ | physicalFourier (smoothL2One u) n ≠ 0}.Finite ∨ finiteGap (smoothL2One u)) →
      Summable (fun j : ℕ => |sc j * periodCharge j 1 u.val.toFun|) ∧
      Summable (fun n : ℤ => (convexEWeight (by linarith) hS s).toFun (freq 1 n) *
        ‖fourierSeq38 (smoothL2One u) n‖ ^ 2) ∧
      Summable (fun n : ℤ => evenSeries sc (2 * Real.pi * n) *
        ‖physicalBirkhoff (smoothL2One u) n‖ ^ 2) ∧
      ∑' j : ℕ, sc j * periodCharge j 1 u.val.toFun =
        ∑' n : ℤ, evenSeries sc (2 * Real.pi * n) * ‖physicalBirkhoff (smoothL2One u) n‖ ^ 2 +
          ∑' n : ℤ, gapRemainderTermE02_38 (evenSeries sc) (smoothL2One u) n) 

/-- Physical-period transport of `thm:FP-03` (every clause, fixed `L > 0`; constants depend on `L`).
Weights are those of DEF-WEIGHTED at period `L`: `S(ξ)(1+ξ²)^{-s}`, `ξ = 2πn/L`; fields are unit classes `w`
of physical fields (`physicalCoeffs L w n = û_L(n)`); physical gaps/heights/actions are
`gapLower/gapUpper/physicalHeight/physicalAction` (unit data transported by `1/L`, `L⁻¹`, `‖Φ_L‖²`). -/
def SpectralRemainderPhysical {p b : ℝ} (hp : 2 < p) (_hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p)
    (L : ℝ) (_hL : 0 < L) : Prop :=
    -- (1) absolute convergence on the weighted physical field space, nonnegativity of R_{S,L}
    (∀ w : PhysicalL2,
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L w n‖ ^ 2) →
      (∀ n : ℤ, IntervalIntegrable (fun x : ℝ => (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
          actualGapHeightE02_38 w x) volume (actualGapLowerAllE02_38 w n) (actualGapUpperAllE02_38 w n)) ∧
      Summable (fun n : ℤ => |(2 / (Real.pi * L)) *
        ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 w x|) ∧
      -- PHYSICAL-variable series for the general weighted `w` (established BEFORE its totalized sum is used):
      -- interval integrability, absolute summability, exact change-of-variables term identity (`x = Lλ`),
      -- equality of the physical sum with the unit-gap sum
      (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))) volume
          (actualGapLowerAllE02_38 w n / L) (actualGapUpperAllE02_38 w n / L)) ∧
      Summable (fun n : ℤ => |(2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))|) ∧
      (∀ n : ℤ, (2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam)) =
        (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 w n)..(actualGapUpperAllE02_38 w n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 w x) ∧
      ∑' n : ℤ, (2 * L / Real.pi) *
        ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam)) = remainderL (evenSeries sc) L w ∧
      0 ≤ remainderL (evenSeries sc) L w) ∧
    -- (2) continuity of R_{S,L} for the weighted topology
    (∀ w : PhysicalL2,
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L w n‖ ^ 2) →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ v : PhysicalL2,
        Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
          ‖physicalCoeffs L v n‖ ^ 2) →
        ∑' n : ℤ, (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
          ‖physicalCoeffs L (v - w) n‖ ^ 2 < δ →
        |remainderL (evenSeries sc) L v - remainderL (evenSeries sc) L w| < ε) ∧
    -- (3) summand bound on bounded H¹ sets, physical normalization (smooth physical fields)
    (∀ B : ℝ, ∃ C : ℝ, ∀ u : SmoothPeriodic L,
      SobolevSquareSummable 1 (physicalFourier (unitL2 L u)) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier (unitL2 L u) n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (3') the same bound on the FULL physical H¹ carrier (all unit classes `w` in H¹), with the transported
    -- physical gap `[g⁻/L, g⁺/L]`, height `v_L(λ) = L⁻¹ v(Lλ)` and action `‖Φ(w)_n‖²/L = ‖Φ_L(u)_n‖²`
    (∀ B : ℝ, ∃ C : ℝ, ∀ w : PhysicalL2,
      SobolevSquareSummable 1 (physicalFourier w) →
      ∑' n : ℤ, sobolevModeWeight 1 n * ‖physicalFourier w n‖ ^ 2 ≤ B ^ 2 →
      ∀ n : ℤ, |(2 * L / Real.pi) * ∫ lam in (actualGapLowerAllE02_38 w n / L)..(actualGapUpperAllE02_38 w n / L),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) *
            (L⁻¹ * actualGapHeightE02_38 w (L * lam))| ≤
        C * evenSeries sc (2 * Real.pi * n / L) * (‖physicalBirkhoff w n‖ ^ 2 / L) *
          Real.rpow (japaneseBracket n) (2 / p - 2)) ∧
    -- (4)-(5) exact energy identity for smooth fields (the carrier of the charges, DEF-GRADED-CHARGES)
    (∀ u : SmoothPeriodic L,
      (Summable (fun j : ℕ => |sc j * periodCharge j L u.val.toFun|) ∨
        {n : ℤ | smoothFourierCoefficients L u n ≠ 0}.Finite ∨ finiteGap (unitL2 L u)) →
      Summable (fun j : ℕ => |sc j * periodCharge j L u.val.toFun|) ∧
      Summable (fun n : ℤ => (convexSobolevWeight (by linarith) hS s).toFun (freq L n) *
        ‖physicalCoeffs L (unitL2 L u) n‖ ^ 2) ∧
      Summable (fun n : ℤ => evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n) ∧
      -- the PHYSICAL remainder is a genuine series: interval integrability of every physical gap integrand,
      -- absolute summability of the physical terms, and exact term/sum transport to the unit-data series
      (∀ n : ℤ, IntervalIntegrable (fun lam : ℝ =>
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam)
          volume (gapLower L u n) (gapUpper L u n)) ∧
      Summable (fun n : ℤ => |(2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam|) ∧
      (∀ n : ℤ, (2 * L / Real.pi) * ∫ lam in (gapLower L u n)..(gapUpper L u n),
          (evenSeries sc (2 * lam) - evenSeries sc (2 * Real.pi * n / L)) * physicalHeight L u lam =
        (2 / (Real.pi * L)) * ∫ x in (actualGapLowerAllE02_38 (unitL2 L u) n)..(actualGapUpperAllE02_38 (unitL2 L u) n),
          (evenSeries sc (2 * x / L) - evenSeries sc (2 * Real.pi * n / L)) *
            actualGapHeightE02_38 (unitL2 L u) x) ∧
      physicalRemainder (evenSeries sc) L u = remainderL (evenSeries sc) L (unitL2 L u) ∧
      ∑' j : ℕ, sc j * periodCharge j L u.val.toFun =
        ∑' n : ℤ, evenSeries sc (2 * Real.pi * n / L) * physicalAction L u n +
          physicalRemainder (evenSeries sc) L u)



theorem smoothL2One_eq (u : SmoothPeriodic 1) : smoothL2One u = unitL2 1 u := by
  unfold smoothL2One unitL2
  have h : periodUnitize 1 u = u := by
    apply Subtype.ext
    apply NlsGge.InfiniteVolume.SmoothField.ext
    funext x
    change (1 : ℂ) * u.val.toFun (1 * x) = u.val.toFun x
    rw [one_mul, one_mul]
  rw [h]

/-- `thm:FP-03`: the unit-period statement and its exact physical-period transport for every `L > 0`. -/
theorem spectral_remainder_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p) :
    SpectralRemainderUnit hp hb hS hs1 hs2 ∧
      ∀ (L : ℝ) (hL : 0 < L), SpectralRemainderPhysical hp hb hS hs1 hs2 L hL := by
  refine ⟨⟨unit_clause_one hp hb hS hs1 hs2, unit_clause_two hp hb hS hs1 hs2,
    fun B => unit_clause_three hp hb hS B, ?_⟩, fun L hL => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro u h
    rw [smoothL2One_eq u] at h ⊢
    exact unit_clause_four_five hp hb hS hs1 hs2 u h
  · exact fun w hw => physical_clause_one hp hb hS hs1 hs2 L hL w hw
  · exact physical_clause_two hp hb hS hs1 hs2 L hL
  · exact fun B => physical_clause_three hp hb hS L hL B
  · exact fun B => physical_clause_three_prime hp hb hS L hL B
  · exact fun u h => physical_clause_four_five hp hb hS hs1 hs2 L hL u h

/-- The exported Prop is exactly the approved type. -/
theorem spectral_remainder_bound_type_eq_approved :
    (type_of% @spectral_remainder_bound) =
    (∀ {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
      (hS : IsConvexReference p b sc) {s : ℝ} (hs1 : 1 / 2 < s) (hs2 : s < 1 - 1 / p),
      SpectralRemainderUnit hp hb hS hs1 hs2 ∧
        ∀ (L : ℝ) (hL : 0 < L), SpectralRemainderPhysical hp hb hS hs1 hs2 L hL) := rfl

end NlsGge.Signed.Periodic.CP7FP03Probe
