import NlsGge.InfiniteVolume.Specification.CellToCircleAdapter
import NlsGge.Signed.CovarianceConvolutionWeights

/-!
SP-04 source-facing bridge lemmas.

These lemmas identify the probe's actual weighted Fourier carrier with its
smooth periodic field, and identify the checked relative scalar with the
certified FP-10 remainder series.  The compatible-cell theorem below uses the
approved bounded cell-to-circle adapter.  It does not claim that an arbitrary
rev3 cutoff is already a `CutoffData` or belongs to the adapter's weighted
domain.
-/

set_option autoImplicit false
noncomputable section

open NlsGge.InfiniteVolume
open NlsGge.Signed
open NlsGge.Hierarchy.Positive
open NlsGge.Signed.Periodic.CP7FP10Probe
open scoped ContDiff

namespace NlsGge.Specification

/-- A smooth periodic field with the given all-mode source coefficients is
the canonical realization of its element in the actual convex weighted
Fourier carrier. -/
theorem sourceWeightedCircle_field_eq
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L : ℝ} (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hper : Function.Periodic u L)
    (c : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) L)
    (hc : ∀ n : ℤ, (c : ℤ → ℂ) n = periodicFourierCoeff L u n) :
    convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hsc s hL c = u := by
  let hp0 : 0 < p := lt_trans (by norm_num) hp
  have hcoeff : periodicFourierCoeff L u = (c : ℤ → ℂ) := by
    funext n
    exact (hc n).symm
  have hnorm : periodicWeightedNormSq (convexSobolevWeight hp0 hsc s) L u =
      ENNReal.ofReal (‖c‖ ^ 2) := by
    unfold periodicWeightedNormSq
    rw [hcoeff]
    exact coeffNormSq_eq _ _ c
  have hfinite : periodicWeightedNormSq (convexSobolevWeight hp0 hsc s) L u < ⊤ := by
    rw [hnorm]
    exact ENNReal.ofReal_lt_top
  obtain ⟨c', hc', hrealizes⟩ :=
    convexFieldOfCoeffs_realizes hp0 hb hsc s hL u hu.continuous hper hfinite
  have hcc : c' = c := by
    apply Subtype.ext
    funext n
    rw [congrFun hc' n, hc n]
  simpa [hcc] using hrealizes

/-- A source weighted-circle element whose coefficients are the cell
coefficients of a supported field realizes its exact periodization. -/
theorem sourceCellWeightedCircle_field_eq
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {sc : ℕ → ℝ} (hsc : IsConvexReference p b sc)
    (s : ℝ) {L a : ℝ} (hL : 0 < L) (f : ℝ → ℂ)
    (hf : Continuous f)
    (hcell : Function.support f ⊆ Set.Ioo a (a + L))
    (c : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hsc s) L)
    (hc : ∀ n : ℤ, (c : ℤ → ℂ) n = cellFourierCoeff L f n) :
    convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hsc s hL c =
      cellPeriodicLift L a hL f := by
  exact convexFieldOfCoeffs_eq_cellPeriodicLift
    (lt_trans (by norm_num) hp) hb hsc s L a hL f hf hcell c (funext hc)

/-- FP-10 gives the source scalar on every element of the actual convex
weighted carrier.  The displayed equality is the literal `relativeScalarOnDomain`
formula, with its convergent nonlinear part represented by the complete
remainder series and the two source compensation charges unchanged. -/
theorem sourceWeightedCircle_relativeScalar
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {β : ℕ → ℝ} (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    {L : ℝ} (hL : 0 < L)
    (c : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L) :
    ∃ hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) L
        (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c),
      relativeScalarOnDomain β a₀ a₂ L
          (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c) hsum =
        summedRemainder (convexSobolevWeight (lt_trans (by norm_num) hp) hS s)
            L (physicalCorrection β a₀ a₂) c
          - a₀ * periodCharge 0 L
              (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c)
          - a₂ * periodCharge 1 L
              (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c) := by
  let hp0 : 0 < p := lt_trans (by norm_num) hp
  rcases hS with ⟨B_S, η, hS'⟩
  have hcS : 0 < η := hS'.2.1
  have hcoef : ∀ j : ℕ,
      |physicalCorrection β a₀ a₂ j| ≤ B_S * factorialWeight p b j := hS'.2.2.1
  have hlow : ∀ r : ℝ,
      η * factorialSymbol p b r ≤ evenSeries (physicalCorrection β a₀ a₂) r :=
    fun r => IsConvexReferenceWith.le_evenSeries hp0 hS' r
  have hup : ∀ r : ℝ,
      evenSeries (physicalCorrection β a₀ a₂) r ≤ B_S * factorialSymbol p b r :=
    fun r => CovarianceAux.evenSeries_le_mul_factorialSymbol hp0 hcoef r
  let hSpos : ∀ r : ℝ, 0 < evenSeries (physicalCorrection β a₀ a₂) r :=
    IsConvexReference.evenSeries_pos hp0 ⟨B_S, η, hS'⟩
  let w : PositiveWeight :=
    convexSobolevWeight hp0 ⟨B_S, η, hS'⟩ s
  have hseries : Summable (fun j : ℕ => physicalCorrection β a₀ a₂ j *
      remainderOn w L j c) := by
    exact fp10_summableRemainder_of_majorant
      (p := p) (b := b) hp hb (S := evenSeries (physicalCorrection β a₀ a₂))
      (cS := η) (CS := B_S) hcS hlow hup
      (B := B_S) (a := fun j => |physicalCorrection β a₀ a₂ j|)
      (fun j => abs_nonneg _) hcoef s hs₁ hs₂
      (physicalCorrection β a₀ a₂) (fun _ => le_rfl) hL c
  let f : ℝ → ℂ :=
    convexFieldOfCoeffs hp0 hb ⟨B_S, η, hS'⟩ s hL c
  have hterm (j : ℕ) :
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) L f j =
        physicalCorrection β a₀ a₂ j * remainderOn w L j c := by
    simp [f, relativeNonlinearTerm, remainderOn, scalarRemainder,
      convexFieldOfCoeffs]
  have hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) L f := by
    change Summable (fun j : ℕ => relativeNonlinearTerm
      (physicalCorrection β a₀ a₂) L f j)
    exact hseries.congr (fun j => (hterm j).symm)
  have hsum_eq : (∑' j : ℕ,
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) L f j) =
        summedRemainder w L (physicalCorrection β a₀ a₂) c := by
    unfold summedRemainder
    exact tsum_congr hterm
  refine ⟨hsum, ?_⟩
  simp [relativeScalarOnDomain, f, w, hsum_eq]

/-- The probe's field-level source scalar is the same representation once its
all-mode coefficient witness identifies it with the canonical weighted
Fourier realization. -/
theorem sourcePeriodicField_relativeScalar
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {β : ℕ → ℝ} (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    {L : ℝ} (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hper : Function.Periodic u L)
    (c : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hc : ∀ n : ℤ, (c : ℤ → ℂ) n = periodicFourierCoeff L u n) :
    ∃ hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) L u,
      relativeScalarOnDomain β a₀ a₂ L u hsum =
        summedRemainder (convexSobolevWeight (lt_trans (by norm_num) hp) hS s)
            L (physicalCorrection β a₀ a₂) c
          - a₀ * periodCharge 0 L u - a₂ * periodCharge 1 L u := by
  have hfield := sourceWeightedCircle_field_eq hp hb hS s hL u hu hper c hc
  rcases sourceWeightedCircle_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hL c with
    ⟨hsum_c, hscalar_c⟩
  have hsum_u : HasRelativeScalar (physicalCorrection β a₀ a₂) L u := by
    change Summable (fun j : ℕ =>
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) L u j)
    rw [← hfield]
    exact hsum_c
  have hscalar_u : relativeScalarOnDomain β a₀ a₂ L u hsum_u =
      relativeScalarOnDomain β a₀ a₂ L
        (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c) hsum_c := by
    unfold relativeScalarOnDomain
    rw [← hfield]
  have hscalar_c' :
      relativeScalarOnDomain β a₀ a₂ L
        (convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL c) hsum_c =
        summedRemainder
            (convexSobolevWeight (lt_trans (by norm_num) hp) hS s)
            L (physicalCorrection β a₀ a₂) c
          - a₀ * periodCharge 0 L u - a₂ * periodCharge 1 L u := by
    rw [← hfield]
    exact hscalar_c
  exact ⟨hsum_u, hscalar_u.trans hscalar_c'⟩

/-- The same FP-10 scalar representation for a supported source field encoded
by its cell coefficients; the field argument is its zero-extended periodic
lift, not an unrelated representative. -/
theorem sourceCellPeriodicField_relativeScalar
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    {β : ℕ → ℝ} (a₀ a₂ : ℝ)
    (hS : IsConvexReference p b (physicalCorrection β a₀ a₂))
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    {L a : ℝ} (hL : 0 < L) (f : ℝ → ℂ)
    (hf : Continuous f)
    (hcell : Function.support f ⊆ Set.Ioo a (a + L))
    (c : WeightedCircle
      (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hc : ∀ n : ℤ, (c : ℤ → ℂ) n = cellFourierCoeff L f n) :
    ∃ hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) L
        (cellPeriodicLift L a hL f),
      relativeScalarOnDomain β a₀ a₂ L (cellPeriodicLift L a hL f) hsum =
        summedRemainder (convexSobolevWeight (lt_trans (by norm_num) hp) hS s)
            L (physicalCorrection β a₀ a₂) c
          - a₀ * periodCharge 0 L (cellPeriodicLift L a hL f)
          - a₂ * periodCharge 1 L (cellPeriodicLift L a hL f) := by
  let hp0 : 0 < p := lt_trans (by norm_num) hp
  let v : ℝ → ℂ := cellPeriodicLift L a hL f
  have hfield :
      convexFieldOfCoeffs hp0 hb hS s hL c = v := by
    exact sourceCellWeightedCircle_field_eq hp hb hS s hL f hf hcell c hc
  rcases sourceWeightedCircle_relativeScalar hp hb a₀ a₂ hS s hs₁ hs₂ hL c with
    ⟨hsum_c, hscalar_c⟩
  have hsum_v : HasRelativeScalar (physicalCorrection β a₀ a₂) L v := by
    change Summable (fun j : ℕ =>
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) L v j)
    rw [← hfield]
    exact hsum_c
  have hscalar_v : relativeScalarOnDomain β a₀ a₂ L v hsum_v =
      relativeScalarOnDomain β a₀ a₂ L
        (convexFieldOfCoeffs hp0 hb hS s hL c) hsum_c := by
    unfold relativeScalarOnDomain
    rw [← hfield]
  have hscalar_c' :
      relativeScalarOnDomain β a₀ a₂ L
        (convexFieldOfCoeffs hp0 hb hS s hL c) hsum_c =
        summedRemainder (convexSobolevWeight hp0 hS s)
            L (physicalCorrection β a₀ a₂) c
          - a₀ * periodCharge 0 L v - a₂ * periodCharge 1 L v := by
    rw [← hfield]
    exact hscalar_c
  exact ⟨hsum_v, hscalar_v.trans hscalar_c'⟩

/-- The approved compatible-cell adapter supplies the source scalar witness
and its exact FP-10 remainder representation on the same translated cell
field. -/
theorem compatibleCell_sourceScalar_representation
    (r : CollaredRegion) {σ : ℝ} (χ : r.CutoffData σ)
    (cell : r.AuxiliaryCellData χ) (cv : r.collarCompatibility)
    {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (S : ℝ → ℝ) (cS CS : ℝ) (hcS : 0 < cS)
    (hlow : ∀ ρ, cS * factorialSymbol p b ρ ≤ S ρ)
    (hup : ∀ ρ, S ρ ≤ CS * factorialSymbol p b ρ)
    (B : ℝ) (β : ℕ → ℝ)
    (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j)
    (a₀ a₂ : ℝ) (ha₀ : 0 ≤ a₀) (ha₂ : 0 ≤ a₂)
    (s : ℝ) (hs₁ : 1 / 2 < s) (hs₂ : s < 1 - 1 / p)
    (hdom : cv ∈ r.compatibleWeightedDomain χ cell.origin cell.period
      (sobolevWeight S (symbol_pos hp hcS hlow) s)) :
    ∃ c : WeightedCircle
        (sobolevWeight S (symbol_pos hp hcS hlow) s) cell.period,
      (∀ n : ℤ, (c : ℤ → ℂ) n = cellFourierCoeff cell.period
        (r.compatibleCutoffField χ cell.origin cv).toFun n) ∧
      ∃ hsum : HasRelativeScalar (physicalCorrection β a₀ a₂) cell.period
          (r.compatibleCutoffField χ cell.origin cv).toFun,
        relativeScalarOnDomain β a₀ a₂ cell.period
            (r.compatibleCutoffField χ cell.origin cv).toFun hsum =
          summedRemainder (sobolevWeight S (symbol_pos hp hcS hlow) s)
              cell.period (physicalCorrection β a₀ a₂) c
            - a₀ * periodCharge 0 cell.period
                (r.compatibleCutoffField χ cell.origin cv).toFun
            - a₂ * periodCharge 1 cell.period
                (r.compatibleCutoffField χ cell.origin cv).toFun := by
  rcases compatibleCutoffField_cellToCircleAdapter r χ cell cv hp hb S cS CS hcS
      hlow hup B β hβ a₀ a₂ ha₀ ha₂ s hs₁ hs₂ hdom with
    ⟨c, hc, _hsmooth, _hperiodic, _hcell, _hseries, hterm, hsum⟩
  let f : ℝ → ℂ := (r.compatibleCutoffField χ cell.origin cv).toFun
  let w : PositiveWeight := sobolevWeight S (symbol_pos hp hcS hlow) s
  have hsum_eq : (∑' j : ℕ,
      relativeNonlinearTerm (physicalCorrection β a₀ a₂) cell.period f j) =
        summedRemainder w cell.period (physicalCorrection β a₀ a₂) c := by
    unfold summedRemainder
    exact tsum_congr hterm
  refine ⟨c, hc, hsum, ?_⟩
  simp [relativeScalarOnDomain, f, w, hsum_eq]

#print axioms sourceWeightedCircle_field_eq
#print axioms sourceCellWeightedCircle_field_eq
#print axioms sourceWeightedCircle_relativeScalar
#print axioms sourcePeriodicField_relativeScalar
#print axioms sourceCellPeriodicField_relativeScalar
#print axioms compatibleCell_sourceScalar_representation

end NlsGge.Specification
