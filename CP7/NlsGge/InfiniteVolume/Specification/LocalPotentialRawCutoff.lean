import NlsGge.InfiniteVolume.Specification.LocalPotential
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
# Raw SP-04 cutoff realization

The rev3 cutoff is not required to be the selected bounded-range cutoff from
`KernelDefinitions`.  This helper uses the explicitly named source ST-07
cross-circle multiplier clause to construct its actual weighted-circle
representative, then identifies the Fourier synthesis with the zero-extended
translated cell field.  The ST-07 clause remains an explicit mathematical
input here.
-/

set_option autoImplicit false
open MeasureTheory
open scoped ContDiff Topology
noncomputable section

namespace NlsGge.Specification

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis NlsGge.Signed

/-- A raw rev3 cutoff times a physical weighted periodic field has its source
weighted-circle representative on any positive containing cell.  The
coefficient identity uses all integer modes and preserves the source cell
origin in the resulting zero extension. -/
theorem rev3_rawCutoff_weightedRepresentation
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (_hσ₁ : 1 < σ) (_hσp : σ < p / 2) {S : ℕ → ℝ}
    (hS : IsConvexReference p b S)
    (hST07 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (_hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ t h : ℝ,
          ∃ A : WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L →L[ℂ]
              WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) T,
            ∀ (c : WeightedCircle
                (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L) (n : ℤ),
              ((A c : ℤ → ℂ) n) = cellFourierCoeff T
                (fun x => (ψ x : ℂ) *
                  convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS t hL c (x + h)) n)
    (s : ℝ) {L : ℝ} (hL : 0 < L)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (ζ : ℝ → ℝ) (hζGevrey : IsGevrey σ ζ) (hζcompact : HasCompactSupport ζ)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod)) :
    ∃ c : WeightedCircle
        (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) auxPeriod,
      (∀ n : ℤ, (c : ℤ → ℂ) n =
        cellFourierCoeff auxPeriod (fun x => (ζ x : ℂ) * u x) n) ∧
      convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hAuxPeriod c =
        cellPeriodicLift auxPeriod auxOrigin hAuxPeriod
          (fun x => (ζ x : ℂ) * u x) := by
  obtain ⟨A, hA⟩ := hST07 ζ hζGevrey hζcompact auxPeriod L hAuxPeriod hL
    ⟨auxOrigin, hζcell⟩ s 0
  let c := A cu
  have huRec : convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL cu = u :=
    sourceWeightedCircle_field_eq hp hb hS s hL u hu huper cu hcu
  have hcoef : ∀ n : ℤ, (c : ℤ → ℂ) n =
      cellFourierCoeff auxPeriod (fun x => (ζ x : ℂ) * u x) n := by
    intro n
    simpa [c, huRec] using hA cu n
  have hfcont : Continuous (fun x => (ζ x : ℂ) * u x) :=
    (Complex.ofRealCLM.continuous.comp hζGevrey.1.continuous).mul hu.continuous
  have hfsupport : Function.support (fun x => (ζ x : ℂ) * u x) ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    have hζx : ζ x ≠ 0 := by
      intro hz
      apply hx
      simp [hz]
    exact hζcell (subset_tsupport ζ hζx)
  have hfield := sourceCellWeightedCircle_field_eq hp hb hS s
    (L := auxPeriod) (a := auxOrigin) hAuxPeriod
    (fun x => (ζ x : ℂ) * u x) hfcont hfsupport c hcoef
  exact ⟨c, hcoef, hfield⟩

/-- The same raw auxiliary realization after adding the source-supported
change `h`. The auxiliary weighted carrier is constructed from the raw cutoff
multiplier and from `ch` through a compact Gevrey cutoff that equals one on
the actual support of `h`; both contributions are then added in the original
weighted-circle Hilbert space. -/
theorem rev3_rawCutoff_supportedChange_weightedRepresentation
    {p b σ : ℝ} (hp : 2 < p) (hb : 0 < b)
    (_hσ₁ : 1 < σ) (_hσp : σ < p / 2) {S : ℕ → ℝ}
    (hS : IsConvexReference p b S)
    (hST07 : ∀ (ψ : ℝ → ℝ), IsGevrey σ ψ → HasCompactSupport ψ →
      ∀ (T L : ℝ) (_hT : 0 < T) (hL : 0 < L),
        (∃ a : ℝ, tsupport ψ ⊆ Set.Ioo a (a + T)) →
        ∀ t h : ℝ,
          ∃ A : WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L →L[ℂ]
              WeightedCircle
              (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) T,
            ∀ (c : WeightedCircle
                (convexSobolevWeight (lt_trans (by norm_num) hp) hS t) L) (n : ℤ),
              ((A c : ℤ → ℂ) n) = cellFourierCoeff T
                (fun x => (ψ x : ℂ) *
                  convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS t hL c (x + h)) n)
    (s : ℝ) (r : CollaredRegion) (ζ : ℝ → ℝ)
    (hζGevrey : IsGevrey σ ζ) (hζcompact : HasCompactSupport ζ)
    (hζone : ∀ x ∈ closure r.interior, ζ =ᶠ[𝓝 x] 1)
    (auxOrigin auxPeriod : ℝ) (hAuxPeriod : 0 < auxPeriod)
    (hζcell : tsupport ζ ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod))
    {L a : ℝ} (hL : 0 < L)
    (hAcell : closure r.interior ⊆ Set.Ioo a (a + L))
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (huper : Function.Periodic u L)
    (cu : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hcu : ∀ n : ℤ, (cu : ℤ → ℂ) n = periodicFourierCoeff L u n)
    (h : ℝ → ℂ) (hh : ContDiff ℝ ∞ h)
    (hhsupp : Function.support h ⊆ closure r.interior)
    (ch : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) L)
    (hch : ∀ n : ℤ, (ch : ℤ → ℂ) n = cellFourierCoeff L h n) :
    ∃ c : WeightedCircle
        (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) auxPeriod,
      (∀ n : ℤ, (c : ℤ → ℂ) n =
        cellFourierCoeff auxPeriod (fun x => (ζ x : ℂ) * u x + h x) n) ∧
      convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hAuxPeriod c =
        cellPeriodicLift auxPeriod auxOrigin hAuxPeriod
          (fun x => (ζ x : ℂ) * u x + h x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) auxPeriod,
        convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hAuxPeriod c
            (x + auxOrigin) =
          cellPeriodicLift auxPeriod 0 hAuxPeriod
            (fun y => (ζ (y + auxOrigin) : ℂ) * u (y + auxOrigin) +
              h (y + auxOrigin)) x) := by
  have hAaux : closure r.interior ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    have hζx : ζ x = 1 := (hζone x hx).eq_of_nhds
    have hs : x ∈ Function.support ζ := by
      change ζ x ≠ 0
      rw [hζx]
      norm_num
    exact hζcell (subset_tsupport ζ hs)
  let U : Set ℝ := Set.Ioo a (a + L) ∩
    Set.Ioo auxOrigin (auxOrigin + auxPeriod)
  have hUopen : IsOpen U := isOpen_Ioo.inter isOpen_Ioo
  have hKU : closure r.interior ⊆ U := by
    intro x hx
    exact ⟨hAcell hx, hAaux hx⟩
  obtain ⟨flat, hflat⟩ := exists_flat σ _hσ₁
  obtain ⟨η, hηsmooth, hηcompact, hηcell, _hηrange, hηone, hηbound⟩ :=
    hflat.exists_cutoff _hσ₁.le r.isCompact_closure_interior hUopen hKU
  have hηGevrey : IsGevrey σ η := ⟨hηsmooth, hηbound⟩
  have hηcellPhys : tsupport η ⊆ Set.Ioo a (a + L) := by
    intro x hx
    exact (hηcell hx).1
  have hηcellAux : tsupport η ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    exact (hηcell hx).2
  have huRec : convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL cu = u :=
    sourceWeightedCircle_field_eq hp hb hS s hL u hu huper cu hcu
  rcases rev3_rawCutoff_weightedRepresentation hp hb _hσ₁ _hσp hS hST07 s hL
      u hu huper cu hcu ζ hζGevrey hζcompact auxOrigin auxPeriod hAuxPeriod hζcell with
    ⟨cζ, hζcoeff, _hζfield⟩
  have hchField : convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL ch =
      cellPeriodicLift L a hL h := by
    apply sourceCellWeightedCircle_field_eq hp hb hS s hL h hh.continuous
      (fun x hx => hAcell (hhsupp hx)) ch
    intro n
    exact hch n
  obtain ⟨Aη, hAη⟩ := hST07 η hηGevrey hηcompact auxPeriod L hAuxPeriod hL
    ⟨auxOrigin, hηcellAux⟩ s 0
  let cη := Aη ch
  have hηhLift (x : ℝ) :
      (η x : ℂ) * cellPeriodicLift L a hL h x = h x := by
    by_cases hhx : h x ≠ 0
    · have hxA : x ∈ closure r.interior := hhsupp hhx
      have hηx : η x = 1 := hηone x hxA
      have hxL := hAcell hxA
      rw [cellPeriodicLift_eq_of_mem_Ioo L a hL h hxL, hηx]
      simp
    · by_cases hηx : η x ≠ 0
      · have hxη : x ∈ Function.support η := hηx
        have hxL := hηcellPhys (subset_tsupport η hxη)
        have hhx0 : h x = 0 := by simpa using hhx
        rw [cellPeriodicLift_eq_of_mem_Ioo L a hL h hxL]
        simp [hhx0]
      · have hhx0 : h x = 0 := by simpa using hhx
        have hηx0 : η x = 0 := by simpa using hηx
        simp [hhx0, hηx0]
  have hηhField :
      (fun x => (η x : ℂ) *
        convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL ch (x + 0)) = h := by
    funext x
    simpa only [add_zero, hchField] using hηhLift x
  have hηcoeff : ∀ n : ℤ, (cη : ℤ → ℂ) n = cellFourierCoeff auxPeriod h n := by
    intro n
    have h := hAη ch n
    change (cη : ℤ → ℂ) n =
      cellFourierCoeff auxPeriod
        (fun x => (η x : ℂ) *
          convexFieldOfCoeffs (lt_trans (by norm_num) hp) hb hS s hL ch (x + 0)) n
      at h
    rw [hηhField] at h
    exact h
  let zetaU : ℝ → ℂ := fun x => (ζ x : ℂ) * u x
  let fplus : ℝ → ℂ := fun x => zetaU x + h x
  have hzetaContinuous : Continuous zetaU :=
    (Complex.ofRealCLM.continuous.comp hζGevrey.1.continuous).mul hu.continuous
  have hplusContinuous : Continuous fplus := hzetaContinuous.add hh.continuous
  have hzetaSupport : Function.support zetaU ⊆ Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    have hζx : ζ x ≠ 0 := by
      intro hz
      apply hx
      simp [zetaU, hz]
    exact hζcell (subset_tsupport ζ hζx)
  have hplusSupport : Function.support fplus ⊆
      Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    intro x hx
    by_cases hz : zetaU x ≠ 0
    · exact hzetaSupport hz
    · have hhx : h x ≠ 0 := by
        by_contra hhx
        have hz0 : zetaU x = 0 := by
          by_contra hne
          exact hz hne
        apply hx
        simp [fplus, hz0, hhx]
      exact hAaux (hhsupp hhx)
  have hzetaCompact : HasCompactSupport zetaU := by
    have hz : HasCompactSupport (fun x => (ζ x : ℂ)) :=
      hζcompact.comp_left (g := Complex.ofReal) Complex.ofReal_zero
    exact hz.mul_right
  have hhCompact : HasCompactSupport h :=
    HasCompactSupport.of_support_subset_isCompact r.isCompact_closure_interior hhsupp
  have hplusCompact : HasCompactSupport fplus := hzetaCompact.add hhCompact
  have hsub : (fun x => fplus x - h x) = zetaU := by
    funext x
    simp [fplus]
  have hadd := localCellFourierCoeff_sub auxPeriod fplus h hplusContinuous hplusCompact
    hh.continuous hhCompact
  have hadd' (n : ℤ) :
      cellFourierCoeff auxPeriod zetaU n + cellFourierCoeff auxPeriod h n =
        cellFourierCoeff auxPeriod fplus n := by
    have hn := hadd n
    rw [hsub] at hn
    calc
      cellFourierCoeff auxPeriod zetaU n + cellFourierCoeff auxPeriod h n =
          (cellFourierCoeff auxPeriod fplus n - cellFourierCoeff auxPeriod h n) +
            cellFourierCoeff auxPeriod h n := by rw [hn]
      _ = cellFourierCoeff auxPeriod fplus n := sub_add_cancel _ _
  let c : WeightedCircle (convexSobolevWeight (lt_trans (by norm_num) hp) hS s) auxPeriod :=
    cζ + cη
  have hcoef : ∀ n : ℤ, (c : ℤ → ℂ) n = cellFourierCoeff auxPeriod fplus n := by
    intro n
    change (cζ : ℤ → ℂ) n + (cη : ℤ → ℂ) n = _
    rw [hζcoeff n, hηcoeff n]
    exact hadd' n
  have hfield := sourceCellWeightedCircle_field_eq hp hb hS s
    (L := auxPeriod) (a := auxOrigin) hAuxPeriod fplus hplusContinuous hplusSupport c hcoef
  refine ⟨c, hcoef, hfield, ?_⟩
  intro x hx
  have hxshift : x + auxOrigin ∈ Set.Ioo auxOrigin (auxOrigin + auxPeriod) := by
    constructor <;> linarith [hx.1, hx.2]
  have hxzero : x ∈ Set.Ioo (0 : ℝ) (0 + auxPeriod) := by simpa using hx
  rw [hfield,
    cellPeriodicLift_eq_of_mem_Ioo auxPeriod auxOrigin hAuxPeriod fplus hxshift,
    cellPeriodicLift_eq_of_mem_Ioo auxPeriod 0 hAuxPeriod
      (fun y => fplus (y + auxOrigin)) hxzero]

end NlsGge.Specification

#print axioms NlsGge.Specification.rev3_rawCutoff_weightedRepresentation
#print axioms NlsGge.Specification.rev3_rawCutoff_supportedChange_weightedRepresentation
