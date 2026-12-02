/-
`LLFP-Q5-011` (support-only, not rooted, no ledger credit), part 1: the CONTRACT-FREE transport lemma.
Source `handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.1182 (proof of `fld:prop:Haar`):
"Pull `nu` back to the product of the circles for `I_n^E > 0` through the homeomorphism defining `fld:eq:torus`."

Abstract statement: let `K` be a measurable subset of a Borel space `H`, `e : X ≃ₜ K` a homeomorphism from a Borel space `X`
onto the subspace `K`, and `nu` a Borel probability on `H` with `nu K = 1`.  Then there is a unique Borel probability `rho`
on `X` whose image under `theta ↦ (e theta : H)` is `nu`; it is the image of `nu|_K` (as a probability on the subtype `K`)
under the continuous inverse `e.symm`; the forward pushforward along `e` recovers `nu|_K`; and for every function `chi : X → ℂ` the integral `∫ chi d rho` equals the integral of the zero-extension `chi ∘ e.symm` against `nu`.

No hypothesis beyond `hK : MeasurableSet K` (automatic for compact `K` in a Hausdorff space), `nu K = 1` and the homeomorphism `e`.
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set

section Transport

variable {X H : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] {K : Set H}

/-- The pulled-back law: `nu` restricted to `K` as a measure on the subtype `K` (`Measure.comap Subtype.val`),
pushed forward through the continuous inverse `e.symm` of the homeomorphism `e : X ≃ₜ K`. -/
def LLFPQ5011TransportLaw (e : X ≃ₜ K) (ν : Measure H) : Measure X :=
  Measure.map e.symm (Measure.comap (Subtype.val : K → H) ν)

open Classical in
/-- The field-side function attached to a function `chi` of the phases: `chi (e⁻¹ u)` on `K`, zero off `K`. -/
def LLFPQ5011FieldExtension {G : Type*} [Zero G] (e : X ≃ₜ K) (χ : X → G) (u : H) : G :=
  if h : u ∈ K then χ (e.symm ⟨u, h⟩) else 0

/-- The field map `theta ↦ (e theta : H)` is a measurable embedding when `K` is measurable. -/
theorem LLFPQ5011_measurableEmbedding (hK : MeasurableSet K) (e : X ≃ₜ K) :
    MeasurableEmbedding (fun θ : X => ((e θ : K) : H)) :=
  (MeasurableEmbedding.subtype_coe hK).comp e.toMeasurableEquiv.measurableEmbedding

theorem LLFPQ5011_comap_isProbabilityMeasure (hK : MeasurableSet K) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : ν K = 1) : IsProbabilityMeasure (Measure.comap (Subtype.val : K → H) ν) :=
  ⟨by rw [comap_subtype_coe_apply hK ν univ]; simpa using hν⟩

theorem LLFPQ5011_transportLaw_isProbabilityMeasure (hK : MeasurableSet K) (e : X ≃ₜ K) (ν : Measure H)
    [IsProbabilityMeasure ν] (hν : ν K = 1) : IsProbabilityMeasure (LLFPQ5011TransportLaw e ν) := by
  have := LLFPQ5011_comap_isProbabilityMeasure hK ν hν
  unfold LLFPQ5011TransportLaw
  infer_instance

/-- The forward pushforward along the field map recovers `nu|_K`. -/
theorem LLFPQ5011_map_transportLaw (hK : MeasurableSet K) (e : X ≃ₜ K) (ν : Measure H) :
    Measure.map (fun θ : X => ((e θ : K) : H)) (LLFPQ5011TransportLaw e ν) = ν.restrict K := by
  have hval : MeasurableEmbedding (Subtype.val : K → H) := MeasurableEmbedding.subtype_coe hK
  unfold LLFPQ5011TransportLaw
  have hcomp : (fun θ : X => ((e θ : K) : H)) = (Subtype.val : K → H) ∘ e := rfl
  rw [hcomp, Measure.map_map (hval.measurable.comp e.continuous.measurable) e.symm.continuous.measurable]
  have : ((Subtype.val : K → H) ∘ e) ∘ e.symm = (Subtype.val : K → H) := by
    funext x; simp
  rw [this, hval.map_comap, Subtype.range_coe]

/-- The forward pushforward along the homeomorphism `e` (onto the subtype `K`) recovers `nu|_K` as a law on `K`. -/
theorem LLFPQ5011_map_homeo_transportLaw (e : X ≃ₜ K) (ν : Measure H) :
    Measure.map e (LLFPQ5011TransportLaw e ν) = Measure.comap (Subtype.val : K → H) ν := by
  unfold LLFPQ5011TransportLaw
  rw [Measure.map_map e.continuous.measurable e.symm.continuous.measurable]
  have : (e : X → K) ∘ e.symm = id := by funext x; simp
  rw [this, Measure.map_id]

/-- If `nu K = 1` the restriction `nu|_K` is `nu`. -/
theorem LLFPQ5011_restrict_eq_self (hK : MeasurableSet K) (ν : Measure H) [IsProbabilityMeasure ν]
    (hν : ν K = 1) : ν.restrict K = ν :=
  Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr ((prob_compl_eq_zero_iff hK).mpr hν))

/-- Change of variables along the field map: if `map (field map) rho = nu` then `∫ g d nu = ∫ g (e theta) d rho` for every `g`
(a measurable embedding needs no integrability), and `∫ chi d rho` is the `nu`-integral of the zero extension of `chi ∘ e⁻¹`. -/
theorem LLFPQ5011_integral_transport {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hK : MeasurableSet K)
    (e : X ≃ₜ K) (ν : Measure H) (ρ : Measure X)
    (hρ : Measure.map (fun θ : X => ((e θ : K) : H)) ρ = ν) (χ : X → G) :
    ∫ θ, χ θ ∂ρ = ∫ u, LLFPQ5011FieldExtension e χ u ∂ν := by
  rw [← hρ, (LLFPQ5011_measurableEmbedding hK e).integral_map]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp [LLFPQ5011FieldExtension]

/-- **Contract-free transport** (the abstract form of `LLFP-Q5-011`): for a homeomorphism `e : X ≃ₜ K` onto a measurable
subset `K` and a Borel probability `nu` with `nu K = 1`, there is a unique Borel probability `rho` on `X` whose image under
the field map `theta ↦ (e theta : H)` is `nu`.  It is `LLFPQ5011TransportLaw e nu` (the image of `nu|_K` under the continuous
inverse `e.symm`); `e_* rho` recovers `nu` on `K` (`= comap Subtype.val nu`) and the field map recovers `nu|_K = nu`; and
for every function `chi` of the phases, `∫ chi d rho = ∫ (chi ∘ e⁻¹ on K, 0 off K) d nu`. -/
theorem LLFPQ5011_transport (hK : MeasurableSet K) (e : X ≃ₜ K) (ν : ProbabilityMeasure H)
    (hν : (ν : Measure H) K = 1) :
    ∃ ρ : ProbabilityMeasure X,
      (ρ : Measure X) = LLFPQ5011TransportLaw e (ν : Measure H) ∧
      Measure.map (fun θ : X => ((e θ : K) : H)) (ρ : Measure X) = (ν : Measure H) ∧
      Measure.map e (ρ : Measure X) = Measure.comap (Subtype.val : K → H) (ν : Measure H) ∧
      (∀ ρ' : ProbabilityMeasure X, Measure.map (fun θ : X => ((e θ : K) : H)) (ρ' : Measure X) = (ν : Measure H) →
        ρ' = ρ) ∧
      ∀ χ : X → ℂ, ∫ θ, χ θ ∂(ρ : Measure X) = ∫ u, LLFPQ5011FieldExtension e χ u ∂(ν : Measure H) := by
  have := LLFPQ5011_transportLaw_isProbabilityMeasure hK e (ν : Measure H) hν
  have hemb := LLFPQ5011_measurableEmbedding hK e
  have hfwd : Measure.map (fun θ : X => ((e θ : K) : H)) (LLFPQ5011TransportLaw e (ν : Measure H)) = (ν : Measure H) := by
    rw [LLFPQ5011_map_transportLaw hK e, LLFPQ5011_restrict_eq_self hK _ hν]
  refine ⟨⟨LLFPQ5011TransportLaw e (ν : Measure H), this⟩, rfl, hfwd,
    LLFPQ5011_map_homeo_transportLaw e _, ?_, ?_⟩
  · intro ρ' hρ'
    apply Subtype.ext
    exact hemb.map_injective (hρ'.trans hfwd.symm)
  · intro χ
    exact LLFPQ5011_integral_transport hK e _ _ hfwd χ

/-- The packet shape of `LLFP-Q5-011`: `∃! rho : ProbabilityMeasure X, map (field map) rho = nu`. -/
theorem LLFPQ5011_transport_existsUnique (hK : MeasurableSet K) (e : X ≃ₜ K) (ν : ProbabilityMeasure H)
    (hν : (ν : Measure H) K = 1) :
    ∃! ρ : ProbabilityMeasure X,
      Measure.map (fun θ : X => ((e θ : K) : H)) (ρ : Measure X) = (ν : Measure H) := by
  obtain ⟨ρ, -, h1, -, huniq, -⟩ := LLFPQ5011_transport hK e ν hν
  exact ⟨ρ, h1, huniq⟩

end Transport

end LiebLiniger.FixedPeriod.Conditional
