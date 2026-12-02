import LiebLiniger.FixedPeriod.Conditional.Nls004G11
import NlsGge.Birkhoff.W04WeightedSmoothing38c
import NlsGge.ThirdConsultation.PDE.OneSmoothing

/-!
G12, forward direction. Port of the W04 orbit argument to G11's literal
geometric carrier. The only nonlinear input is the actual integer gain-one
analyticity; no bounded-on-bounded weighted estimate is assumed.
Reuse: NLS 5f82a1b1c9ff8f6569756bbc4e8d9dca0a573775, W04WeightedSmoothing38c
and PDE/OneSmoothing (owner repository; no public redistribution license inferred).
G11 is the byte-identical chain file from b9260ea885cbfe87f46dec88b0cdee320e76ec97.
Support only; independent source-aware review is required.
-/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.Composition
open NlsGge.ThirdConsultation.PDE AddCircle
open scoped Real
variable {lo up : ℝ}

private def geomModeCLM (b : ℝ) (d : BoundedCoefficients lo up)
    (s r σ : ℝ) (hσ : s + 1 - r = σ) : Model (HC38 r) →L[ℝ] GeomE b d σ :=
  LinearMap.mkContinuous
    { toFun := geomModeExtract b d s r σ hσ
      map_add' := fun g h => Subtype.ext (funext fun n => by
        change ((geomOrbitWeight b d s n)⁻¹ : ℝ) * ((g + h) n : HC38 r) n =
          ((geomOrbitWeight b d s n)⁻¹ : ℝ) * (g n : HC38 r) n +
          ((geomOrbitWeight b d s n)⁻¹ : ℝ) * (h n : HC38 r) n
        rw [Model.add_apply, hAdd_apply38]; ring)
      map_smul' := fun a g => Subtype.ext (funext fun n => by
        change ((geomOrbitWeight b d s n)⁻¹ : ℝ) * ((a • g) n : HC38 r) n =
          (a : ℂ) * (((geomOrbitWeight b d s n)⁻¹ : ℝ) * (g n : HC38 r) n)
        rw [Model.smul_apply, hSmul_apply38]; ring) }
    1 (fun g => by
      change ‖geomModeExtract b d s r σ hσ g‖ ≤ 1 * ‖g‖
      rw [one_mul]
      exact norm_geomModeExtract_le b d s r σ hσ g)

/-- Every geometric vector has the same coordinates in each ordinary Sobolev space.
This follows by evaluating its synthesized orbit at zero. -/
theorem geomCoordinates_mem_sobolev (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s r : ℝ) (x : GeomE b d s) :
    geomCoordinates b d s x ∈ seqSobolev38 r := by
  let g := geomOrbitMk b d (s + r - 1) r s (by ring) x
  have heq : ((synth (geomOrbitWeight b d (s + r - 1)) g 0 : HC38 r) : ℤ → ℂ) =
      geomCoordinates b d s x := by
    funext n
    rw [synth_geomOrbitMk b hb d (s + r - 1) r s (by ring) x 0 n]
    simp
  rw [← heq]
  exact (synth (geomOrbitWeight b d (s + r - 1)) g 0).property

/-- The geometric orbit transport of an equivariant analytic gain-one map.
The Sobolev hypotheses are discharged by the actual producers below and in G12Tinv. -/
theorem geom_smoothing_lift_exists (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ)
    (F : (ℤ → ℂ) → (ℤ → ℂ))
    (hmem : ∀ x ∈ seqSobolev38 ((1 : ℕ) : ℝ), F x ∈ seqSobolev38 ((1 + 1 : ℕ) : ℝ))
    (han : AnalyticOnNhd ℝ (carrierMap38 ((1 : ℕ) : ℝ) ((1 + 1 : ℕ) : ℝ) F hmem) Set.univ)
    (hequi : ∀ x ∈ seqSobolev38 ((1 : ℕ) : ℝ), ∀ θ : ℝ, F (rotSeq38 θ x) = rotSeq38 θ (F x)) :
    ∃ K : GeomE b d s → GeomE b d (s - 1),
      AnalyticOnNhd ℝ K Set.univ ∧
      ∀ x, geomCoordinates b d (s - 1) (K x) = F (geomCoordinates b d s x) := by
  have hw : AdmissibleWeight (geomOrbitWeight b d s) := geomOrbitWeight_admissible b hb d s
  let H := hMap38 ((1 : ℕ) : ℝ) ((1 + 1 : ℕ) : ℝ) F hmem
  have hH : AnalyticOnNhd ℝ H Set.univ := analytic_hMap38 ((1 : ℕ) : ℝ) ((1 + 1 : ℕ) : ℝ) F hmem han
  obtain ⟨_, hcomp, hsynth⟩ := composition_analytic hw isOpen_univ hH
  have hrange : ∀ g : Model (HC38 ((1 : ℕ) : ℝ)),
      g ∈ rangeSet (geomOrbitWeight b d s) (Set.univ : Set (HC38 ((1 : ℕ) : ℝ))) := fun _ _ => Set.mem_univ _
  let incl := geomOrbitCLM b d s ((1 : ℕ) : ℝ) s (by push_cast; ring)
  let extract := geomModeCLM b d s ((1 + 1 : ℕ) : ℝ) (s - 1) (by push_cast; ring)
  let K : GeomE b d s → GeomE b d (s - 1) := fun x => extract (compMap hw H (incl x))
  refine ⟨K, ?_, ?_⟩
  · exact (extract.analyticOnNhd Set.univ).comp
      (hcomp.comp (incl.analyticOnNhd Set.univ) (fun _ _ => hrange _))
      (fun _ _ => Set.mem_univ _)
  · intro x
    apply geomModeExtract_of_orbitSynth b hb d s ((1 + 1 : ℕ) : ℝ) (s - 1) (by push_cast; ring)
    intro θ m
    obtain ⟨t, rfl⟩ := NlsGge.Birkhoff.exists_coe_eq θ
    have hsyn := congrFun (hsynth (incl x) (hrange _)).2 (t : AddCircle (1 : ℝ))
    rw [hsyn]
    change F ((synth (geomOrbitWeight b d s) (incl x) (t : AddCircle (1 : ℝ)) : HC38 ((1 : ℕ) : ℝ)) : ℤ → ℂ) m = _
    have horbit : ((synth (geomOrbitWeight b d s) (incl x) (t : AddCircle (1 : ℝ)) : HC38 ((1 : ℕ) : ℝ)) : ℤ → ℂ) =
        rotSeq38 (2 * π * t) (geomCoordinates b d s x) := by
      funext n
      have hn := synth_geomOrbitMk b hb d s ((1 : ℕ) : ℝ) s (by push_cast; ring) x
        (t : AddCircle (1 : ℝ)) n
      rw [fourier_coe_eq_rotPhase38] at hn
      exact hn
    rw [horbit, hequi _ (geomCoordinates_mem_sobolev b hb d s ((1 : ℕ) : ℝ) x),
      fourier_coe_eq_rotPhase38]
    rfl

private theorem geomK_exists (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    ∃ K : GeomE b d s → GeomE b d (s - 1), AnalyticOnNhd ℝ K Set.univ ∧
      ∀ x, geomCoordinates b d (s - 1) (K x) =
        actualBirkhoffInput38.T (geomCoordinates b d s x) - geomCoordinates b d s x :=
  geom_smoothing_lift_exists b hb d s (fun z => actualBirkhoffInput38.T z - z)
    (actualOneSmoothingInput38.smooth_T 1 le_rfl)
    (actualOneSmoothingInput38.analytic_smooth_T 1 le_rfl)
    actualBirkhoffInput38.K_equivariant38

/-- The restriction of the actual forward difference T - Id, with proven weighted membership. -/
def geomK (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    GeomE b d s → GeomE b d (s - 1) := (geomK_exists b hb d s).choose

theorem analytic_geomK (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomK b hb d s) Set.univ := (geomK_exists b hb d s).choose_spec.1

theorem geomK_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    geomCoordinates b d (s - 1) (geomK b hb d s x) =
      actualBirkhoffInput38.T (geomCoordinates b d s x) - geomCoordinates b d s x :=
  (geomK_exists b hb d s).choose_spec.2 x

end LiebLiniger.FixedPeriod.Conditional.Nls004
