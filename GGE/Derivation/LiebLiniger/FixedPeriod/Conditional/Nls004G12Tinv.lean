import LiebLiniger.FixedPeriod.Conditional.Nls004G12K

/-! G12 inverse direction: the same geometric orbit argument applied to the
actual inverse gain-one producer. Support only; independent review required. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.Nls004
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff
open NlsGge.ThirdConsultation.PDE
variable {lo up : ℝ}

private theorem geomKinv_exists (b : ℝ) (hb : 0 < b)
    (d : BoundedCoefficients lo up) (s : ℝ) :
    ∃ K : GeomE b d s → GeomE b d (s - 1), AnalyticOnNhd ℝ K Set.univ ∧
      ∀ x, geomCoordinates b d (s - 1) (K x) =
        actualBirkhoffInput38.Tinv (geomCoordinates b d s x) - geomCoordinates b d s x :=
  geom_smoothing_lift_exists b hb d s (fun z => actualBirkhoffInput38.Tinv z - z)
    (actualOneSmoothingInput38.smooth_Tinv 1 le_rfl)
    (actualOneSmoothingInput38.analytic_smooth_Tinv 1 le_rfl)
    actualBirkhoffInput38.Kinv_equivariant38

/-- The restriction of the actual inverse difference Tinv - Id, with proven weighted membership. -/
def geomKinv (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    GeomE b d s → GeomE b d (s - 1) := (geomKinv_exists b hb d s).choose

theorem analytic_geomKinv (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ) :
    AnalyticOnNhd ℝ (geomKinv b hb d s) Set.univ := (geomKinv_exists b hb d s).choose_spec.1

theorem geomKinv_coordinates (b : ℝ) (hb : 0 < b) (d : BoundedCoefficients lo up) (s : ℝ)
    (x : GeomE b d s) :
    geomCoordinates b d (s - 1) (geomKinv b hb d s x) =
      actualBirkhoffInput38.Tinv (geomCoordinates b d s x) - geomCoordinates b d s x :=
  (geomKinv_exists b hb d s).choose_spec.2 x

end LiebLiniger.FixedPeriod.Conditional.Nls004
