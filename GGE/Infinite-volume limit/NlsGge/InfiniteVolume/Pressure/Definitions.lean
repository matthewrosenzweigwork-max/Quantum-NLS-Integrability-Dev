import NlsGge.Signed.ReferenceDefinitions
import NlsGge.Hierarchy.Positive.Definitions

/-!
# DEF-FINITE-TILT: fixed physical data and unrestricted finite real tilts


once as `S = W + a₀ + a₂ r²`. It is independent of the tilt vector. The density,
partition and pressure require the actual scalar-potential/Gaussian construction;
this module defines the parameters and the literal finite perturbations only.
-/

set_option autoImplicit false
noncomputable section

namespace NlsGge.Pressure

open NlsGge.Signed NlsGge.Hierarchy.Positive

/-- Fixed data of the finite-dimensional pressure family. Every `θ : Fin d → ℝ`
is allowed; admissibility/convexity are imposed only on the original `W`/`S`. -/
structure FiniteTiltParameters where
  p : ℝ
  b : ℝ
  p_gt_two : 2 < p
  b_pos : 0 < b
  physicalCoefficients : ℕ → ℝ
  physical_admissible : IsAdmissible p b physicalCoefficients
  a₀ : ℝ
  a₂ : ℝ
  reference_convex : IsConvexReference p b (physicalCorrection physicalCoefficients a₀ a₂)
  d : ℕ
  d_pos : 0 < d
  indices : Fin d → ℕ
  indices_injective : Function.Injective indices

namespace FiniteTiltParameters

/-- The one fixed reference coefficient sequence, independent of `θ`. -/
def referenceCoefficients (t : FiniteTiltParameters) : ℕ → ℝ :=
  physicalCorrection t.physicalCoefficients t.a₀ t.a₂

/-- The fixed positive convex precision function `S`. -/
def referenceSymbol (t : FiniteTiltParameters) : ℝ → ℝ :=
  evenSeries t.referenceCoefficients

end FiniteTiltParameters

/-- Coefficient sequence of `W_θ`; the finite sum allows index zero and either sign. -/
def finiteTiltCoefficients (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) : ℕ → ℝ :=
  fun j => t.physicalCoefficients j + ∑ ℓ : Fin t.d, if t.indices ℓ = j then θ ℓ else 0

/-- Literal finite perturbation of the physical symbol at the original radius. -/
def finiteTiltSymbol (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (r : ℝ) : ℝ :=
  evenSeries t.physicalCoefficients r + ∑ ℓ : Fin t.d, θ ℓ * r ^ (2 * t.indices ℓ)

/-- The finite full-charge increment in the relative scalar. No hierarchy or Fourier
cutoff appears; `periodCharge 1` contains its quartic part. -/
def finiteTiltCharge (t : FiniteTiltParameters) (θ : Fin t.d → ℝ)
    (L : ℝ) (u : ℝ → ℂ) : ℝ :=
  ∑ ℓ : Fin t.d, θ ℓ * periodCharge (t.indices ℓ) L u


/-- The actual tilted coefficient series converges to the displayed finite perturbation. -/
lemma hasSum_finiteTiltCoefficients (t : FiniteTiltParameters) (θ : Fin t.d → ℝ) (r : ℝ) :
    HasSum (fun j : ℕ => finiteTiltCoefficients t θ j * r ^ (2 * j))
      (finiteTiltSymbol t θ r) := by
  obtain ⟨B, κ, R, _, _, _, hbound, _⟩ := t.physical_admissible
  have hbase := evenSeries_summable_of_bound
    (show 0 < t.p from lt_trans (by norm_num : (0 : ℝ) < 2) t.p_gt_two) hbound r
  have hsingle (ℓ : Fin t.d) :
      HasSum (fun j : ℕ => (if t.indices ℓ = j then θ ℓ else 0) * r ^ (2 * j))
        (θ ℓ * r ^ (2 * t.indices ℓ)) := by
    have hs : Summable
        (fun j : ℕ => (if t.indices ℓ = j then θ ℓ else 0) * r ^ (2 * j)) :=
      summable_of_ne_finset_zero (s := {t.indices ℓ}) fun j hj => by
        have hne : t.indices ℓ ≠ j := by
          intro heq
          exact hj (heq ▸ Finset.mem_singleton_self _)
        simp only [hne, ite_false, zero_mul]
    have heq : (∑' j : ℕ, (if t.indices ℓ = j then θ ℓ else 0) * r ^ (2 * j)) =
        θ ℓ * r ^ (2 * t.indices ℓ) := by
      rw [tsum_eq_single (t.indices ℓ)]
      · simp only [ite_true]
      · intro j hj
        simp only [Ne.symm hj, ite_false, zero_mul]
    exact heq ▸ hs.hasSum
  have hfinite := hasSum_sum (s := Finset.univ) (fun ℓ _ => hsingle ℓ)
  convert hbase.hasSum.add hfinite using 1
  · funext j
    simp only [finiteTiltCoefficients, add_mul, Finset.sum_mul]
  · rfl

/-- The coefficient definition realizes the source finite polynomial perturbation. -/
lemma evenSeries_finiteTiltCoefficients (t : FiniteTiltParameters)
    (θ : Fin t.d → ℝ) (r : ℝ) :
    evenSeries (finiteTiltCoefficients t θ) r = finiteTiltSymbol t θ r :=
  (hasSum_finiteTiltCoefficients t θ r).tsum_eq


end NlsGge.Pressure
