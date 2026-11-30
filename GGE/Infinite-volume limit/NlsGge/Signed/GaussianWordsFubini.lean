import NlsGge.Signed.GaussianWordsPhysicalWick
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Joint integrability before integrating finite Gaussian monomials

The proof expands the actual finite linear forms into Gaussian coordinate
monomials and uses integrability on a compact spatial interval. It generalizes
the existing `integrable_term38` argument to arbitrary physical periods and
finite labelled endpoint types; it does not use a derivative estimate from MO-15.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace NlsGge.Signed.Periodic
open NlsGge.HierarchyRiccati.Core

/-- Polynomial Gaussian products with continuous spatial coefficients are
jointly integrable on every finite physical interval. -/
theorem integrable_joint_labelled_product {K : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (a : Fin K → ℝ) (L : ℝ)
    (c : ι → Fin K → ℝ → ℂ) (d : κ → Fin K → ℝ → ℂ)
    (hc : ∀ i n, Continuous (c i n)) (hd : ∀ j n, Continuous (d j n)) :
    Integrable (fun pr : ℝ × (Fin K → ℂ) =>
      (∏ i, ∑ n, c i n pr.1 * pr.2 n) *
        ∏ j, star (∑ n, d j n pr.1 * pr.2 n))
      ((volume.restrict (Set.Ioc (0 : ℝ) L)).prod (cgPi a)) := by
  classical
  let ei := (Fintype.equivFin ι).symm
  let ej := (Fintype.equivFin κ).symm
  have hfun : (fun pr : ℝ × (Fin K → ℂ) =>
      (∏ i, ∑ n, c i n pr.1 * pr.2 n) * ∏ j, star (∑ n, d j n pr.1 * pr.2 n)) =
      fun pr => ∑ f : Fin (Fintype.card ι) → Fin K, ∑ h : Fin (Fintype.card κ) → Fin K,
        ((∏ i, c (ei i) (f i) pr.1) * ∏ j, star (d (ej j) (h j) pr.1)) *
          ∏ n, (pr.2 n ^ cnt f n * star (pr.2 n) ^ cnt h n) := by
    funext pr
    rw [← Equiv.prod_comp ei (fun i => ∑ n, c i n pr.1 * pr.2 n),
      ← Equiv.prod_comp ej (fun j => star (∑ n, d j n pr.1 * pr.2 n))]
    exact integrand_expand _ _ _
  rw [hfun]
  refine integrable_finsetSum _ fun f _ => integrable_finsetSum _ fun h _ => ?_
  exact Integrable.mul_prod
    (((continuous_finsetProd _ (fun i _ => hc (ei i) (f i))).mul
      (continuous_finsetProd _ (fun j _ => (hd (ej j) (h j)).star))).integrableOn_Ioc)
    (integrable_cgPi_monomial a (cnt f) (cnt h))

/-- Joint integrability under the full physical law is transported along the
same finite coordinate restriction that is used for the Wick identity. -/
theorem integrable_joint_physical_labelled_product {ι κ : Type*}
    [Fintype ι] [Fintype κ] (S : ℝ → ℝ) (L : ℝ) (U : Finset ℤ)
    (e : Fin U.card ≃ U)
    (c : ι → Fin U.card → ℝ → ℂ) (d : κ → Fin U.card → ℝ → ℂ)
    (hc : ∀ i n, Continuous (c i n)) (hd : ∀ j n, Continuous (d j n)) :
    Integrable (fun pr : ℝ × (ℤ → ℂ) =>
      (∏ i, ∑ n, c i n pr.1 * pr.2 (e n)) *
        ∏ j, star (∑ n, d j n pr.1 * pr.2 (e n)))
      ((volume.restrict (Set.Ioc (0 : ℝ) L)).prod (fourierCoordinateLaw S L)) := by
  let : IsProbabilityMeasure (fourierCoordinateLaw S L) := by
    unfold fourierCoordinateLaw
    infer_instance
  have hblock : MeasurePreserving (fun z : ℤ → ℂ => fun n : Fin U.card => z (e n))
      (fourierCoordinateLaw S L) (cgPi (fun n => S (physicalFrequency L (e n)))) :=
    ⟨by fun_prop, fourierCoordinateLaw_map_block S L U e⟩
  have hp := (MeasurePreserving.id (volume.restrict (Set.Ioc (0 : ℝ) L))).prod hblock
  exact hp.integrable_comp_of_integrable (integrable_joint_labelled_product _ L c d hc hd)

end NlsGge.Signed.Periodic
