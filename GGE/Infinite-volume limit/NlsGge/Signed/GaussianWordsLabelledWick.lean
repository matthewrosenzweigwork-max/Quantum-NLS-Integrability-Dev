import NlsGge.Signed.GaussianWordsWick
import Mathlib.Data.Fintype.Perm

/-!
# Proper-complex Wick formula on arbitrary finite labelled endpoint sets

The endpoint types may be subtypes of word positions. Reindexing never identifies
labels with the same coefficient or the same frequency. This file is independent
of the draft Gaussian-sector and contribution definitions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace NlsGge.Signed.Periodic

open NlsGge.HierarchyRiccati.Core

/-- A bijection of endpoint sets gives precisely one factorial of matchings. -/
theorem labelled_proper_pairing_card {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    Fintype.card (ι ≃ κ) = (Fintype.card ι).factorial :=
  Fintype.card_equiv e

/-- Arbitrary finite endpoint labels do not affect polynomial integrability. -/
theorem integrable_labelled_proper_complex_product {K : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] (a : Fin K → ℝ)
    (c : ι → Fin K → ℂ) (d : κ → Fin K → ℂ) :
    Integrable (fun g : Fin K → ℂ =>
      (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, d j n * g n)) (cgPi a) := by
  let ei := (Fintype.equivFin ι).symm
  let ej := (Fintype.equivFin κ).symm
  have hi := integrable_finite_proper_complex_product a (fun i => c (ei i)) (fun j => d (ej j))
  have hc (g : Fin K → ℂ) :
      (∏ i, ∑ n, c (ei i) n * g n) = ∏ i, ∑ n, c i n * g n :=
    Equiv.prod_comp ei (fun i => ∑ n, c i n * g n)
  have hd (g : Fin K → ℂ) :
      (∏ j, star (∑ n, d (ej j) n * g n)) = ∏ j, star (∑ n, d j n * g n) :=
    Equiv.prod_comp ej (fun j => star (∑ n, d j n * g n))
  simp_rw [hc, hd] at hi
  exact hi

/-- The finite Wick formula indexed by actual endpoint bijections rather than
permutations of a surrogate index set. The witness `e` only asserts equal sizes. -/
theorem labelled_finite_proper_complex_wick {K : ℕ} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (a : Fin K → ℝ) (ha : ∀ n, 0 < a n)
    (c : ι → Fin K → ℂ) (d : κ → Fin K → ℂ) :
    (∫ g : Fin K → ℂ,
      (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, d j n * g n) ∂cgPi a) =
      ∑ f : ι ≃ κ, ∏ i, ∑ n, c i n * star (d (f i) n) / (a n : ℂ) := by
  classical
  let ei : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let ej : Fin (Fintype.card ι) ≃ κ := ei.trans e
  have hwick := finite_proper_complex_wick a ha (fun i => c (ei i)) (fun j => d (ej j))
  have hleft :
      (∫ g : Fin K → ℂ,
        (∏ i, ∑ n, c (ei i) n * g n) * ∏ j, star (∑ n, d (ej j) n * g n) ∂cgPi a) =
      (∫ g : Fin K → ℂ,
        (∏ i, ∑ n, c i n * g n) * ∏ j, star (∑ n, d j n * g n) ∂cgPi a) := by
    apply congrArg (fun f : (Fin K → ℂ) → ℂ => ∫ g, f g ∂cgPi a)
    funext g
    rw [Equiv.prod_comp ei (fun i => ∑ n, c i n * g n),
      Equiv.prod_comp ej (fun j => star (∑ n, d j n * g n))]
  rw [hleft] at hwick
  refine hwick.trans ?_
  rw [← Equiv.sum_comp (ei.equivCongr ej)
    (fun f : ι ≃ κ => ∏ i, ∑ n, c i n * star (d (f i) n) / (a n : ℂ))]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simpa only [Equiv.equivCongr_apply_apply, Equiv.symm_apply_apply] using
    Equiv.prod_comp ei (fun i => ∑ n,
      c i n * star (d ((ei.equivCongr ej) σ i) n) / (a n : ℂ))

end NlsGge.Signed.Periodic
