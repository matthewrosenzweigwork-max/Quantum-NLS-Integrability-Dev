import LiebLiniger.FixedPeriod.Quantum.VlaarSymmetricRestriction
import LiebLiniger.FixedPeriod.Quantum.VlaarChamberSums
import LiebLiniger.FixedPeriod.Quantum.OrderedChamberDetermination

/-! Completed-space identification of the independently constructed source
elementary-order sums with the actual Wick coefficients. The SAME arbitrary
input vector is retained. The raw source input representative is transported
jointly through replacement before sections; the chamber sum and true symmetric
sector determination then give operator equality. No comparison premise.
UNCOMPILED source; all direct parent/provider/kernel gates remain required.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

private theorem vlaarSymmetricTupleOperator_coeFn_representative
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
    (r k : ℕ) (κ : (Fin r → X) × (Fin r → X) → ℂ)
    (hκ : MemLp κ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (u : SymmetricSector μ (r + k)) :
    (vlaarSymmetricTupleOperator μ r k κ hκ u : ProductL2 μ (Fin (r + k)))
      =ᵐ[sectorMeasure μ (r + k)] fun x =>
        ∑ e : Fin r ↪ Fin (r + k), ∫ y, κ (x ∘ e, y) *
          symmetricSectorRepresentative μ (r + k) u (selectedCoordinateReplacement e x y)
          ∂sectorMeasure μ r := by
  have he (e : Fin r ↪ Fin (r + k)) :
      vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e (u : ProductL2 μ (Fin (r + k)))
      =ᵐ[sectorMeasure μ (r + k)] fun x => ∫ y, κ (x ∘ e, y) *
        symmetricSectorRepresentative μ (r + k) u (selectedCoordinateReplacement e x y)
        ∂sectorMeasure μ r := by
    have hu := (selectedCoordinateReplacement_quasiMeasurePreserving μ r k e).ae_eq_comp
      (symmetricSectorRepresentative_ae μ (r + k) u).symm
    have hraw := (vlaarSelectedKernelOperator_integrable_and_apply μ r k κ hκ e
      (u : ProductL2 μ (Fin (r + k)))).2
    filter_upwards [hraw, Measure.ae_ae_of_ae_prod hu] with x hx hxy
    exact hx.trans (integral_congr_ae (hxy.mono fun y hy => congrArg (fun c : ℂ =>
      κ (x ∘ e, y) * c) hy))
  rw [vlaarSymmetricTupleOperator_coe]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin r ↪ Fin (r + k)))
      (fun e => vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e
        (u : ProductL2 μ (Fin (r + k)))),
    Filter.eventually_all.mpr he] with x hx hxe
  exact hx.trans (Finset.sum_congr rfl (fun e _ => hxe e))

theorem vlaarPlusSymmetricOrder_eq_wick {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    vlaarPlusSymmetricOrder hL γ ζ r k =
      wickNumberMap (transferIntervalMeasure L) γ
        (transferCoefficientIntervalAOperator hL ζ r) (r + k) := by
  apply ContinuousLinearMap.ext
  intro u
  apply symmetricIntervalSector_eq_of_ordered_chamber L (r + k)
  let μ := transferIntervalMeasure L
  let φ := symmetricSectorRepresentative μ (r + k) u
  have hraw := vlaarSymmetricTupleOperator_coeFn_representative μ r k
    (vlaarPlusKernel L ζ r) (memLp_vlaarPlusKernel hL ζ r) u
  have hscalar := Lp.coeFn_smul ((γ : ℂ) ^ r)
    (vlaarSymmetricTupleOperator μ r k (vlaarPlusKernel L ζ r)
      (memLp_vlaarPlusKernel hL ζ r) u : ProductL2 μ (Fin (r + k)))
  have hw : ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      (wickNumberMap μ γ (transferCoefficientIntervalAOperator hL ζ r) (r + k) u :
        ProductL2 μ (Fin (r + k))) x =
      (γ : ℂ) ^ r * transferASelectedIntegral L ζ r k φ x :=
    wickIntervalA_coordinate_raw hL ζ r k γ u
  filter_upwards [hraw, hscalar, hw, ae_transferCoordinate_mem_Ioo L (r + k),
    symmetricSectorRepresentative_ae μ (r + k) (vlaarPlusSymmetricOrder hL γ ζ r k u),
    symmetricSectorRepresentative_ae μ (r + k)
      (wickNumberMap μ γ (transferCoefficientIntervalAOperator hL ζ r) (r + k) u)]
    with x hx hs hwick hint hrepV hrepW
  intro hmono
  rw [hrepV, hrepW, hwick hmono]
  change (((γ : ℂ) ^ r) •
    (vlaarSymmetricTupleOperator μ r k (vlaarPlusKernel L ζ r)
      (memLp_vlaarPlusKernel hL ζ r) u : ProductL2 μ (Fin (r + k)))) x = _
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx]
  exact congrArg (fun c : ℂ => (γ : ℂ) ^ r * c)
    (vlaarPlus_chamber_sum L ζ r (r + k) x hmono hint φ)

theorem vlaarMinusSymmetricOrder_eq_wick {L : ℝ} (hL : 0 ≤ L)
    (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    vlaarMinusSymmetricOrder hL γ ζ r k =
      wickNumberMap (transferIntervalMeasure L) γ
        (transferCoefficientIntervalDOperator hL ζ r) (r + k) := by
  apply ContinuousLinearMap.ext
  intro u
  apply symmetricIntervalSector_eq_of_ordered_chamber L (r + k)
  let μ := transferIntervalMeasure L
  let φ := symmetricSectorRepresentative μ (r + k) u
  have hraw := vlaarSymmetricTupleOperator_coeFn_representative μ r k
    (vlaarMinusKernel L ζ r) (memLp_vlaarMinusKernel hL ζ r) u
  have hscalar := Lp.coeFn_smul ((γ : ℂ) ^ r)
    (vlaarSymmetricTupleOperator μ r k (vlaarMinusKernel L ζ r)
      (memLp_vlaarMinusKernel hL ζ r) u : ProductL2 μ (Fin (r + k)))
  have hw : ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      (wickNumberMap μ γ (transferCoefficientIntervalDOperator hL ζ r) (r + k) u :
        ProductL2 μ (Fin (r + k))) x =
      (γ : ℂ) ^ r * transferDSelectedIntegral L ζ r k φ x :=
    wickIntervalD_coordinate_raw hL ζ r k γ u
  filter_upwards [hraw, hscalar, hw, ae_transferCoordinate_mem_Ioo L (r + k),
    symmetricSectorRepresentative_ae μ (r + k) (vlaarMinusSymmetricOrder hL γ ζ r k u),
    symmetricSectorRepresentative_ae μ (r + k)
      (wickNumberMap μ γ (transferCoefficientIntervalDOperator hL ζ r) (r + k) u)]
    with x hx hs hwick hint hrepV hrepW
  intro hmono
  rw [hrepV, hrepW, hwick hmono]
  change (((γ : ℂ) ^ r) •
    (vlaarSymmetricTupleOperator μ r k (vlaarMinusKernel L ζ r)
      (memLp_vlaarMinusKernel hL ζ r) u : ProductL2 μ (Fin (r + k)))) x = _
  rw [hs]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hx]
  exact congrArg (fun c : ℂ => (γ : ℂ) ^ r * c)
    (vlaarMinus_chamber_sum L ζ r (r + k) x hmono hint φ)

end LiebLiniger.FixedPeriod.Quantum
