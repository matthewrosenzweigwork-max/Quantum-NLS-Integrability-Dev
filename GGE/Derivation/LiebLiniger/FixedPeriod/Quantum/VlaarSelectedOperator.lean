import LiebLiniger.FixedPeriod.Quantum.VlaarElementaryBlockOperator

/-! Actual Vlaar elementary operators on arbitrary finite particle sectors.
The selected injection is extended to a permutation only to construct the
bounded tensor map. Its literal action is proved on arbitrary L² inputs, with
joint integrability before Fubini. In particular, no symmetric representative
or target operator comparison is an input. The finite tuple sum is over ALL
injections, without a factorial coefficient or a symmetric-output projection.

UNCOMPILED author source; the root owns provider intake and the sole compiler.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

private theorem exists_vlaar_selection_permutation (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) :
    ∃ σ : Equiv.Perm (Fin (r + k)), permutationSelectedEmbedding r k σ = e := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAddEmb k : Fin r ↪ Fin (r + k)) e (Fin.castAddEmb k).injective e.injective
  refine ⟨σ, ?_⟩
  exact Function.Embedding.ext hσ

/-- An extension is construction data only; the action theorem below removes
its spectator order from the actual operator. -/
def vlaarSelectionPermutation (r k : ℕ) (e : Fin r ↪ Fin (r + k)) :
    Equiv.Perm (Fin (r + k)) :=
  Classical.choose (exists_vlaar_selection_permutation r k e)

theorem vlaarSelectionPermutation_selected (r k : ℕ) (e : Fin r ↪ Fin (r + k)) :
    permutationSelectedEmbedding r k (vlaarSelectionPermutation r k e) = e :=
  Classical.choose_spec (exists_vlaar_selection_permutation r k e)

section SelectedKernel
variable {X : Type*} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
variable (r k : ℕ)

/-- Genuine tensor/permutation construction on the complete unsymmetric sector.
The conjugation direction is fixed by the source selected-slot replacement. -/
def vlaarSelectedKernelOperator
    (K : Lp ℂ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (e : Fin r ↪ Fin (r + k)) :
    ProductL2 μ (Fin (r + k)) →L[ℂ] ProductL2 μ (Fin (r + k)) :=
  let σ := vlaarSelectionPermutation r k e
  (permutationL2 μ σ).toContinuousLinearMap ∘L
    fullTensorLift μ (integralKernelOperator (sectorMeasure μ r) (sectorMeasure μ r) K) k ∘L
    (permutationL2 μ σ.symm).toContinuousLinearMap

theorem norm_vlaarSelectedKernelOperator_le
    (K : Lp ℂ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (e : Fin r ↪ Fin (r + k)) :
    ‖vlaarSelectedKernelOperator μ r k K e‖ ≤ ‖K‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro u
  change ‖permutationL2 μ (vlaarSelectionPermutation r k e)
    (fullTensorLift μ (integralKernelOperator (sectorMeasure μ r) (sectorMeasure μ r) K) k
      (permutationL2 μ (vlaarSelectionPermutation r k e).symm u))‖ ≤ _
  rw [LinearIsometry.norm_map]
  calc
    _ ≤ ‖fullTensorLift μ
        (integralKernelOperator (sectorMeasure μ r) (sectorMeasure μ r) K) k‖ *
        ‖permutationL2 μ (vlaarSelectionPermutation r k e).symm u‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖K‖ * ‖u‖ := by
      rw [LinearIsometry.norm_map]
      exact mul_le_mul_of_nonneg_right
        ((norm_fullTensorLift_le μ _ k).trans (norm_integralKernelOperator_le _ _ K))
        (norm_nonneg _)

/-- Literal arbitrary-slot replacement action, proved for a genuine raw L²
kernel. The raw kernel is integrable jointly with the input before sections.
The elementary source plus/minus kernels discharge hκ below. -/
theorem vlaarSelectedKernelOperator_integrable_and_apply
    (κ : (Fin r → X) × (Fin r → X) → ℂ)
    (hκ : MemLp κ 2 ((sectorMeasure μ r).prod (sectorMeasure μ r)))
    (e : Fin r ↪ Fin (r + k)) (u : ProductL2 μ (Fin (r + k))) :
    Integrable (fun z => κ (z.1 ∘ e, z.2) *
      u (selectedCoordinateReplacement e z.1 z.2))
      ((sectorMeasure μ (r + k)).prod (sectorMeasure μ r)) ∧
    vlaarSelectedKernelOperator μ r k (hκ.toLp κ) e u =ᵐ[sectorMeasure μ (r + k)]
      fun x => ∫ y, κ (x ∘ e, y) * u (selectedCoordinateReplacement e x y)
        ∂sectorMeasure μ r := by
  let ν := sectorMeasure μ r
  let τ := sectorMeasure μ k
  let σ := vlaarSelectionPermutation r k e
  let K := hκ.toLp κ
  let v := permutationL2 μ σ.symm u
  let ψ := regroupL2 μ r k v
  let B := fullTensorLift μ (integralKernelOperator ν ν K) k
  let E := fun z : (Fin (r + k) → X) × (Fin r → X) =>
    (((joinCoordinates (X := X) r k).symm (coordinatePermutation σ z.1)), z.2)
  have hE : MeasurePreserving E
      ((sectorMeasure μ (r + k)).prod ν) ((ν.prod τ).prod ν) :=
    ((joinCoordinates_measurePreserving μ r k).symm.prod (MeasurePreserving.id ν)).comp
      ((coordinatePermutation_measurePreserving μ σ).prod (MeasurePreserving.id ν))
  have hgroup : ψ =ᵐ[ν.prod τ] fun z => v (joinCoordinates r k z) :=
    Lp.coeFn_compMeasurePreserving v (joinCoordinates_measurePreserving μ r k)
  have hv : v =ᵐ[sectorMeasure μ (r + k)] fun x => u (coordinatePermutation σ.symm x) :=
    Lp.coeFn_compMeasurePreserving u (coordinatePermutation_measurePreserving μ σ.symm)
  have hvgroup := (joinCoordinates_measurePreserving μ r k).quasiMeasurePreserving.ae_eq_comp hv
  have hψ := hgroup.trans hvgroup
  have hψjoint := ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod τ)).comp
    (((measurePreserving_prodAssoc ν ν τ).comp
      (kernelTensorRegroup ν ν τ)).quasiMeasurePreserving)).ae_eq_comp hψ
  have hKjoint := ((Measure.quasiMeasurePreserving_fst (μ := ν.prod ν) (ν := τ)).comp
    (kernelTensorRegroup ν ν τ).quasiMeasurePreserving).ae_eq_comp (MemLp.coeFn_toLp hκ)
  have hrawgroup : (fun z : ((Fin r → X) × (Fin k → X)) × (Fin r → X) =>
      K (z.1.1, z.2) * ψ (z.2, z.1.2)) =ᵐ[(ν.prod τ).prod ν]
      fun z => κ (z.1.1, z.2) *
        u (coordinatePermutation σ.symm (joinCoordinates r k (z.2, z.1.2))) := by
    filter_upwards [hKjoint, hψjoint] with z hzK hzψ
    exact congrArg₂ (fun a b : ℂ => a * b) hzK hzψ
  have hselected : ∀ z : (Fin (r + k) → X) × (Fin r → X),
      κ ((E z).1.1, (E z).2) *
        u (coordinatePermutation σ.symm
          (joinCoordinates r k ((E z).2, (E z).1.2))) =
      κ (z.1 ∘ e, z.2) * u (selectedCoordinateReplacement e z.1 z.2) := by
    intro z
    have he := vlaarSelectionPermutation_selected r k e
    have hfst : ((joinCoordinates r k).symm (coordinatePermutation σ z.1)).1 = z.1 ∘ e := by
      funext i
      have hi : ((joinCoordinates r k).symm (coordinatePermutation σ z.1)).1 i =
          coordinatePermutation σ z.1 (Fin.castAdd k i) := by
        have h := congrArg (fun w : Fin (r + k) → X => w (Fin.castAdd k i))
          ((joinCoordinates r k).apply_symm_apply (coordinatePermutation σ z.1))
        simpa only [joinCoordinates_apply_sum, ← finSumFinEquiv_apply_left,
          Sum.elim_inl] using h
      rw [hi, coordinatePermutation_apply]
      change z.1 ((permutationSelectedEmbedding r k σ) i) = z.1 (e i)
      exact congrArg (fun q : Fin r ↪ Fin (r + k) => z.1 (q i)) he
    have hrep := selectedCoordinateReplacement_via_permutation r k σ z.1 z.2
    change κ (((joinCoordinates r k).symm (coordinatePermutation σ z.1)).1, z.2) *
      u (coordinatePermutation σ.symm
        (firstBlockCoordinateReplacement r k (coordinatePermutation σ z.1, z.2))) = _
    rw [hfst, ← hrep, he]
  have hraw := hE.quasiMeasurePreserving.ae_eq_comp hrawgroup
  have hprod : (fun z => K ((E z).1.1, (E z).2) * ψ ((E z).2, (E z).1.2)) =ᵐ[
      (sectorMeasure μ (r + k)).prod ν]
      fun z => κ (z.1 ∘ e, z.2) * u (selectedCoordinateReplacement e z.1 z.2) := by
    filter_upwards [hraw] with z hz
    exact hz.trans (hselected z)
  have hint := (hE.integrable_comp_of_integrable
    (kernel_tensor_regrouped_integrable ν ν τ K ψ)).congr hprod
  refine ⟨hint, ?_⟩
  have hB := ((joinCoordinates_measurePreserving μ r k).symm.comp
    (coordinatePermutation_measurePreserving μ σ)).quasiMeasurePreserving.ae_eq_comp
      (kernelSpatialTensorLift_coeFn ν ν τ K ψ)
  have hBg : B v =ᵐ[sectorMeasure μ (r + k)] fun x =>
      kernelSpatialTensorLift ν ν τ K ψ ((joinCoordinates r k).symm x) :=
    Lp.coeFn_compMeasurePreserving (kernelSpatialTensorLift ν ν τ K ψ)
      (joinCoordinates_measurePreserving μ r k).symm
  have hBgσ := (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae_eq_comp hBg
  have hOut := Lp.coeFn_compMeasurePreserving (B v)
    (coordinatePermutation_measurePreserving μ σ)
  filter_upwards [hOut, hBgσ, hB, Measure.ae_ae_of_ae_prod hprod] with x hx hbg hb hp
  exact hx.trans (hbg.trans (hb.trans (integral_congr_ae hp)))

end SelectedKernel

/-- The exact source plus elementary operator for an arbitrary selected tuple. -/
def vlaarPlusSelectedOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) :
    ProductL2 (transferIntervalMeasure L) (Fin (r + k)) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)) :=
  vlaarSelectedKernelOperator (transferIntervalMeasure L) r k (vlaarPlusKernelL2 hL ζ r) e

def vlaarMinusSelectedOperator {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)
    (e : Fin r ↪ Fin (r + k)) :
    ProductL2 (transferIntervalMeasure L) (Fin (r + k)) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)) :=
  vlaarSelectedKernelOperator (transferIntervalMeasure L) r k (vlaarMinusKernelL2 hL ζ r) e

theorem vlaarPlusSelectedOperator_integrable_and_apply {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r k : ℕ) (e : Fin r ↪ Fin (r + k))
    (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k))) :
    Integrable (fun z => vlaarPlusKernel L ζ r (z.1 ∘ e, z.2) *
      u (selectedCoordinateReplacement e z.1 z.2))
      ((transferCoordinateMeasure L (r + k)).prod (transferCoordinateMeasure L r)) ∧
    vlaarPlusSelectedOperator hL ζ r k e u =ᵐ[transferCoordinateMeasure L (r + k)]
      fun x => ∫ y, vlaarPlusKernel L ζ r (x ∘ e, y) *
        u (selectedCoordinateReplacement e x y) ∂transferCoordinateMeasure L r :=
  vlaarSelectedKernelOperator_integrable_and_apply (transferIntervalMeasure L) r k
    (vlaarPlusKernel L ζ r) (memLp_vlaarPlusKernel hL ζ r) e u

theorem vlaarMinusSelectedOperator_integrable_and_apply {L : ℝ} (hL : 0 ≤ L)
    (ζ : ℂ) (r k : ℕ) (e : Fin r ↪ Fin (r + k))
    (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k))) :
    Integrable (fun z => vlaarMinusKernel L ζ r (z.1 ∘ e, z.2) *
      u (selectedCoordinateReplacement e z.1 z.2))
      ((transferCoordinateMeasure L (r + k)).prod (transferCoordinateMeasure L r)) ∧
    vlaarMinusSelectedOperator hL ζ r k e u =ᵐ[transferCoordinateMeasure L (r + k)]
      fun x => ∫ y, vlaarMinusKernel L ζ r (x ∘ e, y) *
        u (selectedCoordinateReplacement e x y) ∂transferCoordinateMeasure L r :=
  vlaarSelectedKernelOperator_integrable_and_apply (transferIntervalMeasure L) r k
    (vlaarMinusKernel L ζ r) (memLp_vlaarMinusKernel hL ζ r) e u

/-- ALL source tuples at fixed order, with precisely the coupling gamma^r.
No tuple ordering, occupancy restriction, or factorial is inserted. -/
def vlaarPlusOrderOperator {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    ProductL2 (transferIntervalMeasure L) (Fin (r + k)) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)) :=
  (γ : ℂ) ^ r • ∑ e : Fin r ↪ Fin (r + k), vlaarPlusSelectedOperator hL ζ r k e

def vlaarMinusOrderOperator {L : ℝ} (hL : 0 ≤ L) (γ : ℝ) (ζ : ℂ) (r k : ℕ) :
    ProductL2 (transferIntervalMeasure L) (Fin (r + k)) →L[ℂ]
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)) :=
  (γ : ℂ) ^ r • ∑ e : Fin r ↪ Fin (r + k), vlaarMinusSelectedOperator hL ζ r k e

end LiebLiniger.FixedPeriod.Quantum
