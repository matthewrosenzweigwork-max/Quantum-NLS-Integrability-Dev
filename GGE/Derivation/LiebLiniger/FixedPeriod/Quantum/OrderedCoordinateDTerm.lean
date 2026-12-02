import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The actual D-channel coordinate formula on the SAME physical transfer
coefficient. This is the direct D counterpart of TransferACoordinate: the literal
D kernel starts with selected x, ends at beta, and carries exp(+i ζ L/2).
The selected-subset coefficient is one. All completed-space kernel actions,
projection absorption, and circle transport are consumed as provider theorems.
UNCOMPILED author candidate; no proof or node closure is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace LiebLiniger.FixedPeriod.Quantum

/-- The literal D integrand before output averaging. The selected input block
is replaced, and every spectator coordinate is retained. -/
def transferDFirstBlockIntegrand (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (x : Fin (r + k) → ℝ) (y : Fin r → ℝ) : ℂ :=
  transferKernelD L ζ r (((joinCoordinates r k).symm x).1, y) *
    φ (joinCoordinates r k (y, ((joinCoordinates r k).symm x).2))

/-- The exact increasing-subset sum with raw D kernel; no normalization is
inserted into its subset coefficient. -/
def transferDSelectedIntegral (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (x : Fin (r + k) → ℝ) : ℂ :=
  ∑ s : Set.powersetCard (Fin (r + k)) r,
    ∫ y, transferKernelD L ζ r
      (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
      φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
      ∂transferCoordinateMeasure L r

private theorem joinCoordinates_symm_selected {X : Type*} [MeasurableSpace X] (r k : ℕ)
    (x : Fin (r + k) → X) (i : Fin r) :
    ((joinCoordinates r k).symm x).1 i = x (Fin.castAdd k i) := by
  have h := congrArg (fun z : Fin (r + k) → X => z (Fin.castAdd k i))
    ((joinCoordinates (X := X) r k).apply_symm_apply x)
  simpa only [← finSumFinEquiv_apply_left, joinCoordinates_apply_sum, Sum.elim_inl] using h

private theorem transferDFirstBlockIntegrand_permutation (L : ℝ) (ζ : ℂ) (r k : ℕ)
    (φ : (Fin (r + k) → ℝ) → ℂ) (σ : Equiv.Perm (Fin (r + k)))
    (x : Fin (r + k) → ℝ) (y : Fin r → ℝ) :
    transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y =
      transferKernelD L ζ r (x ∘ permutationSelectedEmbedding r k σ, y) *
        φ (Fin.append y (fun j => x (σ (Fin.natAdd r j)))) := by
  have hleft : ((joinCoordinates r k).symm (coordinatePermutation σ x)).1 =
      x ∘ permutationSelectedEmbedding r k σ := by
    funext i
    rw [joinCoordinates_symm_selected, coordinatePermutation_apply]
    rfl
  have hright : ((joinCoordinates r k).symm (coordinatePermutation σ x)).2 =
      fun j : Fin k => x (σ (Fin.natAdd r j)) := by
    funext j
    rw [joinCoordinates_symm_spectator, coordinatePermutation_apply]
  simp only [transferDFirstBlockIntegrand, hleft, hright, joinCoordinates_eq_append]

section IntervalAction
variable {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)

/-- The input representative is the actual globally symmetric average of the
SAME completed interval-sector vector. -/
private def intervalDWavefunction
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    (Fin (r + k) → ℝ) → ℂ :=
  symmetricSectorRepresentative (transferIntervalMeasure L) (r + k) u

/-- Genuine joint integrability and arbitrary-complete-input raw kernel
formula, before finite output averaging. All representative substitutions are
pulled back jointly; no fixed null-set slice is presumed valid. -/
private theorem transferDFirstBlock_actual
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    Integrable (fun z => transferDFirstBlockIntegrand L ζ r k
        (intervalDWavefunction r k u) z.1 z.2)
      ((transferCoordinateMeasure L (r + k)).prod (transferCoordinateMeasure L r)) ∧
    fullTensorLift (transferIntervalMeasure L)
        (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
          (transferKernelDL2 hL ζ r)) k (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k)))
      =ᵐ[transferCoordinateMeasure L (r + k)]
        fun x => ∫ y, transferDFirstBlockIntegrand L ζ r k
          (intervalDWavefunction r k u) x y ∂transferCoordinateMeasure L r := by
  let μ := transferIntervalMeasure L
  let ν := transferCoordinateMeasure L r
  let τ := transferCoordinateMeasure L k
  let K := transferKernelDL2 hL ζ r
  let ψ := regroupL2 μ r k (u : ProductL2 μ (Fin (r + k)))
  let E := Prod.map (joinCoordinates (X := ℝ) r k).symm (id : (Fin r → ℝ) → (Fin r → ℝ))
  have hE : MeasurePreserving E ((transferCoordinateMeasure L (r + k)).prod ν)
      ((ν.prod τ).prod ν) :=
    (joinCoordinates_measurePreserving μ r k).symm.prod (MeasurePreserving.id ν)
  have hgroup : ψ =ᵐ[ν.prod τ] fun z => intervalDWavefunction r k u (joinCoordinates r k z) := by
    have hu := (joinCoordinates_measurePreserving μ r k).quasiMeasurePreserving.ae_eq_comp
      (symmetricSectorRepresentative_ae μ (r + k) u)
    filter_upwards [Lp.coeFn_compMeasurePreserving (u : ProductL2 μ (Fin (r + k)))
      (joinCoordinates_measurePreserving μ r k), hu] with z hz huz
    exact hz.trans huz.symm
  have hK : K =ᵐ[ν.prod ν] transferKernelD L ζ r :=
    MemLp.coeFn_toLp (memLp_transferKernelD hL ζ r)
  have hKjoint := ((Measure.quasiMeasurePreserving_fst (μ := ν.prod ν) (ν := τ)).comp
    (kernelTensorRegroup ν ν τ).quasiMeasurePreserving).ae_eq_comp hK
  have hψjoint := ((Measure.quasiMeasurePreserving_snd (μ := ν) (ν := ν.prod τ)).comp
    (((measurePreserving_prodAssoc ν ν τ).comp
      (kernelTensorRegroup ν ν τ)).quasiMeasurePreserving)).ae_eq_comp hgroup
  have hj : (fun z : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin r → ℝ) =>
      K (z.1.1, z.2) * ψ (z.2, z.1.2)) =ᵐ[(ν.prod τ).prod ν]
      fun z => transferDFirstBlockIntegrand L ζ r k (intervalDWavefunction r k u)
        (joinCoordinates r k z.1) z.2 := by
    filter_upwards [hKjoint, hψjoint] with z hzK hzψ
    dsimp only [Function.comp_apply] at hzK hzψ
    change ψ (z.2, z.1.2) = intervalDWavefunction r k u
      (joinCoordinates r k (z.2, z.1.2)) at hzψ
    simp only [transferDFirstBlockIntegrand, MeasurableEquiv.symm_apply_apply, hzK, hzψ]
  have hfull := hE.quasiMeasurePreserving.ae_eq_comp hj
  have hfullLiteral : (fun z : (Fin (r + k) → ℝ) × (Fin r → ℝ) =>
      K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2))
      =ᵐ[(transferCoordinateMeasure L (r + k)).prod ν]
      fun z => transferDFirstBlockIntegrand L ζ r k
        (intervalDWavefunction r k u) z.1 z.2 := by
    filter_upwards [hfull] with z hz
    change K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2) =
      transferDFirstBlockIntegrand L ζ r k (intervalDWavefunction r k u)
        (joinCoordinates r k ((joinCoordinates r k).symm z.1)) z.2 at hz
    simpa only [MeasurableEquiv.apply_symm_apply] using hz
  have hint := hE.integrable_comp_of_integrable
    (kernel_tensor_regrouped_integrable ν ν τ K ψ)
  have hraw : Integrable (fun z => transferDFirstBlockIntegrand L ζ r k
      (intervalDWavefunction r k u) z.1 z.2)
      ((transferCoordinateMeasure L (r + k)).prod ν) := by
    change Integrable (fun z : (Fin (r + k) → ℝ) × (Fin r → ℝ) =>
      K (((joinCoordinates r k).symm z.1).1, z.2) *
        ψ (z.2, ((joinCoordinates r k).symm z.1).2))
      ((transferCoordinateMeasure L (r + k)).prod ν) at hint
    exact hint.congr hfullLiteral
  refine ⟨hraw, ?_⟩
  let F := kernelSpatialTensorLift ν ν τ K ψ
  have hF := (joinCoordinates_measurePreserving μ r k).symm.quasiMeasurePreserving.ae_eq_comp
    (kernelSpatialTensorLift_coeFn ν ν τ K ψ)
  have hU := Lp.coeFn_compMeasurePreserving F (joinCoordinates_measurePreserving μ r k).symm
  have hj' : ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      (fun y => K (((joinCoordinates r k).symm x).1, y) *
        ψ (y, ((joinCoordinates r k).symm x).2)) =ᵐ[ν]
      fun y => transferDFirstBlockIntegrand L ζ r k (intervalDWavefunction r k u) x y := by
    exact Measure.ae_ae_of_ae_prod hfullLiteral
  filter_upwards [hF, hU, hj'] with x hFx hUx hx
  change (unregroupL2 μ r k F) x = _
  exact hUx.trans (hFx.trans (integral_congr_ae hx))

/-- Exact source number coefficient on n=r+k, with existing index casts
eliminated. This is an equality of the actual constructed maps. -/
private theorem wickNumberMap_added (ε : ℝ)
    (A : SymmetricSector (transferIntervalMeasure L) r →L[ℂ]
      SymmetricSector (transferIntervalMeasure L) r) :
    wickNumberMap (transferIntervalMeasure L) ε A (r + k) =
      ((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
        unscaledWickAdded (transferIntervalMeasure L) A k := by
  let μ := transferIntervalMeasure L
  have hTwoCast {i j n : ℕ} (hij : i = j) (hjn : j = n)
      (v : SymmetricSector μ i) :
      (symmetricSectorCast μ hjn).toLinearIsometry.toContinuousLinearMap
        ((symmetricSectorCast μ hij).toLinearIsometry.toContinuousLinearMap v) =
      (symmetricSectorCast μ (hij.trans hjn)).toLinearIsometry.toContinuousLinearMap v := by
    cases hij
    cases hjn
    rfl
  have hTransport {i j : ℕ} (hij : i = j) (v : SymmetricSector μ (r + j)) :
      (symmetricSectorCast μ (congrArg (fun n => r + n) hij)).toLinearIsometry.toContinuousLinearMap
        (unscaledWickAdded μ A i
          ((symmetricSectorCast μ (congrArg (fun n => r + n) hij.symm)).toLinearIsometry.toContinuousLinearMap v)) =
      unscaledWickAdded μ A j v := by
    cases hij
    rfl
  have hn : r ≤ r + k := Nat.le_add_right r k
  have hsub : r + k - r = k := by omega
  have hpn : r + (r + k - r) = r + k := by omega
  have hCoefficient : LLFPSectorCandidate.wickCoefficient ε r r (r + (r + k - r)) =
      ε ^ r * ((r + k).descFactorial r : ℝ) := by
    rw [hpn]
    exact LLFPSectorCandidate.wickCoefficient_number ε r (r + k) hn
  apply ContinuousLinearMap.ext
  intro u
  unfold wickNumberMap wickSectorMap
  rw [dite_eq_left hn]
  simp only [ContinuousLinearMap.comp_apply, wickSectorAdded, smul_apply]
  rw [hCoefficient]
  simp only [map_smul]
  apply congrArg (fun v : SymmetricSector μ (r + k) =>
    (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) • v))
  rw [hTwoCast]
  change (symmetricSectorCast μ (congrArg (fun n => r + n) hsub)).toLinearIsometry.toContinuousLinearMap
      (unscaledWickAdded μ A (r + k - r)
        ((symmetricSectorCast μ (congrArg (fun n => r + n) hsub.symm)).toLinearIsometry.toContinuousLinearMap u)) =
    unscaledWickAdded μ A k u
  exact hTransport hsub u

/-- Raw compression and the actual output-block absorption remove both small
kernel averages in their correct positions, on the SAME symmetric input. -/
private theorem wickIntervalD_raw_output (ε : ℝ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    (wickNumberMap (transferIntervalMeasure L) ε
      (transferCoefficientIntervalDOperator hL ζ r) (r + k) u :
        ProductL2 (transferIntervalMeasure L) (Fin (r + k))) =
      ((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
        symmetrizeL2 (transferIntervalMeasure L)
          (fullTensorLift (transferIntervalMeasure L)
            (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
              (transferKernelDL2 hL ζ r)) k
            (u : ProductL2 (transferIntervalMeasure L) (Fin (r + k)))) := by
  rw [wickNumberMap_added]
  change (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) •
    (unscaledWickAdded (transferIntervalMeasure L)
      (transferCoefficientIntervalDOperator hL ζ r) k u :
      ProductL2 (transferIntervalMeasure L) (Fin (r + k)))) = _
  apply congrArg (fun z : ProductL2 (transferIntervalMeasure L) (Fin (r + k)) =>
    (((ε ^ r * ((r + k).descFactorial r : ℝ) : ℝ) : ℂ) • z))
  change symmetrizeL2 (transferIntervalMeasure L)
    (fullTensorLift (transferIntervalMeasure L)
      (fullSectorExtension (transferIntervalMeasure L)
        (transferCoefficientIntervalDOperator hL ζ r)) k u) = _
  have hc := fullSectorExtension_symmetrizedKernel_eq_raw_compression
    (transferIntervalMeasure L) (transferKernelDL2 hL ζ r)
  change fullSectorExtension (transferIntervalMeasure L)
    (transferCoefficientIntervalDOperator hL ζ r) = _ at hc
  rw [hc]
  exact full_output_symmetrize_absorbs_block_symmetrizations (transferIntervalMeasure L)
    (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (transferKernelDL2 hL ζ r)) k u

/-- The actual completed interval D Wick coefficient, with coefficient-one
increasing-subset integral and no residual factorial. -/
theorem wickIntervalD_coordinate_raw (ε : ℝ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      (wickNumberMap (transferIntervalMeasure L) ε
        (transferCoefficientIntervalDOperator hL ζ r) (r + k) u :
          ProductL2 (transferIntervalMeasure L) (Fin (r + k))) x =
        (ε : ℂ) ^ r * transferDSelectedIntegral L ζ r k (intervalDWavefunction r k u) x := by
  classical
  let μ := transferIntervalMeasure L
  let n := r + k
  let φ := intervalDWavefunction r k u
  let F := fullTensorLift μ
    (integralKernelOperator (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
      (transferKernelDL2 hL ζ r)) k (u : ProductL2 μ (Fin n))
  have ha := transferDFirstBlock_actual hL ζ r k u
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      Integrable (fun z => transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ z.1) z.2)
        ((transferCoordinateMeasure L n).prod (transferCoordinateMeasure L r)) := by
    intro σ
    exact ((coordinatePermutation_measurePreserving μ σ).prod
      (MeasurePreserving.id (transferCoordinateMeasure L r))).integrable_comp_of_integrable ha.1
  have hInt : ∀ᵐ x ∂transferCoordinateMeasure L n,
      ∀ σ : Equiv.Perm (Fin n), Integrable
        (fun y => transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
        (transferCoordinateMeasure L r) := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (hperm σ).prod_right_ae
  have hF : ∀ᵐ x ∂transferCoordinateMeasure L n, ∀ σ : Equiv.Perm (Fin n),
      F (coordinatePermutation σ x) =
        ∫ y, transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y
          ∂transferCoordinateMeasure L r := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae_eq_comp ha.2
  have hout := Lp.coeFn_smul
    (((ε ^ r * (n.descFactorial r : ℝ) : ℝ) : ℂ)) (symmetrizeL2 μ F)
  rw [← wickIntervalD_raw_output hL ζ r k ε u] at hout
  filter_upwards [hInt, hF, (rawSymmetricRepresentative_ae μ n F).symm, hout]
    with x hIx hFx hPx hOut
  intro hx
  have hsubset (s : Set.powersetCard (Fin n) r) : Integrable
      (fun y => transferKernelD L ζ r
        (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
        φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y))
      (transferCoordinateMeasure L r) := by
    let e := (s.val.orderEmbOfFin s.property).toEmbedding
    obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
      (Fin.castAddEmb k : Fin r ↪ Fin n) e (Fin.castAddEmb k).injective e.injective
    have he : permutationSelectedEmbedding r k σ = e := by
      apply Function.Embedding.ext
      intro i
      exact hσ i
    have ht : (fun y => transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y) =
        fun y => transferKernelD L ζ r (x ∘ e, y) *
          φ (selectedCoordinateReplacement e x y) := by
      funext y
      rw [transferDFirstBlockIntegrand_permutation,
        symmetric_wavefunction_selected_replacement r k φ
          (fun τ z => symmetricSectorRepresentative_permutation μ n u τ z), he]
    exact ht ▸ hIx σ
  have hsum : ((n.descFactorial r : ℂ) •
      ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
        ∑ σ : Equiv.Perm (Fin n),
          ∫ y, transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y
            ∂transferCoordinateMeasure L r)) = transferDSelectedIntegral L ζ r k φ x := by
    calc
      _ = ∫ y, (n.descFactorial r : ℂ) •
          ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹ •
            ∑ σ : Equiv.Perm (Fin n),
              transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
            ∂transferCoordinateMeasure L r := by
        rw [integral_smul, integral_smul, integral_finsetSum _ (fun σ _ => hIx σ)]
      _ = ∫ y, ∑ s : Set.powersetCard (Fin n) r,
          transferKernelD L ζ r (x ∘ (s.val.orderEmbOfFin s.property).toEmbedding, y) *
            φ (selectedCoordinateReplacement (s.val.orderEmbOfFin s.property).toEmbedding x y)
            ∂transferCoordinateMeasure L r := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          simp_rw [transferDFirstBlockIntegrand_permutation]
          exact transferKernelD_symmetric_wavefunction_output_average L ζ r k φ
            (fun τ z => symmetricSectorRepresentative_permutation μ n u τ z) x hx y
      _ = _ := integral_finsetSum _ (fun s _ => hsubset s)
  dsimp only [Pi.smul_apply, smul_eq_mul] at hOut
  rw [hOut, hPx]
  unfold rawSymmetricRepresentative
  have heps : ((ε ^ r * (n.descFactorial r : ℝ) : ℝ) : ℂ) =
      (ε : ℂ) ^ r * (n.descFactorial r : ℂ) := by push_cast; rfl
  rw [heps, mul_assoc, ← hsum]
  congr 1
  simp only [smul_eq_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro σ hσ
  have hcoord : x ∘ σ = coordinatePermutation σ x := by
    funext i
    exact (coordinatePermutation_apply σ x i).symm
  rw [hcoord, hFx σ]
end IntervalAction

section PhysicalAction
variable (L : ℝ) [Fact (0 < L)]

/-- SAME physical circle coefficient: an actual D-only constituent of the
existing A+D transfer coefficient, transported by the approved mass-L unitary.
The conclusion is on the ordered chamber only, a.e., not global ordering. -/
theorem wickD_coordinate_raw (ε : ℝ) (ζ : ℂ) (r k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k), StrictMono x →
      physicalTransferWavefunction L (r + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientDOperator L ζ r) (r + k) f) x =
      (ε : ℂ) ^ r * transferDSelectedIntegral L ζ r k
        (physicalTransferWavefunction L (r + k) f) x := by
  let u := circleIntervalSymmetricSectorEquiv L (r + k) f
  have hn := circleInterval_wickNumberMap_isometricConjugate L ε
    (transferCoefficientIntervalDOperator (Fact.out : 0 < L).le ζ r) (r + k) f
  have hw := physicalTransferWavefunction_ae L (r + k)
    (wickNumberMap (volume : Measure (AddCircle L)) ε
      (transferCoefficientDOperator L ζ r) (r + k) f)
  rw [show transferCoefficientDOperator L ζ r =
    isometricConjugateOperator (circleIntervalSymmetricSectorEquiv L r)
      (transferCoefficientIntervalDOperator (Fact.out : 0 < L).le ζ r) from rfl, hn] at hw
  filter_upwards [hw, wickIntervalD_coordinate_raw (Fact.out : 0 < L).le ζ r k ε u]
    with x hx hxA
  intro hmono
  exact hx.trans (hxA hmono)
end PhysicalAction

section SuccessiveIntervals

/-- The literal positive-order D formula, as one integral over the product of
its independent successive intervals. The product Lebesgue measure is not
normalized. The single-input case s=0 is included. -/
def transferDIntervalFormula (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ) : ℂ :=
  Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
    ∑ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
      ∫ y in Set.pi Set.univ
          (transferDInputInterval L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)),
        Complex.exp (Complex.I * ζ *
          ((∑ j, (x ((t.val.orderEmbOfFin t.property) j) - y j) : ℝ) : ℂ)) *
          φ (selectedCoordinateReplacement (t.val.orderEmbOfFin t.property).toEmbedding x y)
        ∂(Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ))

private theorem restrict_transferDInputIntervals (L : ℝ) (s : ℕ)
    (x : Fin (s + 1) → ℝ) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    (transferCoordinateMeasure L (s + 1)).restrict
        (Set.pi Set.univ (transferDInputInterval L x)) =
      (Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (transferDInputInterval L x)) := by
  have hs : Set.pi Set.univ (transferDInputInterval L x) ⊆
      Set.pi Set.univ (fun _ : Fin (s + 1) => Set.Icc (-L / 2) (L / 2)) := by
    intro y hy i hi
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hyLast : x (Fin.last s) < y (Fin.last s) ∧ y (Fin.last s) < L / 2 := by
        simpa only [transferDInputInterval_last, Set.mem_Ioo] using
          (hy (Fin.last s) (Set.mem_univ (Fin.last s)))
      exact ⟨((hxb (Fin.last s)).1.trans hyLast.1).le, hyLast.2.le⟩
    · have hyj : x j.castSucc < y j.castSucc ∧ y j.castSucc < x j.succ := by
        simpa only [transferDInputInterval_castSucc, Set.mem_Ioo] using
          (hy j.castSucc (Set.mem_univ j.castSucc))
      exact ⟨((hxb j.castSucc).1.trans hyj.1).le,
        (hyj.2.trans (hxb j.succ).2).le⟩
  change (Measure.pi fun _ : Fin (s + 1) =>
      (volume : Measure ℝ).restrict (Set.Icc (-L / 2) (L / 2))).restrict _ = _
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict_of_subset hs]

private theorem transferDIntegral_eq_intervals (L : ℝ) (ζ : ℂ) (s : ℕ)
    (x : Fin (s + 1) → ℝ) (hx : StrictMono x)
    (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) (g : (Fin (s + 1) → ℝ) → ℂ) :
    (∫ y, transferKernelD L ζ (s + 1) (x, y) * g y
        ∂transferCoordinateMeasure L (s + 1)) =
      Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in Set.pi Set.univ (transferDInputInterval L x),
          Complex.exp (Complex.I * ζ * ((∑ j, (x j - y j) : ℝ) : ℂ)) * g y
          ∂(Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)) := by
  let B := Set.pi Set.univ (transferDInputInterval L x)
  let q := fun y : Fin (s + 1) → ℝ =>
    Complex.exp (Complex.I * ζ * ((∑ j, (x j - y j) : ℝ) : ℂ)) * g y
  have hB : MeasurableSet B := by
    apply MeasurableSet.univ_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [transferDInputInterval_last]
      exact measurableSet_Ioo
    · rw [transferDInputInterval_castSucc]
      exact measurableSet_Ioo
  have ht (y : Fin (s + 1) → ℝ) :
      transferKernelD L ζ (s + 1) (x, y) * g y =
        Complex.exp (Complex.I * ζ * (L : ℂ) / 2) * B.indicator q y := by
    have ho := transferOrderingD_iff_inputIntervals L x y hx hxb
    have hyiff : y ∈ B ↔ (x, y) ∈ transferOrderingD L (s + 1) := by
      simpa only [B, Set.mem_pi, Set.mem_univ, true_implies] using ho.symm
    by_cases hy : y ∈ B
    · have hz := hyiff.mp hy
      simp only [transferKernelD, Set.indicator_of_mem hz, Set.indicator_of_mem hy,
        transferPhaseD, transferDisplacement, q, mul_assoc]
    · have hz : (x, y) ∉ transferOrderingD L (s + 1) := fun hz => hy (hyiff.mpr hz)
      simp only [transferKernelD, Set.indicator_of_notMem hz, Set.indicator_of_notMem hy,
        zero_mul, mul_zero]
  calc
    _ = ∫ y, Complex.exp (Complex.I * ζ * (L : ℂ) / 2) * B.indicator q y
        ∂transferCoordinateMeasure L (s + 1) :=
      integral_congr_ae (Filter.Eventually.of_forall ht)
    _ = Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
        ∫ y in B, q y ∂transferCoordinateMeasure L (s + 1) := by
      rw [integral_const_mul, integral_indicator hB]
    _ = _ := by rw [restrict_transferDInputIntervals L s x hxb]

/-- All subset terms use the actual successive input intervals, with no hidden
factorial, endpoint or measure scale. This is a pointwise support rewrite after
the actual integrability proof in the Wick action theorem. -/
private theorem transferDSelectedIntegral_eq_intervals (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    transferDSelectedIntegral L ζ (s + 1) k φ x = transferDIntervalFormula L ζ s k φ x := by
  classical
  unfold transferDSelectedIntegral transferDIntervalFormula
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  apply transferDIntegral_eq_intervals L ζ s
    (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
    (hx.comp (t.val.orderEmbOfFin t.property).strictMono)
    (fun i => hxb ((t.val.orderEmbOfFin t.property) i))

/-- Source positive-order D coordinate formula on the SAME physical coefficient.
The statement quantifies arbitrary completed symmetric input, and is a.e. on
the ordered chamber. The epsilon power, final beta endpoint, x-y phase,
subset coefficient one and unnormalized Lebesgue integrals are literal. -/
theorem wickD_coordinate_formula (L : ℝ) [Fact (0 < L)] (ε : ℝ) (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      physicalTransferWavefunction L ((s + 1) + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientDOperator L ζ (s + 1)) ((s + 1) + k) f) x =
        (ε : ℂ) ^ (s + 1) * transferDIntervalFormula L ζ s k
          (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  filter_upwards [wickD_coordinate_raw L ε ζ (s + 1) k f,
    ae_transferCoordinates_mem_Ioo L ((s + 1) + k)] with x hx hxb
  intro hmono
  exact (hx hmono).trans (congrArg (fun z : ℂ => (ε : ℂ) ^ (s + 1) * z)
    (transferDSelectedIntegral_eq_intervals L ζ s k _ x hmono hxb))

end SuccessiveIntervals

section OrdinarySuccessiveIntegrals

/-- Upper endpoints of the D inputs: the next selected output and finally beta.
The lower endpoint is the current selected output. -/
def transferDInputUpper (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ) : Fin (s + 1) → ℝ :=
  Fin.lastCases (L / 2) (fun j => x j.succ)

private theorem transferDInputInterval_eq_upper (L : ℝ) {s : ℕ}
    (x : Fin (s + 1) → ℝ) : transferDInputInterval L x =
      fun i => Set.Ioo (x i) (transferDInputUpper L x i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [transferDInputInterval_last, transferDInputUpper, Fin.lastCases_last]
  · simp only [transferDInputInterval_castSucc, transferDInputUpper, Fin.lastCases_castSucc]

private theorem transferDInputUpper_ge (L : ℝ) {s : ℕ} (x : Fin (s + 1) → ℝ)
    (hx : StrictMono x) (hxb : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    ∀ i, x i ≤ transferDInputUpper L x i := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [transferDInputUpper, Fin.lastCases_last] using (hxb (Fin.last s)).2.le
  · simpa only [transferDInputUpper, Fin.lastCases_castSucc] using
      (hx (show j.castSucc < j.succ by change j.val < j.val + 1; omega)).le

/-- Every actual selected raw D integrand is integrable a.e. in the output.
This extracts the convergence fact used inside the earlier action proof, so
it can be consumed explicitly by the ordinary-interval Fubini characterization. -/
theorem transferD_selected_integrable_ae {L : ℝ} (hL : 0 ≤ L) (ζ : ℂ) (r k : ℕ)
    (u : SymmetricSector (transferIntervalMeasure L) (r + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      ∀ t : Set.powersetCard (Fin (r + k)) r, Integrable
        (fun y => transferKernelD L ζ r (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding, y) *
          symmetricSectorRepresentative (transferIntervalMeasure L) (r + k) u
            (selectedCoordinateReplacement (t.val.orderEmbOfFin t.property).toEmbedding x y))
        (transferCoordinateMeasure L r) := by
  classical
  let μ := transferIntervalMeasure L
  let φ := intervalDWavefunction r k u
  have hactual := (transferDFirstBlock_actual hL ζ r k u).1
  have hs : ∀ᵐ x ∂transferCoordinateMeasure L (r + k),
      ∀ σ : Equiv.Perm (Fin (r + k)), Integrable
        (fun y => transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y)
        (transferCoordinateMeasure L r) := by
    apply Filter.eventually_all.mpr
    intro σ
    exact (((coordinatePermutation_measurePreserving μ σ).prod
      (MeasurePreserving.id (transferCoordinateMeasure L r))).integrable_comp_of_integrable hactual).prod_right_ae
  filter_upwards [hs] with x hx
  intro t
  let e := (t.val.orderEmbOfFin t.property).toEmbedding
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair
    (Fin.castAddEmb k : Fin r ↪ Fin (r + k)) e (Fin.castAddEmb k).injective e.injective
  have he : permutationSelectedEmbedding r k σ = e := by
    apply Function.Embedding.ext
    intro i
    exact hσ i
  have ht : (fun y => transferDFirstBlockIntegrand L ζ r k φ (coordinatePermutation σ x) y) =
      fun y => transferKernelD L ζ r (x ∘ e, y) * φ (selectedCoordinateReplacement e x y) := by
    funext y
    rw [transferDFirstBlockIntegrand_permutation,
      symmetric_wavefunction_selected_replacement r k φ
        (fun τ z => symmetricSectorRepresentative_permutation μ (r + k) u τ z), he]
  exact ht ▸ hx σ

/-- The actual positive-order subset phase/wavefunction, before the free phase. -/
def transferDSelectedPhaseIntegrand (L : ℝ) (ζ : ℂ) {r n : ℕ}
    (φ : (Fin n → ℝ) → ℂ) (e : Fin r ↪ Fin n) (x : Fin n → ℝ) (y : Fin r → ℝ) : ℂ :=
  Complex.exp (Complex.I * ζ * ((∑ j, (x (e j) - y j) : ℝ) : ℂ)) *
    φ (selectedCoordinateReplacement e x y)

private theorem transferD_phase_integrableOn {L : ℝ} (ζ : ℂ) (s : ℕ)
    {n : ℕ} (φ : (Fin n → ℝ) → ℂ) (e : Fin (s + 1) ↪ Fin n) (x : Fin n → ℝ)
    (hx : StrictMono (x ∘ e))
    (hxb : ∀ i, -L / 2 < x (e i) ∧ x (e i) < L / 2)
    (hi : Integrable (fun y => transferKernelD L ζ (s + 1) (x ∘ e, y) *
        φ (selectedCoordinateReplacement e x y)) (transferCoordinateMeasure L (s + 1))) :
    Integrable (transferDSelectedPhaseIntegrand L ζ φ e x)
      (Measure.pi fun i : Fin (s + 1) => (volume : Measure ℝ).restrict
        (Set.Ioo (x (e i)) (transferDInputUpper L (x ∘ e) i))) := by
  let B := Set.pi Set.univ (transferDInputInterval L (x ∘ e))
  let C := Complex.exp (Complex.I * ζ * (L : ℂ) / 2)
  let q := transferDSelectedPhaseIntegrand L ζ φ e x
  have hB : MeasurableSet B := by
    dsimp only [B]
    rw [transferDInputInterval_eq_upper]
    exact MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)
  have heq : (fun y => transferKernelD L ζ (s + 1) (x ∘ e, y) *
      φ (selectedCoordinateReplacement e x y)) = fun y => C * B.indicator q y := by
    funext y
    have ho := transferOrderingD_iff_inputIntervals L (x ∘ e) y hx hxb
    have hyiff : y ∈ B ↔ (x ∘ e, y) ∈ transferOrderingD L (s + 1) := by
      simpa only [B, Set.mem_pi, Set.mem_univ, true_implies] using ho.symm
    by_cases hy : y ∈ B
    · have hz := hyiff.mp hy
      simp only [transferKernelD, Set.indicator_of_mem hz, Set.indicator_of_mem hy,
        transferPhaseD, transferDisplacement, C, q, transferDSelectedPhaseIntegrand,
        Function.comp_apply, mul_assoc]
    · have hz : (x ∘ e, y) ∉ transferOrderingD L (s + 1) := fun hz => hy (hyiff.mpr hz)
      simp only [transferKernelD, Set.indicator_of_notMem hz, Set.indicator_of_notMem hy,
        zero_mul, mul_zero]
  have hmult : Integrable (fun y => C * B.indicator q y) (transferCoordinateMeasure L (s + 1)) :=
    heq ▸ hi
  have hq : Integrable (B.indicator q) (transferCoordinateMeasure L (s + 1)) :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Complex.exp_ne_zero _)) _).mp hmult
  have hqB := (integrable_indicator_iff hB).mp hq
  change Integrable q ((transferCoordinateMeasure L (s + 1)).restrict B) at hqB
  rw [restrict_transferDInputIntervals L s (x ∘ e) hxb] at hqB
  change Integrable q ((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict B) at hqB
  dsimp only [B] at hqB
  rw [transferDInputInterval_eq_upper, Measure.restrict_pi_pi] at hqB
  exact hqB

/-- The literal manuscript D formula written with successive ordinary interval
integrals, in the source order first selected output→next selected output→beta. -/
def transferDOrdinaryFormula (L : ℝ) (ζ : ℂ) (s k : ℕ)
    (φ : (Fin ((s + 1) + k) → ℝ) → ℂ) (x : Fin ((s + 1) + k) → ℝ) : ℂ :=
  Complex.exp (Complex.I * ζ * (L : ℂ) / 2) *
    ∑ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
      successiveOrdinaryIntervalIntegral (s + 1)
        (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
        (transferDInputUpper L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
        (transferDSelectedPhaseIntegrand L ζ φ (t.val.orderEmbOfFin t.property).toEmbedding x)

/-- For the SAME physical input, actual restricted-product convergence,
all-stage successive convergence and the exact product→ordinary characterization
hold a.e. on the source ordered chamber. No separated-product assumption. -/
theorem transferD_ordinary_integrability_characterization (L : ℝ) [Fact (0 < L)]
    (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      (∀ t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1),
        Integrable (transferDSelectedPhaseIntegrand L ζ
          (physicalTransferWavefunction L ((s + 1) + k) f)
          (t.val.orderEmbOfFin t.property).toEmbedding x)
          (Measure.pi fun i : Fin (s + 1) => (volume : Measure ℝ).restrict
            (Set.Ioo (x ((t.val.orderEmbOfFin t.property) i))
              (transferDInputUpper L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding) i))) ∧
        SuccessiveIntervalIntegrable (s + 1)
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
          (transferDInputUpper L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
          (transferDSelectedPhaseIntegrand L ζ (physicalTransferWavefunction L ((s + 1) + k) f)
            (t.val.orderEmbOfFin t.property).toEmbedding x)) ∧
      transferDIntervalFormula L ζ s k (physicalTransferWavefunction L ((s + 1) + k) f) x =
        transferDOrdinaryFormula L ζ s k (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  let u := circleIntervalSymmetricSectorEquiv L ((s + 1) + k) f
  filter_upwards [transferD_selected_integrable_ae (Fact.out : 0 < L).le ζ (s + 1) k u,
    ae_transferCoordinates_mem_Ioo L ((s + 1) + k)] with x hxI hxb
  intro hmono
  have ht (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :=
    transferD_phase_integrableOn ζ s (physicalTransferWavefunction L ((s + 1) + k) f)
      (t.val.orderEmbOfFin t.property).toEmbedding x
      (hmono.comp (t.val.orderEmbOfFin t.property).strictMono)
      (fun i => hxb ((t.val.orderEmbOfFin t.property) i)) (hxI t)
  have hF (t : Set.powersetCard (Fin ((s + 1) + k)) (s + 1)) :=
    successiveOrdinaryIntervalIntegral_fubini (s + 1)
      (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding)
      (transferDInputUpper L (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))
      (transferDSelectedPhaseIntegrand L ζ (physicalTransferWavefunction L ((s + 1) + k) f)
        (t.val.orderEmbOfFin t.property).toEmbedding x)
      (transferDInputUpper_ge L _ (hmono.comp (t.val.orderEmbOfFin t.property).strictMono)
        (fun i => hxb ((t.val.orderEmbOfFin t.property) i))) (ht t)
  refine ⟨fun t => ⟨ht t, (hF t).1⟩, ?_⟩
  unfold transferDIntervalFormula transferDOrdinaryFormula
  congr 1
  apply Finset.sum_congr rfl
  intro t htm
  change (∫ y, transferDSelectedPhaseIntegrand L ζ
      (physicalTransferWavefunction L ((s + 1) + k) f)
      (t.val.orderEmbOfFin t.property).toEmbedding x y
      ∂((Measure.pi fun _ : Fin (s + 1) => (volume : Measure ℝ)).restrict
        (Set.pi Set.univ (transferDInputInterval L
          (x ∘ (t.val.orderEmbOfFin t.property).toEmbedding))))) = _
  rw [transferDInputInterval_eq_upper, Measure.restrict_pi_pi]
  exact (hF t).2.symm

/-- Final source ordinary-interval D action on the SAME physical coefficient.
All convergence/section/Fubini facts are concluded separately above and consumed
here; no external quantum transfer identification is assumed. -/
theorem wickD_coordinate_formula_successive (L : ℝ) [Fact (0 < L)]
    (ε : ℝ) (ζ : ℂ) (s k : ℕ)
    (f : SymmetricSector (volume : Measure (AddCircle L)) ((s + 1) + k)) :
    ∀ᵐ x ∂transferCoordinateMeasure L ((s + 1) + k), StrictMono x →
      physicalTransferWavefunction L ((s + 1) + k)
        (wickNumberMap (volume : Measure (AddCircle L)) ε
          (transferCoefficientDOperator L ζ (s + 1)) ((s + 1) + k) f) x =
        (ε : ℂ) ^ (s + 1) * transferDOrdinaryFormula L ζ s k
          (physicalTransferWavefunction L ((s + 1) + k) f) x := by
  filter_upwards [wickD_coordinate_formula L ε ζ s k f,
    transferD_ordinary_integrability_characterization L ζ s k f] with x hx hF
  intro hmono
  exact (hx hmono).trans (congrArg (fun z : ℂ => (ε : ℂ) ^ (s + 1) * z) (hF hmono).2)
end OrdinarySuccessiveIntegrals
end LiebLiniger.FixedPeriod.Quantum
