import LiebLiniger.FixedPeriod.Quantum.TransferSymbolSeries
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelAction
import LiebLiniger.FixedPeriod.Quantum.IntegralKernelHilbertSchmidt
import LiebLiniger.FixedPeriod.Quantum.CircleIntervalSectors
import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientOperator

/-! The SAME physical symbol paired with literal unsymmetrized transfer kernels.
Both averages are removed only against proved invariant pure tensor tests.
No Volterra trace identity is assumed or defined here. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
section KernelPermutations
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem permutationL2_coeFn (σ : Equiv.Perm ι) (f : ProductL2 μ ι) :
    (permutationL2 μ σ f : (ι → X) → ℂ) =ᵐ[Measure.pi (fun _ : ι => μ)]
      fun x => f (coordinatePermutation σ x) :=
  Lp.coeFn_compMeasurePreserving f (coordinatePermutation_measurePreserving μ σ)

private theorem kernelPermutationL2_coeFn
    (σ : Equiv.Perm ι × Equiv.Perm κ) (K : KernelL2 (ι := ι) (κ := κ) μ) :
    (kernelPermutationL2 μ σ K : ((ι → X) × (κ → X)) → ℂ) =ᵐ[
      (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)]
      fun z => K (coordinatePermutation σ.1 z.1, coordinatePermutation σ.2 z.2) :=
  Lp.coeFn_compMeasurePreserving K
    ((coordinatePermutation_measurePreserving μ σ.1).prod
      (coordinatePermutation_measurePreserving μ σ.2))

/-- Actual separate coordinate permutations act on each separated L² factor. -/
theorem kernelPermutationL2_separated
    (σ : Equiv.Perm ι × Equiv.Perm κ) (f : ProductL2 μ ι) (g : ProductL2 μ κ) :
    kernelPermutationL2 μ σ
        (separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ) f g) =
      separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
        (permutationL2 μ σ.1 f) (permutationL2 μ σ.2 g) := by
  let ν := Measure.pi fun _ : ι => μ
  let τ := Measure.pi fun _ : κ => μ
  have hp := ((coordinatePermutation_measurePreserving μ σ.1).prod
    (coordinatePermutation_measurePreserving μ σ.2)).quasiMeasurePreserving.ae_eq_comp
      (separatedL2_coeFn ν τ f g)
  have hf := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := τ)).ae_eq_comp
    (permutationL2_coeFn μ σ.1 f)
  have hg := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := τ)).ae_eq_comp
    (permutationL2_coeFn μ σ.2 g)
  apply Lp.ext
  filter_upwards [kernelPermutationL2_coeFn μ σ (separatedL2 ν τ f g), hp,
    separatedL2_coeFn ν τ (permutationL2 μ σ.1 f) (permutationL2 μ σ.2 g),
    hf, hg] with z hleft hp hright hf hg
  dsimp only [Function.comp_apply, Prod.map] at hp hf hg
  rw [hleft, hp, hright, hf, hg]

/-- Conjugation commutes with the actual permutation pullback in the L² quotient. -/
theorem permutationL2_conjugate (σ : Equiv.Perm ι) (f : ProductL2 μ ι) :
    permutationL2 μ σ (conjugateL2 (Measure.pi fun _ : ι => μ) f) =
      conjugateL2 (Measure.pi fun _ : ι => μ) (permutationL2 μ σ f) := by
  let ν := Measure.pi fun _ : ι => μ
  have hp := (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae_eq_comp
    (conjugateL2_coeFn ν f)
  apply Lp.ext
  filter_upwards [permutationL2_coeFn μ σ (conjugateL2 ν f), hp,
    conjugateL2_coeFn ν (permutationL2 μ σ f), permutationL2_coeFn μ σ f]
    with x hl hp hr hf
  dsimp only [Function.comp_apply] at hp
  rw [hl, hp, hr, hf]

/-- Both blocks of the pure-product pairing test are genuinely invariant. -/
theorem kernelPermutationL2_pure_pairing_test
    (σ : Equiv.Perm ι × Equiv.Perm κ) (v u : Lp ℂ 2 μ) :
    kernelPermutationL2 μ σ
      (separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
        (pureTensorL2 (ι := ι) μ v)
        (conjugateL2 (Measure.pi fun _ : κ => μ) (pureTensorL2 (ι := κ) μ u))) =
    separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
      (pureTensorL2 (ι := ι) μ v)
      (conjugateL2 (Measure.pi fun _ : κ => μ) (pureTensorL2 (ι := κ) μ u)) := by
  rw [kernelPermutationL2_separated, permutationL2_conjugate,
    permutationL2_pureTensorL2, permutationL2_pureTensorL2]

/-- The actual normalized two-sided average drops only against an invariant test. -/
theorem inner_symmetrizeKernelL2_of_fixed
    (w K : KernelL2 (ι := ι) (κ := κ) μ)
    (hw : ∀ σ : Equiv.Perm ι × Equiv.Perm κ, kernelPermutationL2 μ σ w = w) :
    inner ℂ w (symmetrizeKernelL2 μ K) = inner ℂ w K := by
  have hσ (σ : Equiv.Perm ι × Equiv.Perm κ) :
      inner ℂ w (kernelPermutationL2 μ σ K) = inner ℂ w K := by
    have h := (kernelPermutationL2 μ σ).inner_map_map w K
    rw [hw σ] at h
    exact h
  rw [symmetrizeKernelL2_apply, inner_smul_right, inner_sum]
  simp only [hσ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card (Equiv.Perm ι × Equiv.Perm κ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Literal pure tensor pairings discard both kernel symmetrizations. -/
theorem inner_symmetrizeKernelL2_pure_pairing
    (K : KernelL2 (ι := ι) (κ := κ) μ) (v u : Lp ℂ 2 μ) :
    inner ℂ
      (separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
        (pureTensorL2 (ι := ι) μ v)
        (conjugateL2 (Measure.pi fun _ : κ => μ) (pureTensorL2 (ι := κ) μ u)))
      (symmetrizeKernelL2 μ K) =
    inner ℂ
      (separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
        (pureTensorL2 (ι := ι) μ v)
        (conjugateL2 (Measure.pi fun _ : κ => μ) (pureTensorL2 (ι := κ) μ u))) K :=
  inner_symmetrizeKernelL2_of_fixed μ _ K
    (fun σ => kernelPermutationL2_pure_pairing_test μ σ v u)
end KernelPermutations

section PureProductIntegrals
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The literal source scalar pairing of an unsymmetrized kernel with pure products. -/
def pureProductKernelIntegrand (K : ((ι → X) × (κ → X)) → ℂ)
    (v u : Lp ℂ 2 μ) (z : (ι → X) × (κ → X)) : ℂ :=
  conj (∏ i, v (z.1 i)) * K z * ∏ i, u (z.2 i)

private theorem kernelPairingIntegrand_pure_ae
    (K : ((ι → X) × (κ → X)) → ℂ)
    (hK : MemLp K 2 ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)))
    (v u : Lp ℂ 2 μ) :
    kernelPairingIntegrand (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
      (hK.toLp K) (pureTensorL2 (ι := κ) μ u) (pureTensorL2 (ι := ι) μ v) =ᵐ[
        (Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)]
      pureProductKernelIntegrand μ K v u := by
  let ν := Measure.pi fun _ : ι => μ
  let τ := Measure.pi fun _ : κ => μ
  have hv := (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := τ)).ae_eq_comp
    (coeFn_pureTensorL2 (ι := ι) μ v)
  have hu := (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := τ)).ae_eq_comp
    (coeFn_pureTensorL2 (ι := κ) μ u)
  filter_upwards [hK.coeFn_toLp, hv, hu] with z hKz hvz huz
  dsimp only [Function.comp_apply] at hvz huz
  unfold kernelPairingIntegrand pureProductKernelIntegrand
  rw [hKz, hvz, huz]

/-- Earned absolute integrability, from the genuine L² kernel and L² pure factors. -/
theorem integrable_pureProductKernelIntegrand
    (K : ((ι → X) × (κ → X)) → ℂ)
    (hK : MemLp K 2 ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)))
    (v u : Lp ℂ 2 μ) :
    Integrable (pureProductKernelIntegrand μ K v u)
      ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)) :=
  (integrable_kernelPairingIntegrand _ _ (hK.toLp K)
    (pureTensorL2 (ι := κ) μ u) (pureTensorL2 (ι := ι) μ v)).congr
    (kernelPairingIntegrand_pure_ae μ K hK v u)

/-- Literal kernel integral, after the weighted integrability and AE representatives. -/
theorem inner_pure_pairing_toLp_eq_integral
    (K : ((ι → X) × (κ → X)) → ℂ)
    (hK : MemLp K 2 ((Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ)))
    (v u : Lp ℂ 2 μ) :
    inner ℂ
      (separatedL2 (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : κ => μ)
        (pureTensorL2 (ι := ι) μ v)
        (conjugateL2 (Measure.pi fun _ : κ => μ) (pureTensorL2 (ι := κ) μ u)))
      (hK.toLp K) =
    ∫ z, pureProductKernelIntegrand μ K v u z
      ∂(Measure.pi fun _ : ι => μ).prod (Measure.pi fun _ : κ => μ) := by
  have hi := integrable_pureProductKernelIntegrand μ K hK v u
  rw [← inner_integralKernelOperator, inner_integralKernelOperator_eq_integral]
  exact integral_congr_ae (kernelPairingIntegrand_pure_ae μ K hK v u)
end PureProductIntegrals

section PhysicalIntegral
variable (L : ℝ) [Fact (0 < L)]

/-- Repeated tensors of the SAME one-body field are transported without a factor. -/
theorem circleIntervalSymmetricSectorEquiv_pure (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    circleIntervalSymmetricSectorEquiv L r
      (pureSymmetricTensor (volume : Measure (AddCircle L)) r u) =
    pureSymmetricTensor (transferIntervalMeasure L) r (circleIntervalL2Equiv L u) := by
  apply Subtype.ext
  change circleIntervalProductL2Equiv L r
    (pureTensorL2 (ι := Fin r) (volume : Measure (AddCircle L)) u) =
      pureTensorL2 (ι := Fin r) (transferIntervalMeasure L) (circleIntervalL2Equiv L u)
  simpa only [mixedTensorL2_diagonal] using
    circleIntervalProductL2Equiv_mixedTensor L r (fun _ => u)

theorem physicalIntervalSectorInclusion_pure (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalIntervalSectorInclusion L r
      (pureSymmetricTensor (volume : Measure (AddCircle L)) r u) =
    pureTensorL2 (ι := Fin r) (transferIntervalMeasure L) (circleIntervalL2Equiv L u) :=
  congrArg Subtype.val (circleIntervalSymmetricSectorEquiv_pure L r u)

/-- Both symmetrizations drop against the actual transported pure tensor test. -/
theorem wickKernelPolynomial_transferCoefficient_eq_raw_pairing (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    wickKernelPolynomial (volume : Measure (AddCircle L))
      (transferCoefficientOperator L ζ r) u =
    inner ℂ
      (separatedL2 (transferCoordinateMeasure L r) (transferCoordinateMeasure L r)
        (pureTensorL2 (ι := Fin r) (transferIntervalMeasure L) (circleIntervalL2Equiv L u))
        (conjugateL2 (transferCoordinateMeasure L r)
          (pureTensorL2 (ι := Fin r) (transferIntervalMeasure L) (circleIntervalL2Equiv L u))))
      (transferCoefficientRawKernelL2 (Fact.out : 0 < L).le ζ r) := by
  unfold wickKernelPolynomial
  rw [transferCoefficientOperator_inner_eq_kernel,
    physicalIntervalSectorInclusion_pure, transferCoefficientKernelL2]
  exact inner_symmetrizeKernelL2_pure_pairing (transferIntervalMeasure L) _ _ _

/-- The actual potential appears in the same centered-interval coordinates as Volterra. -/
def transferRawSymbolIntegrand (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    TransferCoordinate r × TransferCoordinate r → ℂ :=
  pureProductKernelIntegrand (transferIntervalMeasure L)
    (transferKernelA L ζ r + transferKernelD L ζ r)
    (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u)

theorem integrable_transferKernelA_pureProduct (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelA L ζ r)
      (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u)) (transferKernelMeasure L r) :=
  integrable_pureProductKernelIntegrand (transferIntervalMeasure L) _
    (memLp_transferKernelA (Fact.out : 0 < L).le ζ r) _ _

theorem integrable_transferKernelD_pureProduct (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelD L ζ r)
      (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u)) (transferKernelMeasure L r) :=
  integrable_pureProductKernelIntegrand (transferIntervalMeasure L) _
    (memLp_transferKernelD (Fact.out : 0 < L).le ζ r) _ _

theorem integrable_transferRawSymbolIntegrand (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Integrable (transferRawSymbolIntegrand L ζ r u) (transferKernelMeasure L r) :=
  integrable_pureProductKernelIntegrand (transferIntervalMeasure L) _
    ((memLp_transferKernelA (Fact.out : 0 < L).le ζ r).add
      (memLp_transferKernelD (Fact.out : 0 < L).le ζ r)) _ _

/-- Exact positive-degree source coefficient, with no trace identity as a premise. -/
theorem transferSymbolCoefficient_eq_raw_integral (ζ : ℂ) {r : ℕ} (hr : 0 < r)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolCoefficient L ζ r u =
      ∫ z, transferRawSymbolIntegrand L ζ r u z ∂transferKernelMeasure L r := by
  rw [transferSymbolCoefficient, if_neg hr.ne', wickKernelPolynomial_transferCoefficient_eq_raw_pairing]
  have hi := inner_pure_pairing_toLp_eq_integral (ι := Fin r) (κ := Fin r)
    (transferIntervalMeasure L) (transferCoefficientRawKernel L ζ r)
    (memLp_transferCoefficientRawKernel (Fact.out : 0 < L).le ζ r)
    (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u)
  simpa only [transferCoefficientRawKernelL2, transferCoefficientRawKernel, if_neg hr.ne',
    transferRawSymbolIntegrand] using hi

/-- Both individual ordered kernels are integrable before distributing their sum. -/
theorem transferRawSymbolIntegral_eq_add (ζ : ℂ) (r : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (∫ z, transferRawSymbolIntegrand L ζ r u z ∂transferKernelMeasure L r) =
      (∫ z, pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelA L ζ r)
        (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u) z ∂transferKernelMeasure L r) +
      ∫ z, pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelD L ζ r)
        (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u) z ∂transferKernelMeasure L r := by
  have he : transferRawSymbolIntegrand L ζ r u = fun z =>
      pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelA L ζ r)
        (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u) z +
      pureProductKernelIntegrand (transferIntervalMeasure L) (transferKernelD L ζ r)
        (circleIntervalL2Equiv L u) (circleIntervalL2Equiv L u) z := by
    funext z
    unfold transferRawSymbolIntegrand pureProductKernelIntegrand
    simp only [Pi.add_apply]
    ring
  rw [he]
  exact integral_add (integrable_transferKernelA_pureProduct L ζ r u)
    (integrable_transferKernelD_pureProduct L ζ r u)

/-- Source-facing sum of the two literal ordered-kernel integrals. -/
theorem transferSymbolCoefficient_eq_raw_kernel_integrals (ζ : ℂ) {r : ℕ} (hr : 0 < r)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolCoefficient L ζ r u =
      (∫ z, (∏ i : Fin r, conj (circleIntervalL2Equiv L u (z.1 i))) *
        transferKernelA L ζ r z * (∏ i : Fin r, circleIntervalL2Equiv L u (z.2 i))
          ∂transferKernelMeasure L r) +
      ∫ z, (∏ i : Fin r, conj (circleIntervalL2Equiv L u (z.1 i))) *
        transferKernelD L ζ r z * (∏ i : Fin r, circleIntervalL2Equiv L u (z.2 i))
          ∂transferKernelMeasure L r := by
  rw [transferSymbolCoefficient_eq_raw_integral L ζ hr, transferRawSymbolIntegral_eq_add]
  simp only [pureProductKernelIntegrand, map_prod]

/-- Genuine complex Fubini representation, earned by product integrability. -/
theorem transferSymbolCoefficient_eq_iterated_raw_integral (ζ : ℂ) {r : ℕ} (hr : 0 < r)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolCoefficient L ζ r u =
      ∫ x, ∫ y, transferRawSymbolIntegrand L ζ r u (x, y)
        ∂transferCoordinateMeasure L r ∂transferCoordinateMeasure L r := by
  rw [transferSymbolCoefficient_eq_raw_integral L ζ hr]
  exact integral_prod _ (integrable_transferRawSymbolIntegrand L ζ r u)

/-- The source's vacuum is retained separately from all positive-degree kernels. -/
theorem transferSymbolCoefficient_vacuum (ζ : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    transferSymbolCoefficient L ζ 0 u = 2 * Complex.cos (ζ * (L : ℂ) / 2) := rfl
end PhysicalIntegral

end LiebLiniger.FixedPeriod.Quantum
