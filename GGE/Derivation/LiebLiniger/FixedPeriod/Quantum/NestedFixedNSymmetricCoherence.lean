import LiebLiniger.FixedPeriod.Quantum.WickTensorComposition
import LiebLiniger.FixedPeriod.Quantum.SymmetricBlockPolarization

/-! Concrete spatial symmetrizer coherence used in the two-stage nested-mode
coefficient calculation. Source-only author candidate, not a matrix marginal
premise and not a replacement physical representation. -/
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The genuine first-block spatial symmetrizer lift is selfadjoint, proved
on arbitrary elementary families using the existing actual tensor adjoint. -/
theorem fullTensorLift_symmetrizer_adjoint (p k : ℕ) :
    (fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k).adjoint =
      fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k := by
  apply wickContinuousLinearMap_ext_mixed μ
  intro v
  let v₁ : Fin p → Lp ℂ 2 μ := fun i => v (Fin.castAdd k i)
  let v₂ : Fin k → Lp ℂ 2 μ := fun i => v (Fin.natAdd p i)
  have hv : v = tensorFamilyAppend μ v₁ v₂ := by
    rw [tensorFamilyAppend_eq_finAppend]
    exact Fin.append_castAdd_natAdd.symm
  have hm : mixedTensorL2 μ v = unregroupL2 μ p k
      (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
        (mixedTensorL2 μ v₁) (mixedTensorL2 μ v₂)) := by
    rw [wickUnregroup_mixed, hv]
  have hS : (symmetrizeL2 (ι := Fin p) μ).adjoint = symmetrizeL2 μ :=
    (symmetrizeL2_isSymmetric (ι := Fin p) μ).clm_adjoint_eq
  rw [hm, fullTensorLift_adjoint_separated, fullTensorLift_separated, hS]

/-- Global symmetrization absorbs a genuine inner first-block symmetrization.
All kernels lie in the actual spatial L² and the claim includes p=0 or k=0.
This removes the intermediate projection in one bracketing of the physical
three-block multiplication, rather than assuming associativity. -/
theorem symmetricSectorProjection_fullTensorLift_symmetrizer (p k : ℕ)
    (f : ProductL2 μ (Fin (p + k))) :
    symmetricSectorProjection μ (p + k)
      (fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k f) =
      symmetricSectorProjection μ (p + k) f := by
  apply ext_inner_left ℂ
  intro z
  change inner ℂ (z : ProductL2 μ (Fin (p + k)))
      (symmetrizeL2 μ (fullTensorLift μ (symmetrizeL2 (ι := Fin p) μ) k f)) =
    inner ℂ (z : ProductL2 μ (Fin (p + k))) (symmetrizeL2 μ f)
  rw [inner_symmetricSector_symmetrize, inner_symmetricSector_symmetrize,
    ← ContinuousLinearMap.adjoint_inner_left, fullTensorLift_symmetrizer_adjoint,
    fullTensorLift_symmetrizer_on_symmetric]

/-- Actual spatial product followed by global orthogonal symmetrization. -/
def nestedSpatialSymmetricJoin (p k : ℕ) (f : ProductL2 μ (Fin p)) :
    ProductL2 μ (Fin k) →L[ℂ] SymmetricSector μ (p + k) :=
  symmetricSectorProjection μ (p + k) ∘L
    (unregroupL2 μ p k).toContinuousLinearMap ∘L
      wickSeparatedRight (sectorMeasure μ p) (sectorMeasure μ k) f

private lemma nestedSpatialSymmetricJoin_mixed_permutation (p k : ℕ)
    (u : Fin p → Lp ℂ 2 μ) (v : Fin k → Lp ℂ 2 μ) (σ : Equiv.Perm (Fin k)) :
    nestedSpatialSymmetricJoin μ p k (mixedTensorL2 μ u)
        (mixedTensorL2 μ (fun i => v (σ i))) =
      nestedSpatialSymmetricJoin μ p k (mixedTensorL2 μ u) (mixedTensorL2 μ v) := by
  change symmetricSectorProjection μ (p + k)
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
        (mixedTensorL2 μ u) (mixedTensorL2 μ (fun i => v (σ i))))) = _
  rw [wickUnregroup_mixed]
  change symmetricTensorContinuousMultilinear μ (p + k)
      (tensorFamilyAppend μ u (fun i => v (σ i))) =
    symmetricSectorProjection μ (p + k)
      (unregroupL2 μ p k (separatedL2 (sectorMeasure μ p) (sectorMeasure μ k)
        (mixedTensorL2 μ u) (mixedTensorL2 μ v)))
  rw [wickUnregroup_mixed]
  exact symmetricTensor_append_permutation μ p k (Equiv.refl _) σ u v

/-- Global symmetrization also absorbs the actual second-block projection.
Both factor kernels are arbitrary L² vectors: this is proved by genuine
spatial density, not by assuming a tensor/Fock factorization. -/
theorem nestedSpatialSymmetricJoin_symmetrize_right (p k : ℕ)
    (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin k)) :
    nestedSpatialSymmetricJoin μ p k f (symmetrizeL2 μ g) =
      nestedSpatialSymmetricJoin μ p k f g := by
  have hfixed (u : Fin p → Lp ℂ 2 μ) :
      (nestedSpatialSymmetricJoin μ p k (mixedTensorL2 μ u)).comp
          (symmetrizeL2 (ι := Fin k) μ) =
        nestedSpatialSymmetricJoin μ p k (mixedTensorL2 μ u) := by
    apply wickContinuousLinearMap_ext_mixed μ
    intro v
    change nestedSpatialSymmetricJoin μ p k (mixedTensorL2 μ u)
      (symmetrizeL2 μ (mixedTensorL2 μ v)) = _
    rw [symmetrizeL2_apply, map_smul, map_sum]
    simp_rw [permutationL2_mixedTensorL2,
      nestedSpatialSymmetricJoin_mixed_permutation]
    have hc : (Fintype.card (Equiv.Perm (Fin k)) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_smul, inv_mul_cancel₀ hc, one_smul]
  let T : ProductL2 μ (Fin p) →L[ℂ] SymmetricSector μ (p + k) :=
    symmetricSectorProjection μ (p + k) ∘L
      (unregroupL2 μ p k).toContinuousLinearMap ∘L
        wickSeparatedLeft (sectorMeasure μ p) (sectorMeasure μ k) (symmetrizeL2 μ g)
  let S : ProductL2 μ (Fin p) →L[ℂ] SymmetricSector μ (p + k) :=
    symmetricSectorProjection μ (p + k) ∘L
      (unregroupL2 μ p k).toContinuousLinearMap ∘L
        wickSeparatedLeft (sectorMeasure μ p) (sectorMeasure μ k) g
  have hTS : T = S := by
    apply wickContinuousLinearMap_ext_mixed μ
    intro u
    exact congrArg (fun A : ProductL2 μ (Fin k) →L[ℂ] SymmetricSector μ (p + k) => A g)
      (hfixed u)
  exact congrArg (fun A : ProductL2 μ (Fin p) →L[ℂ] SymmetricSector μ (p + k) => A f) hTS

private lemma nestedProductCast_symmetrize {a b : ℕ} (hab : a = b)
    (f : ProductL2 μ (Fin a)) :
    productL2Cast μ hab (symmetrizeL2 μ f) = symmetrizeL2 μ (productL2Cast μ hab f) := by
  subst b
  rfl

/-- The two physical three-block bracketings agree when the first block is
an actual pure symmetric power. The other factors are arbitrary symmetric
spatial states; the inner projections are removed by the previous genuine
absorption theorems. This uses the checked complete spatial associativity. -/
theorem nestedSpatialSymmetricJoin_assoc_pure_left (p q r : ℕ)
    (u : Lp ℂ 2 μ) (g : SymmetricSector μ q) (h : SymmetricSector μ r) :
    (nestedSpatialSymmetricJoin μ (p + q) r
        (nestedSpatialSymmetricJoin μ p q (pureTensorL2 (ι := Fin p) μ u)
          (g : ProductL2 μ (Fin q)) : ProductL2 μ (Fin (p + q)))
        (h : ProductL2 μ (Fin r)) : ProductL2 μ (Fin ((p + q) + r))) =
      productL2Cast μ (Nat.add_assoc p q r).symm
        (nestedSpatialSymmetricJoin μ p (q + r) (pureTensorL2 (ι := Fin p) μ u)
          (nestedSpatialSymmetricJoin μ q r (g : ProductL2 μ (Fin q))
            (h : ProductL2 μ (Fin r)) : ProductL2 μ (Fin (q + r))) :
          ProductL2 μ (Fin (p + (q + r)))) := by
  let y : ProductL2 μ (Fin (q + r)) :=
    unregroupL2 μ q r (separatedL2 (sectorMeasure μ q) (sectorMeasure μ r)
      (g : ProductL2 μ (Fin q)) (h : ProductL2 μ (Fin r)))
  let w : ProductL2 μ (Fin ((p + q) + r)) :=
    unregroupL2 μ (p + q) r (separatedL2 (sectorMeasure μ (p + q)) (sectorMeasure μ r)
      (wickFullLeftInsertion μ p q u (g : ProductL2 μ (Fin q)))
      (h : ProductL2 μ (Fin r)))
  have hraw : productL2Cast μ (Nat.add_assoc p q r).symm
      (wickFullLeftInsertion μ p (q + r) u y) = w := by
    have ha := congrArg (fun A : ProductL2 μ (Fin (q + r)) →L[ℂ]
        ProductL2 μ (Fin ((p + q) + r)) => A y)
      (wickFullLeftInsertion_assoc μ p q r u)
    change productL2Cast μ (Nat.add_assoc p q r).symm
      (wickFullLeftInsertion μ p (q + r) u y) =
        fullTensorLift μ (wickFullLeftInsertion μ p q u) r y at ha
    rw [show y = unregroupL2 μ q r
      (separatedL2 (sectorMeasure μ q) (sectorMeasure μ r)
        (g : ProductL2 μ (Fin q)) (h : ProductL2 μ (Fin r))) from rfl,
      fullTensorLift_separated] at ha
    exact ha
  have hleft : nestedSpatialSymmetricJoin μ (p + q) r
      (nestedSpatialSymmetricJoin μ p q (pureTensorL2 (ι := Fin p) μ u)
        (g : ProductL2 μ (Fin q)) : ProductL2 μ (Fin (p + q)))
      (h : ProductL2 μ (Fin r)) = symmetricSectorProjection μ ((p + q) + r) w := by
    have ha := symmetricSectorProjection_fullTensorLift_symmetrizer μ (p + q) r w
    dsimp only [w] at ha
    rw [fullTensorLift_separated] at ha
    exact ha
  have hright : nestedSpatialSymmetricJoin μ p (q + r) (pureTensorL2 (ι := Fin p) μ u)
      (nestedSpatialSymmetricJoin μ q r (g : ProductL2 μ (Fin q))
        (h : ProductL2 μ (Fin r)) : ProductL2 μ (Fin (q + r))) =
      symmetricSectorProjection μ (p + (q + r))
        (wickFullLeftInsertion μ p (q + r) u y) :=
    nestedSpatialSymmetricJoin_symmetrize_right μ p (q + r)
      (pureTensorL2 (ι := Fin p) μ u) y
  rw [hleft, hright]
  change symmetrizeL2 μ w = productL2Cast μ (Nat.add_assoc p q r).symm
    (symmetrizeL2 μ (wickFullLeftInsertion μ p (q + r) u y))
  rw [nestedProductCast_symmetrize, hraw]

/-- Continuous maps on the actual symmetric spatial sector are determined by
pure powers, by source polarization followed by actual mixed-kernel density. -/
theorem nestedSymmetricContinuousLinearMap_ext_pure {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] (p : ℕ)
    (T S : SymmetricSector μ p →L[ℂ] G)
    (h : ∀ u : Lp ℂ 2 μ, T (pureSymmetricTensor μ p u) = S (pureSymmetricTensor μ p u)) :
    T = S := by
  let F : ContinuousMultilinearMap ℂ (fun _ : Fin p => Lp ℂ 2 μ) G :=
    (T - S).compContinuousMultilinearMap (symmetricTensorContinuousMultilinear μ p)
  have hsym (σ : Equiv.Perm (Fin p)) (v : Fin p → Lp ℂ 2 μ) :
      F (fun i => v (σ i)) = F v := by
    exact congrArg (fun w : SymmetricSector μ p => (T - S) w)
      (symmetricTensorContinuousMultilinear_permutation μ p σ v)
  have hdiag (u : Lp ℂ 2 μ) : F (fun _ => u) = 0 := by
    change T (symmetricTensorContinuousMultilinear μ p (fun _ => u)) -
      S (symmetricTensorContinuousMultilinear μ p (fun _ => u)) = 0
    rw [symmetricTensorContinuousMultilinear_diagonal, h, sub_self]
  have hF := continuousMultilinearMap_eq_zero_of_diagonal F hsym hdiag
  have hTS : T.comp (symmetricSectorProjection μ p) =
      S.comp (symmetricSectorProjection μ p) := by
    apply wickContinuousLinearMap_ext_mixed μ
    intro v
    have hv := congrArg (fun H => H v) hF
    change T (symmetricTensorContinuousMultilinear μ p v) -
      S (symmetricTensorContinuousMultilinear μ p v) = 0 at hv
    exact sub_eq_zero.mp hv
  ext f
  have hf := congrArg (fun A : ProductL2 μ (Fin p) →L[ℂ] G =>
    A (symmetricSectorInclusion μ p f)) hTS
  simpa only [ContinuousLinearMap.comp_apply, symmetricSectorProjection_inclusion] using hf

/-- Full actual spatial three-block associativity, before the independent
binomial scalar associator. No physical factorization is supplied as a premise. -/
theorem nestedSpatialSymmetricJoin_assoc (p q r : ℕ)
    (f : SymmetricSector μ p) (g : SymmetricSector μ q) (h : SymmetricSector μ r) :
    (nestedSpatialSymmetricJoin μ (p + q) r
        (nestedSpatialSymmetricJoin μ p q (f : ProductL2 μ (Fin p))
          (g : ProductL2 μ (Fin q)) : ProductL2 μ (Fin (p + q)))
        (h : ProductL2 μ (Fin r)) : ProductL2 μ (Fin ((p + q) + r))) =
      productL2Cast μ (Nat.add_assoc p q r).symm
        (nestedSpatialSymmetricJoin μ p (q + r) (f : ProductL2 μ (Fin p))
          (nestedSpatialSymmetricJoin μ q r (g : ProductL2 μ (Fin q))
            (h : ProductL2 μ (Fin r)) : ProductL2 μ (Fin (q + r))) :
          ProductL2 μ (Fin (p + (q + r)))) := by
  let J (a b : ℕ) (v : ProductL2 μ (Fin b)) :
      ProductL2 μ (Fin a) →L[ℂ] ProductL2 μ (Fin (a + b)) :=
    (symmetricSectorInclusion μ (a + b)).toContinuousLinearMap ∘L
      symmetricSectorProjection μ (a + b) ∘L
      (unregroupL2 μ a b).toContinuousLinearMap ∘L
        wickSeparatedLeft (sectorMeasure μ a) (sectorMeasure μ b) v
  let T : SymmetricSector μ p →L[ℂ] ProductL2 μ (Fin ((p + q) + r)) :=
    J (p + q) r (h : ProductL2 μ (Fin r)) ∘L
      J p q (g : ProductL2 μ (Fin q)) ∘L
        (symmetricSectorInclusion μ p).toContinuousLinearMap
  let S : SymmetricSector μ p →L[ℂ] ProductL2 μ (Fin ((p + q) + r)) :=
    (productL2Cast μ (Nat.add_assoc p q r).symm).toLinearIsometry.toContinuousLinearMap ∘L
      J p (q + r) (nestedSpatialSymmetricJoin μ q r
        (g : ProductL2 μ (Fin q)) (h : ProductL2 μ (Fin r))) ∘L
        (symmetricSectorInclusion μ p).toContinuousLinearMap
  have hTS : T = S := by
    apply nestedSymmetricContinuousLinearMap_ext_pure μ p
    intro u
    exact nestedSpatialSymmetricJoin_assoc_pure_left μ p q r u g h
  exact congrArg (fun A : SymmetricSector μ p →L[ℂ]
    ProductL2 μ (Fin ((p + q) + r)) => A f) hTS

end LiebLiniger.FixedPeriod.Quantum
