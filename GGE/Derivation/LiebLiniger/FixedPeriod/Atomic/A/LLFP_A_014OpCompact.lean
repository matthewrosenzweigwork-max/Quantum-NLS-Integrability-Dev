import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014RelEntropyOperators
import LiebLiniger.FixedPeriod.Quantum.ComplexHilbertSchmidtOperatorBound
import LiebLiniger.FixedPeriod.Quantum.Q2003PositiveTraceBasisCompression
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! Compactness of the actual density operators used in A-014. The approximation
is by finite columns in a Hilbert basis, in operator norm. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators ENNReal InnerProductSpace Topology
namespace LLFP_A_014RelEntropy
open NlsGge.Pilot LiebLiniger.FixedPeriod
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A complex Hilbert--Schmidt operator is compact, on the original carrier. -/
theorem isCompactOperator_of_complexHilbertSchmidt (T : H →L[ℂ] H)
    (hT : IsComplexHilbertSchmidt T) : IsCompactOperator T := by
  classical
  let b := chosenComplexHilbertBasis (E := H)
  let A := fun s : Finset (chosenComplexHilbertBasisIndex (E := H)) =>
    ∑ i ∈ s, InnerProductSpace.rankOne ℂ (T (b i)) (b i)
  have hcol (s : Finset (chosenComplexHilbertBasisIndex (E := H))) (j) :
      (T - A s) (b j) = if j ∈ s then 0 else T (b j) := by
    by_cases hj : j ∈ s <;>
      simp [A, InnerProductSpace.rankOne_apply,
        orthonormal_iff_ite.mp b.orthonormal, Finset.sum_ite_eq', hj]
  have hs := summable_basis_of_isComplexHilbertSchmidt b hT
  have htail (s : Finset (chosenComplexHilbertBasisIndex (E := H))) :
      Summable (fun i => ‖(T - A s) (b i)‖ ^ 2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ hs
    intro i
    rw [hcol]
    split_ifs <;> simp
  have heq (s : Finset (chosenComplexHilbertBasisIndex (E := H))) :
      (∑' i, ‖(T - A s) (b i)‖ ^ 2) =
        (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2 := by
    have hd := hs.sum_add_tsum_compl (s := s)
    change (∑ i ∈ s, ‖T (b i)‖ ^ 2) +
      (∑' i : {i // i ∉ s}, ‖T (b i)‖ ^ 2) = _ at hd
    have hc : (∑' i, ‖(T - A s) (b i)‖ ^ 2) =
        ∑' i : {i // i ∉ s}, ‖T (b i)‖ ^ 2 := by
      calc
        _ = ∑' i, ((s : Set (chosenComplexHilbertBasisIndex (E := H)))ᶜ).indicator
            (fun i => ‖T (b i)‖ ^ 2) i := by
          apply tsum_congr
          intro i
          by_cases hi : i ∈ s <;> simp [hcol, hi]
        _ = _ := (tsum_subtype ((s : Set _)ᶜ) (fun i => ‖T (b i)‖ ^ 2)).symm
    rw [hc]
    linarith only [hd]
  have hlim : Tendsto (fun s => ‖T - A s‖) atTop (𝓝 0) := by
    have hd : Tendsto (fun s : Finset (chosenComplexHilbertBasisIndex (E := H)) =>
        (∑' i, ‖T (b i)‖ ^ 2) - ∑ i ∈ s, ‖T (b i)‖ ^ 2)
        atTop (𝓝 ((∑' i, ‖T (b i)‖ ^ 2) - ∑' i, ‖T (b i)‖ ^ 2)) :=
      tendsto_const_nhds.sub hs.hasSum
    have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hd
    simp only [sub_self, Real.sqrt_zero] at hr
    apply squeeze_zero (fun _ => norm_nonneg _) _ hr
    intro s
    have hfin := isComplexHilbertSchmidt_of_summable_basis b (htail s)
    calc
      ‖T - A s‖ ≤ complexHilbertSchmidtNorm (T - A s) :=
        Quantum.norm_le_complexHilbertSchmidtNorm _ hfin
      _ = _ := by
        rw [complexHilbertSchmidtNorm_eq_basis b (htail s), heq]
        rfl
  have hconv : Tendsto A atTop (𝓝 T) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [norm_sub_rev] using hlim
  apply isCompactOperator_of_tendsto hconv
  apply Eventually.of_forall
  intro s
  change (∑ i ∈ s, InnerProductSpace.rankOne ℂ (T (b i)) (b i)) ∈
    compactOperator (RingHom.id ℂ) H H
  exact Submodule.sum_mem _ (fun i _ => TraceCompression.rankOne_isCompact _ _)

/-- Positivity and a finite intrinsic positive trace imply compactness. -/
theorem positive_isCompactOperator_of_sqrt_energy_ne_top (T : H →L[ℂ] H)
    (hpos : T.IsPositive) (hfin : complexHilbertSchmidtEnergy (CFC.sqrt T) ≠ ∞) :
    IsCompactOperator T := by
  have hc := isCompactOperator_of_complexHilbertSchmidt (CFC.sqrt T) hfin
  have hm := hc.clm_comp (CFC.sqrt T)
  have he := CFC.sqrt_mul_sqrt_self T (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
  change IsCompactOperator (CFC.sqrt T * CFC.sqrt T) at hm
  rwa [he] at hm

/-- No compactness assumption is added to the density predicate. -/
theorem density_isCompactOperator (rho : H →L[ℂ] H) (h : IsDensity rho) :
    IsCompactOperator rho := by
  apply positive_isCompactOperator_of_sqrt_energy_ne_top rho h.1
  rw [h.2]
  norm_num

end LLFP_A_014RelEntropy
