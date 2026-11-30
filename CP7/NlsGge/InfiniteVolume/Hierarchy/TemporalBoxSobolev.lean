import NlsGge.InfiniteVolume.Hierarchy.TemporalHilbertSobolev
import NlsGge.InfiniteVolume.Hierarchy.TemporalBoxCutoff
import NlsGge.InfiniteVolume.Hierarchy.TemporalMultilinearCoordinates
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Uniform Hilbert cutoff estimates on a compact time domain

HI-10: Fourier Sobolev and the product rule, with a single constant chosen
before the target Hilbert space. Both operator-norm and finite-coordinate
versions are given. Identifying the coordinate words with the source mixed
multi-indices and applying the actual HI-09 estimate remain separate steps.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set LineDeriv
open scoped ContDiff SchwartzMap RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport

/-- One compact-domain Sobolev constant works for every complete complex
Hilbert target, every smooth function and every point where the cutoff is one. -/
theorem exists_uniform_compact_sobolev_bound {ι : Type} [Fintype ι]
    (S : Set (EuclideanSpace ℝ ι)) (hS : IsCompact S)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ S)
    (s : ℕ) (hs : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 2 * (s : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (f : EuclideanSpace ℝ ι → H), ContDiff ℝ ∞ f →
      ∀ t, η t = 1 → ‖f t‖ ^ 2 ≤
        C * ∑ r ∈ Finset.range (s + 1), ∫ y in S, ‖iteratedFDeriv ℝ r f y‖ ^ 2 := by
  obtain ⟨D, hD, hprod⟩ := cutoff_product_derivatives_bound hη hηc s
  let I : ℝ := ∫ ξ : EuclideanSpace ℝ ι, (1 + ‖ξ‖ ^ 2) ^ (-(s : ℝ))
  let a : ℕ → ℝ := fun r => (s.choose r : ℝ) * ((2 * Real.pi) ^ (2 * r))⁻¹
  let K : ℝ := ∑ r ∈ Finset.range (s + 1), a r * Fintype.card (Fin r → ι)
  have hI : 0 ≤ I := integral_nonneg (fun ξ => by positivity)
  have ha (r : ℕ) : 0 ≤ a r := by dsimp [a]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg (fun r _ => mul_nonneg (ha r) (Nat.cast_nonneg _))
  refine ⟨(I + 1) * (K + 1) * D, by positivity, fun H _ _ _ f hf t ht => ?_⟩
  let g : EuclideanSpace ℝ ι → H := fun y => η y • f y
  have hg : ContDiff ℝ ∞ g := hη.smul hf
  have hgc : HasCompactSupport g := hηc.smul_right
  let R : ℝ := ∑ r ∈ Finset.range (s + 1), ∫ y in S, ‖iteratedFDeriv ℝ r f y‖ ^ 2
  have hR : 0 ≤ R := Finset.sum_nonneg (fun r _ => integral_nonneg (fun y => sq_nonneg _))
  have hfi (r : ℕ) : IntegrableOn (fun y => ‖iteratedFDeriv ℝ r f y‖ ^ 2) S :=
    (((hf.continuous_iteratedFDeriv (by simp)).norm.pow 2).continuousOn).integrableOn_compact hS
  have hword (r : ℕ) (hr : r ∈ Finset.range (s + 1)) (v : Fin r → ι) :
      (∫ y : EuclideanSpace ℝ ι, ‖iteratedFDeriv ℝ r g y
        (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2) ≤ D * R := by
    let b : Fin r → EuclideanSpace ℝ ι := fun i => EuclideanSpace.basisFun ι ℝ (v i)
    have hgi : IntegrableOn (fun y => ‖iteratedFDeriv ℝ r g y b‖ ^ 2) S := by
      have hd := hg.continuous_iteratedFDeriv (m := r) (by simp)
      exact ((continuous_eval.comp (hd.prodMk continuous_const)).norm.pow 2).continuousOn.integrableOn_compact hS
    have houtside (y : EuclideanSpace ℝ ι) (hy : y ∉ S) :
        iteratedFDeriv ℝ r g y = 0 := by
      apply Function.notMem_support.mp
      intro h
      exact hy (hηS ((tsupport_smul_subset_left η f) (support_iteratedFDeriv_subset r h)))
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := S) (fun y hy => by rw [houtside y hy]; simp)]
    calc
      _ ≤ ∫ y in S, D * ∑ q ∈ Finset.range (s + 1), ‖iteratedFDeriv ℝ q f y‖ ^ 2 := by
        apply integral_mono_ae hgi
          ((integrable_finsetSum _ (fun q _ => hfi q)).const_mul D)
        filter_upwards [] with y
        apply (pow_le_pow_left₀ (norm_nonneg _)
          ((iteratedFDeriv ℝ r g y).le_opNorm b) 2).trans
        simpa only [b, OrthonormalBasis.norm_eq_one, Finset.prod_const_one, mul_one] using
          hprod H f hf r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)) y
      _ = D * R := by rw [integral_const_mul, integral_finsetSum _ (fun q _ => hfi q)]
  have hsob := norm_sq_le_sobolev_derivatives_of_compact hg hgc s hs t
  have hsum : (∑ r ∈ Finset.range (s + 1), a r *
      ∑ v : Fin r → ι, ∫ y : EuclideanSpace ℝ ι,
        ‖iteratedFDeriv ℝ r g y (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2) ≤ K * (D * R) := by
    calc
      _ ≤ ∑ r ∈ Finset.range (s + 1), a r * ∑ _v : Fin r → ι, D * R :=
        Finset.sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum (fun v _ => hword r hr v)) (ha r))
      _ = K * (D * R) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Finset.sum_mul, K]
  have hvalue : g t = f t := by dsimp [g]; rw [ht, one_smul]
  rw [hvalue] at hsob
  apply hsob.trans
  calc
    _ ≤ I * (K * (D * R)) := mul_le_mul_of_nonneg_left hsum hI
    _ ≤ (I + 1) * ((K + 1) * (D * R)) := by gcongr <;> linarith
    _ = _ := by ring

/-- The compact-domain bound in finite coordinate-word energies. The same
constant works for all complete complex Hilbert spaces, including every
finite spatial L² cutoff of HI-10. -/
theorem exists_uniform_compact_sobolev_coordinate_bound {ι : Type} [Fintype ι]
    (S : Set (EuclideanSpace ℝ ι)) (hS : IsCompact S)
    {η : EuclideanSpace ℝ ι → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hηS : tsupport η ⊆ S)
    (s : ℕ) (hs : (Module.finrank ℝ (EuclideanSpace ℝ ι) : ℝ) < 2 * (s : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (H : Type) [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H]
      (f : EuclideanSpace ℝ ι → H), ContDiff ℝ ∞ f →
      ∀ t, η t = 1 → ‖f t‖ ^ 2 ≤
        C * ∑ r ∈ Finset.range (s + 1), ∑ v : Fin r → ι,
          ∫ y in S, ‖iteratedFDeriv ℝ r f y
            (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
  obtain ⟨C, hC, hbase⟩ := exists_uniform_compact_sobolev_bound S hS hη hηc hηS s hs
  let B : ℝ := ∑ r ∈ Finset.range (s + 1), (Fintype.card (Fin r → ι) : ℝ)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
  refine ⟨C * (B + 1), mul_pos hC (by positivity), fun H _ _ _ f hf t ht => ?_⟩
  have hcoord (r : ℕ) : IntegrableOn (fun y =>
      ∑ v : Fin r → ι, ‖iteratedFDeriv ℝ r f y
        (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2) S := by
    apply integrable_finsetSum
    intro v hv
    have hd := hf.continuous_iteratedFDeriv (m := r) (by simp)
    exact ((continuous_eval.comp (hd.prodMk continuous_const)).norm.pow 2).continuousOn.integrableOn_compact hS
  have hop (r : ℕ) : IntegrableOn (fun y => ‖iteratedFDeriv ℝ r f y‖ ^ 2) S :=
    ((hf.continuous_iteratedFDeriv (by simp)).norm.pow 2).continuousOn.integrableOn_compact hS
  have hr (r : ℕ) (hr : r ∈ Finset.range (s + 1)) :
      (∫ y in S, ‖iteratedFDeriv ℝ r f y‖ ^ 2) ≤
        (B + 1) * ∑ v : Fin r → ι, ∫ y in S,
          ‖iteratedFDeriv ℝ r f y (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 := by
    have hcard : (Fintype.card (Fin r → ι) : ℝ) ≤ B + 1 :=
      (Finset.single_le_sum (f := fun r => (Fintype.card (Fin r → ι) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) hr).trans (by linarith)
    calc
      _ ≤ ∫ y in S, (Fintype.card (Fin r → ι) : ℝ) *
          ∑ v : Fin r → ι, ‖iteratedFDeriv ℝ r f y
            (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 :=
        integral_mono (hop r) ((hcoord r).const_mul _)
          (fun y => norm_multilinear_sq_le_coordinate_sum_sq _)
      _ ≤ ∫ y in S, (B + 1) *
          ∑ v : Fin r → ι, ‖iteratedFDeriv ℝ r f y
            (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 :=
        integral_mono ((hcoord r).const_mul _) ((hcoord r).const_mul _)
          (fun y => mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
      _ = _ := by
        rw [integral_const_mul, integral_finsetSum _ (fun v _ => ?_)]
        have hd := hf.continuous_iteratedFDeriv (m := r) (by simp)
        exact ((continuous_eval.comp (hd.prodMk continuous_const)).norm.pow 2).continuousOn.integrableOn_compact hS
  apply (hbase H f hf t ht).trans
  calc
    _ ≤ C * ∑ r ∈ Finset.range (s + 1), (B + 1) *
        ∑ v : Fin r → ι, ∫ y in S, ‖iteratedFDeriv ℝ r f y
          (fun i => EuclideanSpace.basisFun ι ℝ (v i))‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hr) hC.le
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
