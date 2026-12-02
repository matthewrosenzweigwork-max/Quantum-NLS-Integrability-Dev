import NlsGge.Analysis.ComplexHilbertSchmidtFiniteBasis
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
The operator norm is bounded by the SAME owned complex Hilbert--Schmidt norm.
The proof is rectangular: source and target can be different complete complex
Hilbert spaces. No Parseval sum, coefficient summability, or operator bound is
an input. Finiteness of the genuine extended HS energy supplies the basis-image
summability before its real sum or square root is used.

Proof ingredients are the pinned Hilbert-basis reconstruction and actual l2
Holder inequality. The existing owned endomorphism proof in
NlsGge/Schur/FreeResolventComplexHilbertSchmidtOpNormAfterL2Prerequisites.lean
provides the rectangular proof pattern; no Schur model or source is imported.
-/
set_option autoImplicit false
noncomputable section
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace LiebLiniger.FixedPeriod.Quantum

private lemma complexNormSequence_memLp_two {ι G : Type*} [NormedAddCommGroup G]
    (v : ι → G) (hs : Summable (fun i => ‖v i‖ ^ 2)) :
    Memℓp (fun i => (‖v i‖ : ℂ)) (2 : ℝ≥0∞) := by
  apply (memℓp_gen_iff (p := (2 : ℝ≥0∞))
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
  convert hs using 1
  ext i
  simp [Complex.norm_real]

private lemma complexLpTwo_norm_sq {ι : Type*} (f : ℓ²(ι, ℂ)) :
    ‖f‖ ^ 2 = ∑' i, ‖f i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma complexLpTwo_cauchySchwarz {ι : Type*} (f g : ℓ²(ι, ℂ)) :
    Summable (fun i => ‖f i‖ * ‖g i‖) ∧
      (∑' i, ‖f i‖ * ‖g i‖) ≤ ‖f‖ * ‖g‖ := by
  have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
    rw [Real.holderConjugate_iff]
    norm_num
  exact lp.tsum_mul_le_mul_norm hpq f g

/-- The actual basis-independent complex Hilbert--Schmidt norm dominates
operator norm, for every bounded map between complete complex Hilbert spaces. -/
theorem norm_le_complexHilbertSchmidtNorm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (T : E →L[ℂ] F) (hT : NlsGge.Pilot.IsComplexHilbertSchmidt T) :
    ‖T‖ ≤ NlsGge.Pilot.complexHilbertSchmidtNorm T := by
  let ι := NlsGge.Pilot.chosenComplexHilbertBasisIndex (E := E)
  let b : HilbertBasis ι ℂ E := NlsGge.Pilot.chosenComplexHilbertBasis (E := E)
  have hsum : Summable (fun i => ‖T (b i)‖ ^ 2) :=
    NlsGge.Pilot.summable_basis_of_isComplexHilbertSchmidt b hT
  have hhs : NlsGge.Pilot.complexHilbertSchmidtNorm T =
      Real.sqrt (∑' i, ‖T (b i)‖ ^ 2) :=
    NlsGge.Pilot.complexHilbertSchmidtNorm_eq_basis b hsum
  have hhsnonneg : 0 ≤ NlsGge.Pilot.complexHilbertSchmidtNorm T := by
    unfold NlsGge.Pilot.complexHilbertSchmidtNorm
    exact Real.sqrt_nonneg _
  apply ContinuousLinearMap.opNorm_le_bound T hhsnonneg
  intro x
  let f : ℓ²(ι, ℂ) := b.repr x
  let g : ℓ²(ι, ℂ) :=
    ⟨fun i => (‖T (b i)‖ : ℂ), complexNormSequence_memLp_two (fun i => T (b i)) hsum⟩
  have hgsq : ‖g‖ ^ 2 = ∑' i, ‖T (b i)‖ ^ 2 := by
    calc
      ‖g‖ ^ 2 = ∑' i, ‖g i‖ ^ 2 := complexLpTwo_norm_sq g
      _ = ∑' i, ‖T (b i)‖ ^ 2 := by
        apply tsum_congr
        intro i
        simp [g, Complex.norm_real]
  have hgnorm : ‖g‖ = NlsGge.Pilot.complexHilbertSchmidtNorm T := by
    rw [hhs]
    have hsum_nonneg : 0 ≤ ∑' i, ‖T (b i)‖ ^ 2 :=
      tsum_nonneg fun i => sq_nonneg _
    have hsqrt := Real.sq_sqrt hsum_nonneg
    nlinarith only [hgsq, hsqrt, norm_nonneg g, Real.sqrt_nonneg (∑' i, ‖T (b i)‖ ^ 2)]
  have hprod := complexLpTwo_cauchySchwarz f g
  have hterm : Summable (fun i => ‖f i • T (b i)‖) := by
    apply hprod.1.of_norm_bounded
    intro i
    simp [norm_smul, g, Complex.norm_real,
      abs_of_nonneg (norm_nonneg (T (b i)))]
  have hrepr : HasSum (fun i => f i • T (b i)) (T x) := by
    have hm := (b.hasSum_repr x).mapL T
    simpa only [f, map_smul] using hm
  calc
    ‖T x‖ = ‖∑' i, f i • T (b i)‖ := by rw [hrepr.tsum_eq]
    _ ≤ ∑' i, ‖f i‖ * ‖g i‖ := by
      calc
        _ ≤ ∑' i, ‖f i • T (b i)‖ := norm_tsum_le_tsum_norm hterm
        _ = ∑' i, ‖f i‖ * ‖g i‖ := by
          apply tsum_congr
          intro i
          simp [norm_smul, g, Complex.norm_real,
            abs_of_nonneg (norm_nonneg (T (b i)))]
    _ ≤ ‖f‖ * ‖g‖ := hprod.2
    _ = NlsGge.Pilot.complexHilbertSchmidtNorm T * ‖x‖ := by
      rw [hgnorm]
      dsimp [f]
      rw [(b.repr).norm_map]
      ring

end LiebLiniger.FixedPeriod.Quantum
