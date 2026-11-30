import NlsGge.InfiniteVolume.Fields.InfiniteSchur
import NlsGge.InfiniteVolume.Fields.Weighted

/-! Transport of the infinite Schur operator to the actual admitted weighted-circle carriers.
The square-root conjugation is the one in `proof:ST-07`; no weight radius is changed. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Thermodynamic.GaussianLocalization
open NlsGge.InfiniteVolume NlsGge.Pilot

/-- A Schur majorant for the conjugated matrix gives an operator on the concrete
weighted Fourier spaces, with genuinely convergent unweighted coefficient series. -/
theorem exists_weighted_schur_operator (v w : PositiveWeight) (T L : ℝ)
    (A : ℤ → ℤ → ℂ) (K : ℤ → ℤ → ℝ) (R C : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hK : ∀ m n, 0 ≤ K m n)
    (hA : ∀ m n,
      ‖(Real.sqrt (v.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)‖ ≤ K m n)
    (hrows : ∀ m, Summable (K m)) (hrow : ∀ m, ∑' n, K m n ≤ R)
    (hcols : ∀ n, Summable (fun m => K m n)) (hcol : ∀ n, ∑' m, K m n ≤ C) :
    ∃ B : WeightedCircle w L →L[ℂ] WeightedCircle v T,
      ‖B‖ ≤ Real.sqrt (R * C) ∧
      ∀ (z : WeightedCircle w L) (m : ℤ), HasSum (fun n => A m n * (z : ℤ → ℂ) n) ((B z : ℤ → ℂ) m) := by
  let D : ℤ → ℤ → ℂ := fun m n =>
    (Real.sqrt (v.toFun (freq T m)) : ℂ) * A m n /
      (Real.sqrt (w.toFun (freq L n)) : ℂ)
  obtain ⟨B₀, hB₀, hsum⟩ := exists_schur_operator D K R C hR hC hK hA hrows hrow hcols hcol
  let ein := weightedIsometry (fun n => w.toFun (freq L n))
  let eout := weightedIsometry (fun m => v.toFun (freq T m))
  let B : WeightedCircle w L →L[ℂ] WeightedCircle v T :=
    eout.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (B₀.comp ein.toContinuousLinearEquiv.toContinuousLinearMap)
  refine ⟨B, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro z
    change ‖eout.symm (B₀ (ein z))‖ ≤ Real.sqrt (R * C) * ‖z‖
    rw [eout.symm.norm_map]
    calc
      _ ≤ ‖B₀‖ * ‖ein z‖ := B₀.le_opNorm _
      _ ≤ _ := by rw [ein.norm_map]; exact mul_le_mul_of_nonneg_right hB₀ (norm_nonneg _)
  · intro z m
    change HasSum (fun n => A m n * (z : ℤ → ℂ) n)
      (B₀ (ein z) m / (Real.sqrt (v.toFun (freq T m)) : ℂ))
    convert (hsum (ein z) m).div_const (Real.sqrt (v.toFun (freq T m)) : ℂ) using 1
    funext n
    change A m n * (z : ℤ → ℂ) n =
      (((Real.sqrt (v.toFun (freq T m)) : ℂ) * A m n /
        (Real.sqrt (w.toFun (freq L n)) : ℂ)) *
        ((Real.sqrt (w.toFun (freq L n)) : ℂ) * (z : ℤ → ℂ) n)) /
        (Real.sqrt (v.toFun (freq T m)) : ℂ)
    field_simp [weightSqrt_ne_zero (fun m => v.toFun (freq T m)) m,
      weightSqrt_ne_zero (fun n => w.toFun (freq L n)) n]

end NlsGge.Thermodynamic.GaussianLocalization
