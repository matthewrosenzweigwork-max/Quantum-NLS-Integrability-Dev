import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Hilbert-valued Plancherel for the finite temporal derivatives in HI-10

Source: proof:HI-10, equation D06-hilbert-sobolev. The target Hilbert space
is arbitrary: none of the identities depends on its dimension or on the
spatial measure used to construct it. Smoothness and support must be proved
for the actual cutoff before these identities can be applied to it.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory LineDeriv
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff

namespace NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- Fourier transform of every finite ordered mixed derivative of a Schwartz
function, in an arbitrary Hilbert target. -/
theorem fourier_iterated_directions (f : 𝓢(V, H)) {r : ℕ}
    (v : Fin r → V) (ξ : V) :
    𝓕 (∂^{v} f) ξ =
      (∏ i : Fin r, ((2 * Real.pi * Complex.I) * (inner ℝ ξ (v i) : ℂ))) • 𝓕 f ξ := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [iteratedLineDerivOp_succ_left, SchwartzMap.fourier_lineDerivOp_eq]
    change (2 * Real.pi * Complex.I : ℂ) •
      (SchwartzMap.smulLeftCLM H (inner ℝ · (v 0)) (𝓕 (∂^{Fin.tail v} f))) ξ = _
    have hg : (fun z : V => inner ℝ z (v 0)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (v 0)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply hg, ih,
      RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Fin.prod_univ_succ,
      smul_smul]
    rfl


/-- Plancherel for each finite derivative word. This identity, together with
the finite expansion of the integer Sobolev weight, is the source's frequency
to derivative-energy step. -/
theorem integral_fourier_directions_sq (f : 𝓢(V, H)) {r : ℕ} (v : Fin r → V) :
    (∫ ξ : V, ‖(∏ i : Fin r,
      ((2 * Real.pi * Complex.I) * (inner ℝ ξ (v i) : ℂ))) • 𝓕 f ξ‖ ^ 2) =
      ∫ t : V, ‖iteratedFDeriv ℝ r (fun z => f z) t v‖ ^ 2 := by
  simp_rw [← fourier_iterated_directions f v]
  rw [SchwartzMap.integral_norm_sq_fourier]
  simp only [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]

/-- A genuine smooth, compactly supported Hilbert-valued function satisfies
Plancherel, by its actual Schwartz realization. -/
theorem integral_fourier_sq_of_compact {f : V → H}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f) :
    (∫ ξ : V, ‖𝓕 f ξ‖ ^ 2) = ∫ t : V, ‖f t‖ ^ 2 := by
  exact SchwartzMap.integral_norm_sq_fourier (hcompact.toSchwartzMap hf)

/-- The derivative-word Plancherel identity for an actual compact cutoff
product, once its smoothness and compact support have been established. -/
theorem integral_fourier_directions_sq_of_compact {f : V → H}
    (hf : ContDiff ℝ ∞ f) (hcompact : HasCompactSupport f)
    {r : ℕ} (v : Fin r → V) :
    (∫ ξ : V, ‖(∏ i : Fin r,
      ((2 * Real.pi * Complex.I) * (inner ℝ ξ (v i) : ℂ))) • 𝓕 f ξ‖ ^ 2) =
      ∫ t : V, ‖iteratedFDeriv ℝ r f t v‖ ^ 2 :=
  integral_fourier_directions_sq (hcompact.toSchwartzMap hf) v

/-- The integer Sobolev weight is a finite sum of coordinate monomials.
Choosing `none` in a slot means derivative order zero, so every term has
order at most s; no time direction or zero-order term is dropped. -/
theorem sobolev_weight_expansion {ι : Type*} [Fintype ι]
    (s : ℕ) (ξ : EuclideanSpace ℝ ι) :
    (1 + ‖ξ‖ ^ 2) ^ s =
      ∑ p : Fin s → Option ι, ∏ i : Fin s,
        (match p i with | none => (1 : ℝ) | some j => (ξ j) ^ 2) := by
  classical
  have hsum : (∑ o : Option ι,
      (match o with | none => (1 : ℝ) | some j => (ξ j) ^ 2)) = 1 + ‖ξ‖ ^ 2 := by
    rw [Fintype.sum_option, PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [← hsum, Fintype.sum_pow]


end NlsGge.InfiniteVolume.Hierarchy.TimeBoxSupport
