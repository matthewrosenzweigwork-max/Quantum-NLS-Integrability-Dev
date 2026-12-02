/- Supporting adapter proof; independent semantic acceptance is pending.
See NlsBirkhoffAdapter.NOTES.md and its exact compiler receipts. -/
import LiebLiniger.FixedPeriod.Conditional.F0006Conditional

/-! Coordinate brackets from a surjective symplectic derivative. This is a
local bridge for the physical LLFP bracket, with its literal factor `-1/2`.
It asserts no Birkhoff existence theorem. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional.NlsAdapter
open NlsGge.Pilot
open LiebLiniger.FixedPeriod.Quantum
open scoped ENNReal ClosedSubmodule ComplexConjugate

/-- The native physical real `L²` inner product agrees with complex
realification. This bridges the native NLS form to LLFP's Riesz construction. -/
theorem physical_inner_real (v w : PhysicalL2) :
    inner ℝ v w = (inner ℂ v w).re := by
  let : InnerProductSpace ℝ PhysicalL2 := MeasureTheory.L2.innerProductSpace
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  exact (re_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two
    (𝕜 := ℂ) v w).symm

/-- A symplectic surjection transports the Hamiltonian vector of a represented
real functional. Both complex structures are multiplication by `i`. -/
theorem push_gradient (A : PhysicalL2 →L[ℝ] LLFPBirkhoffCoordinates)
    (hA : Function.Surjective A)
    (hS : ∀ h k : PhysicalL2,
      inner ℝ (Complex.I • A h) (A k) = inner ℝ (Complex.I • h) k)
    (v : PhysicalL2) (w : LLFPBirkhoffCoordinates)
    (hv : ∀ h : PhysicalL2, inner ℝ v h = inner ℝ w (A h)) :
    A (Complex.I • v) = Complex.I • w := by
  let : InnerProductSpace ℝ PhysicalL2 := MeasureTheory.L2.innerProductSpace
  have he : Complex.I • A (Complex.I • v) = -w := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨h, rfl⟩ := hA z
    rw [hS]
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, inner_neg_left]
    exact congrArg Neg.neg (hv h)
  have he' := congrArg (fun z : LLFPBirkhoffCoordinates => (-Complex.I) • z) he
  simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul,
    smul_neg, neg_smul] using he'

private theorem basis_re (k : ℤ) (z : LLFPBirkhoffCoordinates) :
    inner ℝ (lp.single 2 k (1 : ℂ)) z = (z k).re := by
  rw [ClosedSubmodule.inner_real_eq_re_inner, lp.inner_single_left]
  simp

private theorem basis_im (k : ℤ) (z : LLFPBirkhoffCoordinates) :
    inner ℝ (Complex.I • lp.single 2 k (1 : ℂ)) z = (z k).im := by
  rw [ClosedSubmodule.inner_real_eq_re_inner, inner_smul_left, lp.inner_single_left]
  simp

/-- The form version of canonicity gives both coordinate brackets, provided
that the derivative is onto. No conjugation or reflection of the map is made. -/
theorem coordinate_brackets (F : PhysicalL2 → LLFPBirkhoffCoordinates)
    (u : PhysicalL2) (hF : DifferentiableAt ℝ F u)
    (hA : Function.Surjective (fderiv ℝ F u))
    (hS : ∀ h k : PhysicalL2,
      inner ℝ (Complex.I • fderiv ℝ F u h) (fderiv ℝ F u k) =
        inner ℝ (Complex.I • h) k) (j k : ℤ) :
    q4001CanonicalRealPoisson spatialMeasure (fun v : PhysicalL2 => (F v) j)
        (fun v : PhysicalL2 => conj ((F v) k)) u =
      (if j = k then -Complex.I else 0) ∧
    q4001CanonicalRealPoisson spatialMeasure (fun v : PhysicalL2 => (F v) j)
        (fun v : PhysicalL2 => (F v) k) u = 0 := by
  let A := fderiv ℝ F u
  let f : PhysicalL2 → ℂ := fun v => (F v) j
  let g : PhysicalL2 → ℂ := fun v => (F v) k
  let gc : PhysicalL2 → ℂ := fun v => conj ((F v) k)
  have hd (n : ℤ) : fderiv ℝ (fun v : PhysicalL2 => (F v) n) u =
      ((LLFPCond_aux_F6_coord n).restrictScalars ℝ).comp A :=
    ((((LLFPCond_aux_F6_coord n).restrictScalars ℝ).hasFDerivAt).comp u hF.hasFDerivAt).fderiv
  have hdc : fderiv ℝ gc u = (Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (((LLFPCond_aux_F6_coord k).restrictScalars ℝ).comp A) :=
    ((Complex.conjCLE.hasFDerivAt).comp u
      ((((LLFPCond_aux_F6_coord k).restrictScalars ℝ).hasFDerivAt).comp u hF.hasFDerivAt)).fderiv
  have pair_re (q : PhysicalL2 → ℂ) (h : PhysicalL2) :
      inner ℝ (q4001RealGradientRe spatialMeasure q u) h = (fderiv ℝ q u h).re := by
    rw [physical_inner_real]
    change @inner ℝ PhysicalL2
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ PhysicalL2).toInner _ h = _
    unfold q4001RealGradientRe
    rw [q4001_rieszRe_literal]
    exact InnerProductSpace.toDual_symm_apply
  have pair_im (q : PhysicalL2 → ℂ) (h : PhysicalL2) :
      inner ℝ (q4001RealGradientIm spatialMeasure q u) h = (fderiv ℝ q u h).im := by
    rw [physical_inner_real]
    change @inner ℝ PhysicalL2
      (ClosedSubmodule.instInnerProductSpaceReal : InnerProductSpace ℝ PhysicalL2).toInner _ h = _
    unfold q4001RealGradientIm
    rw [q4001_rieszIm_literal]
    exact InnerProductSpace.toDual_symm_apply
  have hr (h : PhysicalL2) : inner ℝ (q4001RealGradientRe spatialMeasure g u) h =
      inner ℝ (lp.single 2 k (1 : ℂ)) (A h) := by
    rw [pair_re, basis_re, show fderiv ℝ g u = _ from hd k]
    rfl
  have hi (h : PhysicalL2) : inner ℝ (q4001RealGradientIm spatialMeasure g u) h =
      inner ℝ (Complex.I • lp.single 2 k (1 : ℂ)) (A h) := by
    rw [pair_im, basis_im, show fderiv ℝ g u = _ from hd k]
    rfl
  have hcr (h : PhysicalL2) : inner ℝ (q4001RealGradientRe spatialMeasure gc u) h =
      inner ℝ (lp.single 2 k (1 : ℂ)) (A h) := by
    rw [pair_re, basis_re, hdc]
    exact Complex.conj_re _
  have hci (h : PhysicalL2) : inner ℝ (q4001RealGradientIm spatialMeasure gc u) h =
      inner ℝ (-(Complex.I • lp.single 2 k (1 : ℂ))) (A h) := by
    rw [pair_im, inner_neg_left, basis_im, hdc]
    exact Complex.conj_im _
  have pr := push_gradient A hA hS _ _ hr
  have pi := push_gradient A hA hS _ _ hi
  have pcr := push_gradient A hA hS _ _ hcr
  have pci := push_gradient A hA hS _ _ hci
  change q4001CanonicalRealPoisson spatialMeasure f gc u = _ ∧
    q4001CanonicalRealPoisson spatialMeasure f g u = _
  have hf (h : PhysicalL2) : fderiv ℝ f u h = (A h) j := by
    rw [show fderiv ℝ f u = _ from hd j]
    rfl
  constructor
  · simp only [q4001CanonicalRealPoisson, hf]
    rw [pcr, pci]
    simp only [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
    by_cases hjk : j = k
    · simp [hjk]; ring
    · simp [eq_comm, hjk]
  · simp only [q4001CanonicalRealPoisson, hf]
    rw [pr, pi]
    simp only [smul_smul, Complex.I_mul_I, neg_one_smul, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, lp.coeFn_neg, Pi.neg_apply, lp.coeFn_single]
    ring

end LiebLiniger.FixedPeriod.Conditional.NlsAdapter
