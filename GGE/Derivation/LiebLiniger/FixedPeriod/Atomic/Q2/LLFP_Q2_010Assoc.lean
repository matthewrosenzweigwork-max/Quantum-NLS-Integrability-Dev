import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Mem

/-! LLFP-Q2-010 support: associativity of the source-normalized (binomial) multiplication of
symmetric spatial sectors, including the three-block binomial associator. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexConjugate TensorProduct
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

local instance symTensorUniformContinuousConstSMul (p q : ℕ) :
    UniformContinuousConstSMul ℂ (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) := by
  letI : InnerProductSpace ℂ (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    TensorProduct.instInnerProductSpace
  letI : NormedSpace ℂ (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    InnerProductSpace.toNormedSpace
  letI : IsBoundedSMul ℂ (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :=
    IsBoundedSMul.of_norm_smul_le (fun c x => NormedSpace.norm_smul_le c x)
  exact ⟨fun c => (lipschitzWith_smul c).uniformContinuous⟩

theorem symCast_coe {a b : ℕ} (h : a = b) (x : SymmetricSector μ a) :
    ((symCast μ h x : SymmetricSector μ b) : ProductL2 μ (Fin b)) =
      productL2Cast μ h (x : ProductL2 μ (Fin a)) := by
  subst h
  rfl

theorem symCast_inner {a b : ℕ} (h : a = b) (x y : SymmetricSector μ a) :
    inner ℂ (symCast μ h x) (symCast μ h y) = inner ℂ x y := by
  subst h
  rfl

theorem symCast_symCast {a b c : ℕ} (h : a = b) (h' : b = c) (x : SymmetricSector μ a) :
    symCast μ h' (symCast μ h x) = symCast μ (h.trans h') x := by
  subst h
  subst h'
  rfl

theorem symmetricSectorMultiplication_tmul_eq_join (p q : ℕ) (f : SymmetricSector μ p)
    (g : SymmetricSector μ q) :
    symmetricSectorMultiplication μ p q
      (((f ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q))) =
      nestedSpatialSymmetricJoin μ p q (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin q)) :=
  Subtype.ext (symmetricSectorMultiplication_tmul μ p q f g)

theorem binomialMult_tmul_eq_smul_join (p q : ℕ) (f : SymmetricSector μ p)
    (g : SymmetricSector μ q) :
    binomialSymmetricSectorMultiplication μ p q
      (((f ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
        UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q))) =
      (Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ) •
        nestedSpatialSymmetricJoin μ p q (f : ProductL2 μ (Fin p)) (g : ProductL2 μ (Fin q)) := by
  change (Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ) • symmetricSectorMultiplication μ p q _ = _
  rw [symmetricSectorMultiplication_tmul_eq_join]

/-- The unscaled symmetric product of two sector vectors. -/
def symMul (p q : ℕ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    SymmetricSector μ (p + q) :=
  symmetricSectorMultiplication μ p q
    (((f ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
      UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q)))

/-- The source-normalized (binomial) symmetric product of two sector vectors. -/
def binMul (p q : ℕ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    SymmetricSector μ (p + q) :=
  binomialSymmetricSectorMultiplication μ p q
    (((f ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) :
      UniformSpace.Completion (SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q)))

theorem binMul_eq_smul (p q : ℕ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    binMul μ p q f g = (Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ) • symMul μ p q f g := rfl

theorem symMul_smul_left (p q : ℕ) (c : ℂ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    symMul μ p q (c • f) g = c • symMul μ p q f g := by
  unfold symMul
  have e : ((c • f) ⊗ₜ[ℂ] g : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) =
      c • (f ⊗ₜ[ℂ] g) := (TensorProduct.smul_tmul' c f g).symm
  rw [e, UniformSpace.Completion.coe_smul, map_smul]

theorem symMul_smul_right (p q : ℕ) (c : ℂ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    symMul μ p q f (c • g) = c • symMul μ p q f g := by
  unfold symMul
  have e : (f ⊗ₜ[ℂ] (c • g) : SymmetricSector μ p ⊗[ℂ] SymmetricSector μ q) =
      c • (f ⊗ₜ[ℂ] g) := TensorProduct.tmul_smul c f g
  rw [e, UniformSpace.Completion.coe_smul, map_smul]

theorem binMul_smul_left (p q : ℕ) (c : ℂ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    binMul μ p q (c • f) g = c • binMul μ p q f g := by
  rw [binMul_eq_smul, binMul_eq_smul, symMul_smul_left, smul_comm]

theorem binMul_smul_right (p q : ℕ) (c : ℂ) (f : SymmetricSector μ p) (g : SymmetricSector μ q) :
    binMul μ p q f (c • g) = c • binMul μ p q f g := by
  rw [binMul_eq_smul, binMul_eq_smul, symMul_smul_right, smul_comm]

theorem symMul_assoc (p q r : ℕ) (f : SymmetricSector μ p)
    (g : SymmetricSector μ q) (h : SymmetricSector μ r) :
    symMul μ (p + q) r (symMul μ p q f g) h =
      symCast μ (Nat.add_assoc p q r).symm (symMul μ p (q + r) f (symMul μ q r g h)) := by
  apply Subtype.ext
  rw [symCast_coe]
  simp only [symMul, symmetricSectorMultiplication_tmul_eq_join]
  exact nestedSpatialSymmetricJoin_assoc μ p q r f g h

theorem binMul_assoc (p q r : ℕ) (f : SymmetricSector μ p)
    (g : SymmetricSector μ q) (h : SymmetricSector μ r) :
    binMul μ (p + q) r (binMul μ p q f g) h =
      symCast μ (Nat.add_assoc p q r).symm (binMul μ p (q + r) f (binMul μ q r g h)) := by
  have hscalar := nestedCountComplexSqrtChoose_assoc p q r
  have hL : binMul μ (p + q) r (binMul μ p q f g) h =
      ((Real.sqrt (((p + q).choose p : ℕ) : ℝ) : ℂ) *
        (Real.sqrt ((((p + q) + r).choose (p + q) : ℕ) : ℝ) : ℂ)) •
        symMul μ (p + q) r (symMul μ p q f g) h := by
    rw [binMul_eq_smul μ p q, binMul_smul_left, binMul_eq_smul μ (p + q) r, smul_smul]
  have hR : binMul μ p (q + r) f (binMul μ q r g h) =
      ((Real.sqrt (((q + r).choose q : ℕ) : ℝ) : ℂ) *
        (Real.sqrt (((p + (q + r)).choose p : ℕ) : ℝ) : ℂ)) •
        symMul μ p (q + r) f (symMul μ q r g h) := by
    rw [binMul_eq_smul μ q r, binMul_smul_right, binMul_eq_smul μ p (q + r), smul_smul]
  rw [hL, hR, map_smul, symMul_assoc]
  congr 1
  rw [← Nat.add_assoc]
  linear_combination (-1 : ℂ) * hscalar

end LiebLiniger.FixedPeriod.Quantum
end
