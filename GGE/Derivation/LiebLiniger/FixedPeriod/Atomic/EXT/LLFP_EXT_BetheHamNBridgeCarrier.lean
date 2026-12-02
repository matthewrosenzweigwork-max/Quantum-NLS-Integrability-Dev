import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Operator

/-! LLFP-EXT-BETHE (support F1), bridge layer 1: the explicit carrier bijection between the accepted
two-particle torus space `PhysicalTwoParticleL2 L = L²(volume.prod volume)` and the `N = 2` instance
`ProductL2 volume (Fin 2)` of the N-particle carrier, by the canonical coordinate regrouping
`(z : Fin 2 → 𝕋_L) ↦ (z 0, z 1)` (the same map as the accepted A-007 `contactFinTwoLp`), together with
the correspondence of the physical Fourier modes and coefficients. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.A009 LLFP.A009Reuse

variable (L : ℝ) [Fact (0 < L)]

local notation "P2" => MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L)

theorem mp_piFinTwo : MeasurePreserving (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L))
    (Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L)))
    ((volume : Measure (AddCircle L)).prod (volume : Measure (AddCircle L))) :=
  measurePreserving_piFinTwo (fun _ : Fin 2 => (volume : Measure (AddCircle L)))

/-- The canonical regrouping `f ↦ (z ↦ f (z 0, z 1))` of the two-particle torus space onto the
`Fin 2`-indexed carrier (as in the accepted A-007 `contactFinTwoLp`). -/
def twoToFin : PhysicalTwoParticleL2 L →ₗᵢ[ℂ] ProductL2 (volume : Measure (AddCircle L)) (Fin 2) :=
  Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L))
    (mp_piFinTwo L)

/-- The inverse regrouping `g ↦ ((x,y) ↦ g ![x,y])`. -/
def finToTwo : ProductL2 (volume : Measure (AddCircle L)) (Fin 2) →ₗᵢ[ℂ] PhysicalTwoParticleL2 L :=
  Lp.compMeasurePreservingₗᵢ ℂ (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L)).symm
    (mp_piFinTwo L).symm

theorem twoToFin_ae (w : PhysicalTwoParticleL2 L) :
    (twoToFin L w : (Fin 2 → AddCircle L) → ℂ) =ᵐ[Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))]
      fun z => w (z 0, z 1) :=
  Lp.coeFn_compMeasurePreserving w (mp_piFinTwo L)

theorem finToTwo_ae (g : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) :
    (finToTwo L g : AddCircle L × AddCircle L → ℂ) =ᵐ[(volume : Measure (AddCircle L)).prod
      (volume : Measure (AddCircle L))] fun y => g ![y.1, y.2] :=
  Lp.coeFn_compMeasurePreserving g (mp_piFinTwo L).symm

theorem vec_eq_piFinTwo_symm (y : AddCircle L × AddCircle L) :
    (![y.1, y.2] : Fin 2 → AddCircle L) =
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => AddCircle L)).symm y := by
  funext i; fin_cases i <;> rfl

theorem twoToFin_finToTwo (g : ProductL2 (volume : Measure (AddCircle L)) (Fin 2)) :
    twoToFin L (finToTwo L g) = g := by
  apply Lp.ext
  have h1 := twoToFin_ae L (finToTwo L g)
  have h2 := (mp_piFinTwo L).quasiMeasurePreserving.ae_eq_comp (finToTwo_ae L g)
  filter_upwards [h1, h2] with z hz1 hz2
  refine hz1.trans (hz2.trans ?_)
  show g ![z 0, z 1] = g z
  congr 1
  funext i; fin_cases i <;> rfl

theorem finToTwo_twoToFin (w : PhysicalTwoParticleL2 L) : finToTwo L (twoToFin L w) = w := by
  apply Lp.ext
  have h1 := finToTwo_ae L (twoToFin L w)
  have h2 := (mp_piFinTwo L).symm.quasiMeasurePreserving.ae_eq_comp (twoToFin_ae L w)
  filter_upwards [h1, h2] with y hy1 hy2
  rw [hy1, vec_eq_piFinTwo_symm]
  refine hy2.trans ?_
  rfl

/-- **The carrier bijection** (a unitary): the physical two-particle space and the `Fin 2`-indexed
`N = 2` instance of the N-particle carrier. -/
def twoFinEquiv : PhysicalTwoParticleL2 L ≃ₗᵢ[ℂ] ProductL2 (volume : Measure (AddCircle L)) (Fin 2) where
  toLinearEquiv :=
    { toLinearMap := (twoToFin L).toLinearMap
      invFun := finToTwo L
      left_inv := finToTwo_twoToFin L
      right_inv := twoToFin_finToTwo L }
  norm_map' := (twoToFin L).norm_map

/-- The two-particle physical Fourier mode `p = (p₁,p₂)` is the `N = 2` plane wave
`fourierVecN L 2 ![p₁,p₂]`. -/
theorem twoToFin_mode (p : ℤ × ℤ) :
    twoToFin L (physicalTwoParticleFourierModeLp L p) = fourierVecN L 2 ![p.1, p.2] := by
  have hL : (0 : ℝ) < L := Fact.out
  apply Lp.ext
  have h1 := twoToFin_ae L (physicalTwoParticleFourierModeLp L p)
  have h2 := (mp_piFinTwo L).quasiMeasurePreserving.ae_eq_comp
    (physicalTwoParticleFourierModeLp_ae L p)
  have h3 := coeFn_mixedTensorL2 (volume : Measure (AddCircle L))
    (fun i : Fin 2 => physicalFourierMode L (![p.1, p.2] i))
  have h4 : ∀ i : Fin 2, ∀ᵐ z ∂(Measure.pi fun _ : Fin 2 => (volume : Measure (AddCircle L))),
      physicalFourierMode L (![p.1, p.2] i) (z i) =
        (Real.sqrt L : ℂ)⁻¹ * fourier (T := L) (![p.1, p.2] i) (z i) := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin 2 => (volume : Measure (AddCircle L))) i).ae
      (physicalFourierMode_coeFn L _)
  filter_upwards [h1, h2, h3, h4 0, h4 1] with z hz1 hz2 hz3 hz40 hz41
  rw [hz1]
  refine hz2.trans ?_
  show physicalTwoParticleFourierMode L p (z 0, z 1) = _
  unfold fourierVecN
  rw [hz3, Fin.prod_univ_two, hz40, hz41]
  unfold physicalTwoParticleFourierMode
  have hs : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hs0 : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne'
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← hs]
  field_simp

end LiebLiniger.FixedPeriod.EXT.HamN
