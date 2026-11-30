import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.Hierarchy.Energy
import NlsGge.InfiniteVolume.Hierarchy.Generators
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# HI-09 and HI-10: exact contracts and supporting proofs (CP7 hierarchy, round 53)


Literal helper definitions and full target Props below are copied from the independently
approved Terra r62 probes. Names ending in `Probe` are retained to preserve their exact ABI.
The open temporal identity, mixed estimate and time-box estimate are explicit named
Props, never axioms. Conditional assemblies do not certify the source theorems.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate ENNReal NNReal

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe

/-- Source extension to every integer grade, including all out-of-range grades. -/
def coefficient (n : ℕ) (m : ℤ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 1 ≤ m ∧ m ≤ (n : ℤ) + 1 then
    NlsGge.Hierarchy.Positive.gradedComponent n m.toNat u x else 0

/-- Coefficient of ζ^ℓ in the literal temporal matrix after z = iζ/2.
The three entries (0,0), (0,1), (1,0) are α, β-temp, γ. -/
def matrixCoefficient (j ℓ : ℕ) (u : ℝ → ℂ) (x : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if ℓ ≤ 2 * j then
    ((-Complex.I * (2 : ℂ) ^ (2 * j) / 2) * (Complex.I / 2) ^ ℓ) •
      generatorMatrix u (fun y => conj (u y)) (2 * j - ℓ) x
  else 0

/-- Smooth pointwise j-th hierarchy solution; no integrability or growth premise. -/
def IsSolution (j : ℕ) (u : ℝ → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun z : ℝ × ℝ => u z.1 z.2) ∧
    ∀ t x : ℝ, HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t

/-- A genuine finite set of generators, with one real time for each member. -/
def IsJointSolution (S : Finset ℕ) (u : (S → ℝ) → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun z : (S → ℝ) × ℝ => u z.1 z.2) ∧
    ∀ (j : S) (t : S → ℝ) (x : ℝ),
      HasDerivAt (fun s => u (Function.update t j s) x)
        (hiGenerator (j : ℕ) (u t) x) (t j)

/-- Directional derivative in the j-th coordinate. -/
def timeDerivative {S : Finset ℕ} (j : S) (f : (S → ℝ) → ℂ) : (S → ℝ) → ℂ :=
  fun t => fderiv ℝ f t (Pi.single j 1)

/-- Multi-index partial: apply coordinate derivatives in increasing generator order.
For smooth functions the order is immaterial; α j is the number in coordinate j. -/
def mixedTimeDerivative {S : Finset ℕ} (α : S → ℕ) (f : (S → ℝ) → ℂ) :
    (S → ℝ) → ℂ :=
  ((Finset.univ : Finset S).sort (fun a b => (a : ℕ) ≤ (b : ℕ))).foldr
    (fun j h => ((timeDerivative j)^[α j]) h) f

end NlsGge.InfiniteVolume.Hierarchy.CP7HI09Probe

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe

/-- Literal time-coordinate basis vectors, and the spatial direction `none`. -/
def coordinateDirection {ι : Type} [Fintype ι] [DecidableEq ι]
    (i : Option ι) : (ι → ℝ) × ℝ :=
  match i with
  | some j => (Pi.single j 1, 0)
  | none => (0, 1)

/-- An ordered mixed partial, including order zero. Smoothness is a theorem premise. -/
def mixedJet {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℝ → ℂ) {k : ℕ} (α : Fin k → Option ι)
    (t : ι → ℝ) (x : ℝ) : ℂ :=
  iteratedFDeriv ℝ k (fun z : (ι → ℝ) × ℝ => u z.1 z.2) (t, x)
    (fun i => coordinateDirection (α i))

/-- Smooth joint solutions for exactly the generators selected by `g`. -/
def IsJointSolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) (u : (ι → ℝ) → ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2) ∧
    ∀ (j : ι) (t : ι → ℝ) (x : ℝ),
      HasDerivAt (fun s => u (Function.update t j s) x)
        (hiGenerator (g j) (u t) x) (t j)

/-- Every mixed partial is subpolynomial in space on every compact time box. -/
def MixedSubpolynomial {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : (ι → ℝ) → ℝ → ℂ) : Prop :=
  ∀ (k : ℕ) (α : Fin k → Option ι) (a b : ι → ℝ), a ≤ b →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖mixedJet u α t x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2)

/-- Spatial energy with the exact closed spatial window; it may be infinite. -/
def spatialEnergy {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (t : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (-L) L, positiveEnergy c aH rH (u t) x

/-- Complete-lattice supremum over ALL real times in the box. -/
def boxEnergy {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (a b : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ⨆ t ∈ Icc a b, spatialEnergy c aH rH u t L

end NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe

namespace NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe

/-- Radius-one spacetime energy, in finite-product Lebesgue measure. -/
def boxIntegral {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (a b : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Icc a b, spatialEnergy c aH rH u t L

/-- The exact finite spatial-jet maximum on the enlarged compact box.
Boundedness and nonemptiness under the target premises remain proof obligations. -/
def jetSup {ι : Type} [Fintype ι] (A : ℕ) (u : (ι → ℝ) → ℝ → ℂ)
    (a b : ι → ℝ) (L : ℝ) : ℝ :=
  sSup {z : ℝ | ∃ m : ℕ, m ≤ A ∧ ∃ t ∈ Icc a b, ∃ x ∈ Icc (-L) L,
    z = ‖iteratedDeriv m (u t) x‖}

end NlsGge.InfiniteVolume.Hierarchy.CP7HI10Probe

namespace NlsGge.InfiniteVolume.Hierarchy

open CP7HI09Probe

/-- Exact first assertion of HI-09, including every integer grade. Open input. -/
def temporalIdentityStatement : Prop :=
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ) (t x : ℝ),
      deriv (fun s => coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x))

/-- Exact second assertion of HI-09. Constants are chosen before the solution and grade. -/
def mixedTemporalEstimateStatement : Prop :=
(∀ (S : Finset ℕ) (α : S → ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative α (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, α j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * α j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x)

/-- Full approved HI-09 proposition. This definition asserts no proof. -/
def hi09Statement : Prop :=
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ) (t x : ℝ),
      deriv (fun s => coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x)) ∧
    (∀ (S : Finset ℕ) (α : S → ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative α (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, α j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * α j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x)

theorem hi09_of_temporalIdentity_mixedEstimate
    (hIdentity : temporalIdentityStatement) (hMixed : mixedTemporalEstimateStatement) :
    hi09Statement := ⟨hIdentity, hMixed⟩

open CP7HI10Probe

/-- Exact uniform first assertion of HI-10. The Hilbert-valued box estimate remains open. -/
def timeBoxEstimateStatement : Prop :=
    ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
        CP7HI10Probe.IsJointSolution (fun j : Fin (n + 1) => j.val) u →
        (∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
            ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
              boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L)

/-- Full approved HI-10 proposition, including the growth consequence. -/
def hi10Statement : Prop :=
    ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
    ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
    ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
      ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
        CP7HI10Probe.IsJointSolution (fun j : Fin (n + 1) => j.val) u →
        (∀ L : ℝ, 1 ≤ L →
          boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
            ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
              boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L) ∧
        (MixedSubpolynomial u →
          (∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L ≤
              ENNReal.ofReal (D * L ^ (1 + δ))) →
          ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
            boxEnergy c aH (1 / 2) u (fun _ => -T) (fun _ => T) L ≤
              ENNReal.ofReal (D * L ^ (1 + ε)))

/-! ## HI-09: boundary grades and the order-zero mixed estimate -/

namespace TemporalSupport
open CP7HI09Probe

/-- All nonpositive integer grades vanish by the approved zero extension. -/
theorem coefficient_of_nonpos (n : ℕ) (m : ℤ) (hm : m ≤ 0)
    (u : ℝ → ℂ) (x : ℝ) : coefficient n m u x = 0 := by
  simp only [coefficient, ite_eq_right (by omega : ¬(1 ≤ m ∧ m ≤ (n : ℤ) + 1))]

/-- In-range integer extension agrees with the actual positive component. -/
theorem coefficient_nat (n m : ℕ) (hm : m ∈ Finset.Icc 1 (n + 1))
    (u : ℝ → ℂ) (x : ℝ) :
    coefficient n (m : ℤ) u x = NlsGge.Hierarchy.Positive.gradedComponent n m u x := by
  have hb := Finset.mem_Icc.mp hm
  simp only [coefficient, Int.toNat_natCast]
  rw [ite_eq_left (by exact_mod_cast hb)]

/-- The HI-09 temporal identity for every nonpositive grade, with no solution premise. -/
theorem temporal_identity_nonpos (j n : ℕ) (m : ℤ) (hm : m ≤ 0)
    (u : ℝ → ℝ → ℂ) (t x : ℝ) :
    deriv (fun s => coefficient n m (u s) x) t =
      (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1), (-Complex.I) ^ ℓ *
        (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
          2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
          matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x) := by
  by_cases hzero : m = 0
  · subst m
    simp only [coefficient_of_nonpos n 0 le_rfl, deriv_const, Int.cast_zero, zero_mul]
  · have hm1 : m + 1 ≤ 0 := by omega
    simp only [coefficient_of_nonpos n m hm, deriv_const,
      coefficient_of_nonpos _ (m - 1) (by omega), coefficient_of_nonpos _ m hm,
      coefficient_of_nonpos _ (m + 1) hm1, mul_zero, sub_self, Finset.sum_const_zero]

/-- Differentiation of order zero is the identity, independently of the coordinate order. -/
theorem mixedTimeDerivative_zero {S : Finset ℕ} (f : (S → ℝ) → ℂ) :
    mixedTimeDerivative (fun _ : S => 0) f = f := by
  simp only [mixedTimeDerivative, Function.iterate_zero, id_eq]
  generalize ((Finset.univ : Finset S).sort (fun a b => (a : ℕ) ≤ (b : ℕ))) = l
  induction l with
  | nil => rfl
  | cons a l ih => exact ih

/-- Base case of the source mixed-time induction: exact density with A=M=0 and C=1. -/
theorem mixed_estimate_zero (S : Finset ℕ) (u : (S → ℝ) → ℝ → ℂ)
    (n : ℕ) (t : S → ℝ) (x : ℝ) :
    (∑ m ∈ Finset.Icc 1 (n + 1),
      ‖mixedTimeDerivative (fun _ : S => 0) (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) =
      NlsGge.Hierarchy.Positive.density n (u t) x := by
  simp only [mixedTimeDerivative_zero, NlsGge.Hierarchy.Positive.density]
  exact Finset.sum_congr rfl fun m hm => by rw [coefficient_nat n m hm]

end TemporalSupport

namespace TimeBoxSupport
open CP7HI10Probe

/-- Spatial slice derivatives are the literal mixed jets in the spatial direction.
The joint smoothness premise justifies the calculus identity before it is used. -/
theorem iteratedDeriv_eq_spatial_mixedJet {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (m : ℕ) (t : ι → ℝ) (x : ℝ) :
    iteratedDeriv m (u t) x = mixedJet u (fun _ : Fin m => none) t x := by
  let F : ((ι → ℝ) × ℝ) → ℂ := fun z => u z.1 z.2
  let G : ((ι → ℝ) × ℝ) → ℂ := fun z => F ((t, 0) + z)
  have hG : ContDiff ℝ ∞ G := hu.comp (contDiff_const.add contDiff_id)
  have he := (ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ).iteratedFDeriv_comp_right hG x
    (i := m) (by simp)
  have hfun : u t = G ∘ ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ := by
    funext y
    simp only [Function.comp_apply, ContinuousLinearMap.inr_apply, G, F,
      Prod.fst_add, Prod.snd_add, add_zero, zero_add]
  rw [hfun, iteratedDeriv_eq_iteratedFDeriv, he]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.inr_apply, G, iteratedFDeriv_comp_add_left]
  simp only [Prod.mk_add_mk, add_zero, zero_add, mixedJet, coordinateDirection, F]

/-- Uniform pointwise bounds for every finite collection of spatial jets follow
from the approved mixed-subpolynomial assumption. -/
theorem finite_spatial_jets_subpolynomial {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (hsp : MixedSubpolynomial u) (A : ℕ) (a b : ι → ℝ) (hab : a ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m ≤ A, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) := by
  classical
  have h : ∀ m : Fin (A + 1), ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x : ℝ,
      ‖iteratedDeriv m.val (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) := by
    intro m
    obtain ⟨C, hC⟩ := hsp m.val (fun _ => none) a b hab ε hε
    exact ⟨C, fun t ht x => by rw [iteratedDeriv_eq_spatial_mixedJet hu]; exact hC t ht x⟩
  choose C hC using h
  refine ⟨∑ m : Fin (A + 1), max 0 (C m), Finset.sum_nonneg (fun _ _ => le_max_left _ _), ?_⟩
  intro m hm t ht x
  let k : Fin (A + 1) := ⟨m, by omega⟩
  have hbound : C k ≤ ∑ i : Fin (A + 1), max 0 (C i) :=
    (le_max_right _ _).trans (Finset.single_le_sum (fun i _ => le_max_left 0 (C i))
      (Finset.mem_univ k))
  exact (hC k t ht x).trans (mul_le_mul_of_nonneg_right hbound (Real.rpow_nonneg (by positivity) _))

end TimeBoxSupport

namespace TimeBoxSupport
open CP7HI10Probe

/-- The fixed spatial window changes the subpolynomial weight by a constant only. -/
theorem window_rpow_bound {L x ε : ℝ} (hL : 1 ≤ L) (hx : x ∈ Icc (-L) L)
    (hε : 0 ≤ ε) :
    (1 + x ^ 2) ^ (ε / 2) ≤ (2 : ℝ) ^ (ε / 2) * L ^ ε := by
  have hL0 : 0 ≤ L := le_trans zero_le_one hL
  have hx2 : x ^ 2 ≤ L ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (by linarith [hx.1] : 0 ≤ L + x)]
  calc
    (1 + x ^ 2) ^ (ε / 2) ≤ (2 * L ^ 2) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (L - 1)]) (by positivity)
    _ = (2 : ℝ) ^ (ε / 2) * L ^ ε := by
      rw [Real.mul_rpow (by norm_num) (sq_nonneg L)]
      congr 1
      rw [← Real.rpow_natCast L 2, ← Real.rpow_mul hL0]
      congr 1
      ring

/-- Nonnegative functions subpolynomial in the real spatial radius L≥1. -/
def SubpolynomialOnRadii (f : ℝ → ℝ) : Prop :=
  (∀ L : ℝ, 1 ≤ L → 0 ≤ f L) ∧
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → f L ≤ C * L ^ ε

theorem SubpolynomialOnRadii.const {c : ℝ} (hc : 0 ≤ c) :
    SubpolynomialOnRadii (fun _ => c) :=
  ⟨fun _ _ => hc, fun _ε hε => ⟨c, fun _L hL =>
    le_mul_of_one_le_right hc (Real.one_le_rpow hL hε.le)⟩⟩

theorem SubpolynomialOnRadii.add {f g : ℝ → ℝ}
    (hf : SubpolynomialOnRadii f) (hg : SubpolynomialOnRadii g) :
    SubpolynomialOnRadii (fun L => f L + g L) := by
  refine ⟨fun L hL => add_nonneg (hf.1 L hL) (hg.1 L hL), fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 ε hε
  obtain ⟨D, hD⟩ := hg.2 ε hε
  exact ⟨C + D, fun L hL => by simpa only [add_mul] using add_le_add (hC L hL) (hD L hL)⟩

theorem SubpolynomialOnRadii.mul {f g : ℝ → ℝ}
    (hf : SubpolynomialOnRadii f) (hg : SubpolynomialOnRadii g) :
    SubpolynomialOnRadii (fun L => f L * g L) := by
  refine ⟨fun L hL => mul_nonneg (hf.1 L hL) (hg.1 L hL), fun ε hε => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 (ε / 2) (by positivity)
  obtain ⟨D, hD⟩ := hg.2 (ε / 2) (by positivity)
  refine ⟨C * D, fun L hL => ?_⟩
  calc
    f L * g L ≤ (C * L ^ (ε / 2)) * (D * L ^ (ε / 2)) :=
      mul_le_mul (hC L hL) (hD L hL) (hg.1 L hL) ((hf.1 L hL).trans (hC L hL))
    _ = C * D * L ^ ε := by
      have hp : L ^ (ε / 2) * L ^ (ε / 2) = L ^ ε := by
        rw [← Real.rpow_add (by linarith : 0 < L)]
        congr 1
        ring
      calc
        (C * L ^ (ε / 2)) * (D * L ^ (ε / 2)) =
          C * D * (L ^ (ε / 2) * L ^ (ε / 2)) := by ring
        _ = _ := by rw [hp]

theorem SubpolynomialOnRadii.pow {f : ℝ → ℝ} (hf : SubpolynomialOnRadii f) (M : ℕ) :
    SubpolynomialOnRadii (fun L => f L ^ M) := by
  induction M with
  | zero => simpa only [pow_zero] using SubpolynomialOnRadii.const (c := 1) zero_le_one
  | succ M ih => simpa only [pow_succ] using ih.mul hf

/-- The exact real jet supremum is nonnegative and has the required uniform growth.
The pointwise bound also establishes that its defining set is bounded above. -/
theorem jetSup_subpolynomial {ι : Type} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2))
    (hsp : MixedSubpolynomial u) (A : ℕ) (a b : ι → ℝ) (hab : a ≤ b) :
    SubpolynomialOnRadii (fun L => jetSup A u a b L) := by
  refine ⟨fun L _ => Real.sSup_nonneg ?_, fun ε hε => ?_⟩
  · rintro z ⟨m, hm, t, ht, x, hx, rfl⟩
    exact norm_nonneg _
  · obtain ⟨C, hC0, hC⟩ := finite_spatial_jets_subpolynomial hu hsp A a b hab ε hε
    refine ⟨C * (2 : ℝ) ^ (ε / 2), fun L hL => ?_⟩
    apply Real.sSup_le _ (by positivity)
    rintro z ⟨m, hm, t, ht, x, hx, rfl⟩
    calc
      ‖iteratedDeriv m (u t) x‖ ≤ C * (1 + x ^ 2) ^ (ε / 2) := hC m hm t ht x
      _ ≤ C * ((2 : ℝ) ^ (ε / 2) * L ^ ε) :=
        mul_le_mul_of_nonneg_left (window_rpow_bound hL hx hε.le) hC0
      _ = _ := by ring

/-- Scalar absorption for extended nonnegative energies. Only the first spacetime
energy growth estimate is used; no higher moment or continuity is required. -/
theorem energy_growth_of_subpolynomial_factor {E I : ℝ → ℝ≥0∞} {f : ℝ → ℝ}
    (hf : SubpolynomialOnRadii f) {C : ℝ} (hC : 0 ≤ C)
    (hEI : ∀ L : ℝ, 1 ≤ L → E L ≤ ENNReal.ofReal (C * f L) * I L)
    (hI : ∀ δ : ℝ, 0 < δ → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
      I L ≤ ENNReal.ofReal (D * L ^ (1 + δ))) :
    ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, ∀ L : ℝ, 1 ≤ L →
      E L ≤ ENNReal.ofReal (D * L ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨K, hK⟩ := hf.2 (ε / 2) (by positivity)
  obtain ⟨D, hD⟩ := hI (ε / 2) (by positivity)
  refine ⟨C * max 0 K * max 0 D, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have hK' : f L ≤ max 0 K * L ^ (ε / 2) :=
    (hK L hL).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0.le _))
  have hD' : I L ≤ ENNReal.ofReal (max 0 D * L ^ (1 + ε / 2)) :=
    (hD L hL).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hL0.le _)))
  calc
    E L ≤ ENNReal.ofReal (C * f L) * I L := hEI L hL
    _ ≤ ENNReal.ofReal (C * (max 0 K * L ^ (ε / 2))) *
        ENNReal.ofReal (max 0 D * L ^ (1 + ε / 2)) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hK' hC)) hD'
    _ = ENNReal.ofReal ((C * max 0 K * max 0 D) * L ^ (1 + ε)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      calc
        C * (max 0 K * L ^ (ε / 2)) * (max 0 D * L ^ (1 + ε / 2)) =
          (C * max 0 K * max 0 D) * (L ^ (ε / 2) * L ^ (1 + ε / 2)) := by ring
        _ = _ := by rw [← Real.rpow_add hL0]; congr 2; ring

end TimeBoxSupport

/-- Conditional HI-10 assembly: its exact uniform box estimate implies its entire
approved statement. The all-real-time subpolynomial consequence is proved here. -/
theorem hi10_of_timeBoxEstimate (hBox : timeBoxEstimateStatement) : hi10Statement := by
  intro aH cminus cplus haH hcminus hcc n T hT
  obtain ⟨A, M, C, hC, hBox⟩ := hBox aH cminus cplus haH hcminus hcc n T hT
  refine ⟨A, M, C, hC, fun c hc u hu => ⟨hBox c hc u hu, ?_⟩⟩
  intro hsp hI
  have hab : (fun _ : Fin (n + 1) => -T - 1) ≤ (fun _ => T + 1) :=
    fun _ => by linarith
  have hf := ((TimeBoxSupport.SubpolynomialOnRadii.const (c := 1) zero_le_one).add
    (TimeBoxSupport.jetSup_subpolynomial hu.1 hsp A _ _ hab)).pow M
  exact TimeBoxSupport.energy_growth_of_subpolynomial_factor hf hC.le (hBox c hc u hu) hI

namespace TimeBoxSupport
open CP7HI10Probe

/-- Actual finite density cutoff, in the same spatial window as the full energy. -/
def finiteSpatialEnergy {ι : Type} [Fintype ι] (c : ℕ → ℝ≥0) (aH rH : ℝ)
    (u : (ι → ℝ) → ℝ → ℂ) (N : ℕ) (t : ι → ℝ) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Icc (-L) L, ∑ k ∈ Finset.range N, ENNReal.ofReal
    (((c k : ℝ) * rH ^ (2 * k) /
      ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
      NlsGge.Hierarchy.Positive.density k (u t) x)

/-- Monotone convergence removes the density cutoff at each fixed real time.
Measurability is proved from the certified smooth-density API before this use. -/
theorem spatialEnergy_eq_iSup_finite {ι : Type} [Fintype ι]
    (c : ℕ → ℝ≥0) (aH rH : ℝ) (u : (ι → ℝ) → ℝ → ℂ)
    (t : ι → ℝ) (L : ℝ) (hu : ContDiff ℝ ∞ (u t)) :
    spatialEnergy c aH rH u t L = ⨆ N : ℕ, finiteSpatialEnergy c aH rH u N t L := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun k x => ENNReal.ofReal
    (((c k : ℝ) * rH ^ (2 * k) /
      ((k.factorial : ℝ) ^ 4 * ((k : ℝ) + 1) ^ aH)) *
      NlsGge.Hierarchy.Positive.density k (u t) x)
  have hf : ∀ k, Measurable (f k) := fun k =>
    ENNReal.measurable_ofReal.comp
      ((NlsGge.Hierarchy.Positive.continuous_density hu k).const_mul _).measurable
  change (∫⁻ x in Icc (-L) L, ∑' k, f k x) =
    ⨆ N : ℕ, ∫⁻ x in Icc (-L) L, ∑ k ∈ Finset.range N, f k x
  simp_rw [ENNReal.tsum_eq_iSup_nat]
  apply lintegral_iSup
  · intro N
    exact Finset.measurable_fun_sum _ (fun k _ => hf k)
  · intro N M hNM x
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hNM)

/-- Take the all-real-time supremum only AFTER the pointwise monotone limit.
There is no continuity or finiteness premise on the infinite energy. -/
theorem boxEnergy_le_of_finite_bound {ι : Type} [Fintype ι]
    (c : ℕ → ℝ≥0) (aH rH : ℝ) (u : (ι → ℝ) → ℝ → ℂ)
    (a b : ι → ℝ) (L : ℝ) (K : ℝ≥0∞)
    (hu : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (u t))
    (hN : ∀ N : ℕ, ∀ t ∈ Icc a b, finiteSpatialEnergy c aH rH u N t L ≤ K) :
    boxEnergy c aH rH u a b L ≤ K := by
  apply iSup₂_le
  intro t ht
  rw [spatialEnergy_eq_iSup_finite c aH rH u t L (hu t ht)]
  exact iSup_le (fun N => hN N t ht)

/-- Joint smoothness supplies the smooth spatial slices required above. -/
theorem smooth_spatial_slice {ι : Type} [Fintype ι]
    {u : (ι → ℝ) → ℝ → ℂ}
    (hu : ContDiff ℝ ∞ (fun z : (ι → ℝ) × ℝ => u z.1 z.2)) (t : ι → ℝ) :
    ContDiff ℝ ∞ (u t) := hu.comp (contDiff_const.prodMk contDiff_id)

end TimeBoxSupport

namespace TemporalSupport
open CP7HI09Probe

/-- The positive-grade part of the exact temporal identity. Nonpositive grades
are already proved above, so they are not an additional input. -/
def positiveGradeTemporalIdentityStatement : Prop :=
    (∀ (j : ℕ) (u : ℝ → ℝ → ℂ), IsSolution j u →
      ∀ (n : ℕ) (m : ℤ), 1 ≤ m → ∀ (t x : ℝ),
      deriv (fun s => coefficient n m (u s) x) t =
        (m : ℂ) * ∑ ℓ ∈ Finset.range (2 * j + 1),
          (-Complex.I) ^ ℓ *
            (matrixCoefficient j ℓ (u t) x 1 0 * coefficient (n + ℓ) (m - 1) (u t) x -
              2 * matrixCoefficient j ℓ (u t) x 0 0 * coefficient (n + ℓ) m (u t) x -
              matrixCoefficient j ℓ (u t) x 0 1 * coefficient (n + ℓ) (m + 1) (u t) x))

/-- The boundary proof discharges every nonpositive integer grade. -/
theorem temporalIdentity_of_positiveGrades (h : positiveGradeTemporalIdentityStatement) :
    temporalIdentityStatement := by
  intro j u hu n m t x
  by_cases hm : 1 ≤ m
  · exact h j u hu n m hm t x
  · exact temporal_identity_nonpos j n m (by omega) u t x

end TemporalSupport

/-- Conditional full HI-09, with its nonpositive-grade proof supplied internally.
The named inputs remain the positive-grade identity and exact mixed estimate. -/
theorem hi09_of_positiveGrades_mixedEstimate
    (hIdentity : TemporalSupport.positiveGradeTemporalIdentityStatement)
    (hMixed : mixedTemporalEstimateStatement) : hi09Statement :=
  hi09_of_temporalIdentity_mixedEstimate
    (TemporalSupport.temporalIdentity_of_positiveGrades hIdentity) hMixed

/-- Uniform finite-cutoff box estimate, with the exact constants, boxes and
spatial window required by HI-10. This is an explicit open input, not a theorem. -/
def finiteTimeBoxEstimateStatement : Prop :=
  ∀ (aH cminus cplus : ℝ), 2 < aH → 0 < cminus → cminus ≤ cplus →
  ∀ (n : ℕ) (T : ℝ), 1 ≤ T →
  ∃ A M : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ c : ℕ → ℝ≥0, (∀ k, cminus ≤ (c k : ℝ) ∧ (c k : ℝ) ≤ cplus) →
    ∀ u : (Fin (n + 1) → ℝ) → ℝ → ℂ,
      CP7HI10Probe.IsJointSolution (fun j : Fin (n + 1) => j.val) u →
      ∀ L : ℝ, 1 ≤ L → ∀ N : ℕ,
      ∀ t ∈ Icc (fun _ => -T) (fun _ => T),
        TimeBoxSupport.finiteSpatialEnergy c aH (1 / 2) u N t L ≤
          ENNReal.ofReal (C * (1 + jetSup A u (fun _ => -T - 1) (fun _ => T + 1) L) ^ M) *
            boxIntegral c aH 1 u (fun _ => -T - 1) (fun _ => T + 1) L

/-- The source pointwise limit and supremum argument turns the finite-cutoff
contract into the exact uniform box estimate, with the same constants. -/
theorem timeBoxEstimate_of_finiteCutoffs (hFinite : finiteTimeBoxEstimateStatement) :
    timeBoxEstimateStatement := by
  intro aH cminus cplus haH hcminus hcc n T hT
  obtain ⟨A, M, C, hC, hFinite⟩ := hFinite aH cminus cplus haH hcminus hcc n T hT
  refine ⟨A, M, C, hC, fun c hc u hu L hL => ?_⟩
  exact TimeBoxSupport.boxEnergy_le_of_finite_bound c aH (1 / 2) u _ _ L _
    (fun t _ => TimeBoxSupport.smooth_spatial_slice hu.1 t) (hFinite c hc u hu L hL)

/-- Conditional full HI-10 from the uniform finite-cutoff estimate.
Both the infinite-density limit and the subpolynomial consequence are proved. -/
theorem hi10_of_finiteTimeBoxEstimate (hFinite : finiteTimeBoxEstimateStatement) :
    hi10Statement := hi10_of_timeBoxEstimate (timeBoxEstimate_of_finiteCutoffs hFinite)

namespace TemporalSupport
open CP7HI09Probe

/-- Full exact mixed-estimate contract specialized to the zero multi-index,
with the uniform constants A=M=0 and C=1. No solution premise is needed in its proof. -/
theorem mixed_estimate_order_zero :
(∀ (S : Finset ℕ), ∃ (A M : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ u : (S → ℝ) → ℝ → ℂ, IsJointSolution S u →
      ∀ (n : ℕ) (t : S → ℝ) (x : ℝ),
        (∑ m ∈ Finset.Icc 1 (n + 1),
          ‖mixedTimeDerivative (fun _ : S => 0) (fun s => coefficient n (m : ℤ) (u s) x) t‖ ^ 2) ≤
        C * (1 + ∑ a ∈ Finset.range (A + 1), ‖iteratedDeriv a (u t) x‖) ^ M *
          ((n : ℝ) + 1) ^ (2 * ∑ j : S, (fun _ : S => 0) j) *
          ∑ ℓ ∈ Finset.range ((∑ j : S, 2 * (j : ℕ) * (fun _ : S => 0) j) + 1),
            NlsGge.Hierarchy.Positive.density (n + ℓ) (u t) x) := by
  intro S
  refine ⟨0, 0, 1, zero_le_one, fun u _ n t x => ?_⟩
  simp only [mixed_estimate_zero, Finset.sum_const_zero, mul_zero, zero_add,
    pow_zero, mul_one, Finset.range_one, Finset.sum_singleton, add_zero, one_mul]
  exact le_rfl

end TemporalSupport

end NlsGge.InfiniteVolume.Hierarchy
