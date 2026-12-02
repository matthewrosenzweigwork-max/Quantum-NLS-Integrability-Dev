import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheChiSector
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! LLFP-EXT-BETHE / EXT-TRANSFER-EIGENVALUE support (F2), third module: `χ_k ≠ 0` in `L²(J^N)` for
real pairwise distinct `k` and `ε > 0`.

Proof (a Vandermonde-type argument replaced by Dedekind/Artin independence of characters plus the
identity theorem, both from pinned Mathlib).  On the open increasing chamber
`x_0 < x_1 < ... < x_{N-1}` all signs `sgn(x_j - x_l)` (`l < j`) equal `+1`, so `χ_k` coincides with
the entire function `F(x) = Σ_P sgn(P) c_P exp(i Σ_a k_{Pa} x_a)`,
`c_P = ∏_{j>l} (k_{Pj} - k_{Pl} - iε)`.  If `χ_k = 0` a.e. on the box, then `F = 0` a.e. on a
nonempty open subset of the chamber contained in the box, hence everywhere there (continuity),
hence on all of `ℝ^N` (real-analytic identity theorem), hence all coefficients vanish
(characters `x ↦ exp(i⟨k∘P, x⟩)` of `(ℝ^N, +)` are pairwise distinct since `k` is injective).
But `Im(k_{Pj} - k_{Pl} - iε) = -ε ≠ 0`, so every `c_P ≠ 0`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators

namespace LiebLiniger.FixedPeriod.EXT.BetheChi
open LiebLiniger.FixedPeriod.Quantum

variable {N : ℕ}

/-- `c_P`-factor: `∏_{j>l} (κ_j - κ_l - iε)`, i.e. `chamberFactor` with all signs `+1`. -/
def chamberCoeff (ε : ℝ) (κ : Fin N → ℂ) : ℂ :=
  ∏ j : Fin N, ∏ l ∈ Finset.Iio j, (κ j - κ l - Complex.I * (ε : ℂ))

/-- The entire (real-analytic) expression equal to `χ_k` on the increasing chamber. -/
def betheChiIncr (ε : ℝ) (k : Fin N → ℂ) (x : Fin N → ℝ) : ℂ :=
  ∑ P : Equiv.Perm (Fin N),
    ((Equiv.Perm.sign P : ℤ) : ℂ) * chamberCoeff ε (k ∘ P) * planeWave (k ∘ P) x

/-- The open increasing chamber. -/
def incrChamber (N : ℕ) : Set (Fin N → ℝ) := {x | ∀ i j : Fin N, i < j → x i < x j}

theorem chamberFactor_eq_coeff (ε : ℝ) (κ : Fin N → ℂ) {x : Fin N → ℝ} (hx : x ∈ incrChamber N) :
    chamberFactor ε κ x = chamberCoeff ε κ := by
  unfold chamberFactor chamberCoeff
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun l hl => ?_
  have hlt : l < j := Finset.mem_Iio.mp hl
  rw [Real.sign_of_pos (sub_pos.mpr (hx l j hlt))]
  simp

theorem betheChi_eq_incr (ε : ℝ) (k : Fin N → ℂ) {x : Fin N → ℝ} (hx : x ∈ incrChamber N) :
    betheChi ε k x = betheChiIncr ε k x := by
  unfold betheChi betheChiIncr
  exact Finset.sum_congr rfl fun P _ => by rw [chamberFactor_eq_coeff ε _ hx]

theorem isOpen_incrChamber (N : ℕ) : IsOpen (incrChamber N) := by
  have : incrChamber N = ⋂ i : Fin N, ⋂ j : Fin N, ⋂ (_ : i < j), {x : Fin N → ℝ | x i < x j} := by
    ext x; simp [incrChamber]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt (continuous_apply i) (continuous_apply j)

/-! ### Analyticity -/

theorem analyticAt_planeWave (q : Fin N → ℂ) (x : Fin N → ℝ) : AnalyticAt ℝ (planeWave q) x := by
  unfold planeWave
  have hg : AnalyticAt ℝ (fun y : Fin N → ℝ => Complex.I * ∑ a, q a * (y a : ℂ)) x := by
    refine analyticAt_const.mul (Finset.analyticAt_fun_sum _ fun a _ => ?_)
    exact analyticAt_const.mul
      ((Complex.ofRealCLM.analyticAt _).comp ((ContinuousLinearMap.proj (R := ℝ) a).analyticAt x))
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp hg

theorem analyticAt_betheChiIncr (ε : ℝ) (k : Fin N → ℂ) (x : Fin N → ℝ) :
    AnalyticAt ℝ (betheChiIncr ε k) x := by
  unfold betheChiIncr
  exact Finset.analyticAt_fun_sum _ fun P _ => analyticAt_const.mul (analyticAt_planeWave _ x)

theorem continuous_betheChiIncr (ε : ℝ) (k : Fin N → ℂ) : Continuous (betheChiIncr ε k) := by
  unfold betheChiIncr
  exact continuous_finsetSum _ fun P _ => continuous_const.mul (continuous_planeWave _)

/-! ### Characters -/

/-- `x ↦ exp(i Σ_a q_a x_a)` as a character of `(ℝ^N, +)` (written multiplicatively). -/
def planeWaveChar (q : Fin N → ℂ) : Multiplicative (Fin N → ℝ) →* ℂ where
  toFun x := planeWave q (Multiplicative.toAdd x)
  map_one' := by simp [planeWave]
  map_mul' x y := by
    simp only [planeWave, toAdd_mul, Pi.add_apply, Complex.ofReal_add, mul_add,
      Finset.sum_add_distrib, ← Complex.exp_add]

theorem planeWave_single (q : Fin N → ℂ) (a : Fin N) (t : ℝ) :
    planeWave q (Pi.single a t) = Complex.exp (Complex.I * (q a * (t : ℂ))) := by
  unfold planeWave
  congr 2
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem eq_of_planeWave_real_single {u v : ℝ}
    (h : ∀ t : ℝ, Complex.exp (Complex.I * ((u : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((v : ℂ) * (t : ℂ)))) : u = v := by
  by_contra hne
  have hu : (u : ℂ) - v ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
  have h1 := h (Real.pi / (u - v))
  have h2 : Complex.exp (Complex.I * ((u : ℂ) * ((Real.pi / (u - v) : ℝ) : ℂ))) /
      Complex.exp (Complex.I * ((v : ℂ) * ((Real.pi / (u - v) : ℝ) : ℂ))) = 1 := by
    rw [h1, div_self (Complex.exp_ne_zero _)]
  rw [← Complex.exp_sub] at h2
  have h3 : Complex.I * ((u : ℂ) * ((Real.pi / (u - v) : ℝ) : ℂ)) -
      Complex.I * ((v : ℂ) * ((Real.pi / (u - v) : ℝ) : ℂ)) = Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem planeWaveChar_injective {κ : Fin N → ℝ} (hκ : Function.Injective κ) :
    Function.Injective fun P : Equiv.Perm (Fin N) =>
      planeWaveChar ((fun a => (κ a : ℂ)) ∘ P) := by
  intro P Q hPQ
  refine Equiv.ext fun a => ?_
  have key : ∀ t : ℝ, Complex.exp (Complex.I * ((κ (P a) : ℂ) * (t : ℂ))) =
      Complex.exp (Complex.I * ((κ (Q a) : ℂ) * (t : ℂ))) := by
    intro t
    have := congrArg (fun f : Multiplicative (Fin N → ℝ) →* ℂ => f (Multiplicative.ofAdd (Pi.single a t)))
      hPQ
    simpa [planeWaveChar, planeWave_single] using this
  exact hκ (eq_of_planeWave_real_single key)

theorem chamberCoeff_ne_zero {ε : ℝ} (hε : ε ≠ 0) (κ : Fin N → ℝ) (P : Equiv.Perm (Fin N)) :
    chamberCoeff ε ((fun a => (κ a : ℂ)) ∘ P) ≠ 0 := by
  unfold chamberCoeff
  refine Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun l _ => ?_
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hε this

/-- The coefficients of `betheChiIncr` are all nonzero, hence it is not identically zero. -/
theorem betheChiIncr_ne_zero {ε : ℝ} (hε : ε ≠ 0) {κ : Fin N → ℝ} (hκ : Function.Injective κ) :
    ∃ x, betheChiIncr ε (fun a => (κ a : ℂ)) x ≠ 0 := by
  by_contra hall'
  have hall : ∀ x, betheChiIncr ε (fun a => (κ a : ℂ)) x = 0 := fun x =>
    by_contra fun h => hall' ⟨x, h⟩
  have hli := (linearIndependent_monoidHom (Multiplicative (Fin N → ℝ)) ℂ).comp _
    (planeWaveChar_injective hκ)
  rw [Fintype.linearIndependent_iff] at hli
  have hsum := hli (fun P => ((Equiv.Perm.sign P : ℤ) : ℂ) *
    chamberCoeff ε ((fun a => (κ a : ℂ)) ∘ P)) (by
      funext x
      have := hall (Multiplicative.toAdd x)
      simpa [betheChiIncr, planeWaveChar, mul_assoc, Finset.sum_apply] using this) 1
  have h1 : ((Equiv.Perm.sign (1 : Equiv.Perm (Fin N)) : ℤ) : ℂ) *
      chamberCoeff ε ((fun a => (κ a : ℂ)) ∘ (1 : Equiv.Perm (Fin N))) ≠ 0 := by
    refine mul_ne_zero ?_ (chamberCoeff_ne_zero hε κ 1)
    simp
  exact h1 hsum

/-- The key analytic step: `betheChiIncr` cannot vanish on a nonempty open set. -/
theorem not_eventuallyEq_zero_betheChiIncr {ε : ℝ} (hε : ε ≠ 0) {κ : Fin N → ℝ}
    (hκ : Function.Injective κ) (z₀ : Fin N → ℝ) :
    ¬ (betheChiIncr ε (fun a => (κ a : ℂ)) =ᶠ[𝓝 z₀] 0) := by
  intro hz
  obtain ⟨x, hx⟩ := betheChiIncr_ne_zero hε hκ
  have han : AnalyticOnNhd ℝ (betheChiIncr ε (fun a => (κ a : ℂ))) Set.univ :=
    fun y _ => analyticAt_betheChiIncr ε _ y
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z₀) hz (Set.mem_univ x)
  exact hx this

end LiebLiniger.FixedPeriod.EXT.BetheChi
