import NlsGge.InfiniteVolume.Hierarchy.LocalizationModelOps
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommute
import NlsGge.InfiniteVolume.Hierarchy.UniquenessMeasurability
import NlsGge.InfiniteVolume.Hierarchy.GeneratorsVariationalAnalytic

/-!
# HI-14 inner-product model: time derivatives (hard-chain, round 64)

* `fam U s ∈ SCSpace` for a jointly smooth `U(s,x)` supported in `|x| ≤ R` uniformly in `s`;
  `hasDerivAt_fam`: `s ↦ fam U s` is differentiable in `SCSpace` with derivative `fam V t`, `V = ∂_s U`
  (the `hf` hypothesis of `modified_energy_deriv`, after identifying `V` with `J₀ A f + F` pointwise).
* `hasDerivAt_opSC_fam` (the `hAf` hypothesis): for time-dependent smooth coefficients `C s` with time derivative `Ct s`
  (jointly continuous), `s ↦ A(s) f(s) = opSC j (C s) (fam U s)` has derivative
  `opSC j (Ct t) (fam U t) + opSC j (C t) (fam V t)` — the product rule `∂_t(A f) = A' f + A f'`, with the commutation
  `∂_t ∂_x^k U = ∂_x^k ∂_t U` from static's `time_spatial_commute` (LocalizationCommute).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy.LocalizationModel

open NlsGge.InfiniteVolume.Hierarchy

theorem tsupport_subset_of_vanish {g : ℝ → ℂ} {R : ℝ} (h : ∀ x, R < |x| → g x = 0) :
    tsupport g ⊆ Icc (-R) R := by
  refine closure_minimal (fun x hx => ?_) isClosed_Icc
  by_contra hn
  apply hx
  apply h
  rw [mem_Icc, not_and_or, not_le, not_le] at hn
  rcases hn with hn | hn
  · exact lt_abs.mpr (Or.inr (by linarith))
  · exact lt_abs.mpr (Or.inl hn)

theorem iteratedDeriv_vanish {g : ℝ → ℂ} {R : ℝ} (h : ∀ x, R < |x| → g x = 0) (k : ℕ) (x : ℝ)
    (hx : x ∉ Icc (-R) R) : iteratedDeriv k g x = 0 :=
  iteratedDeriv_eq_zero_of_notMem g k x fun h' => hx (tsupport_subset_of_vanish h h')

/-- the slice family -/
def fam (U : ℝ → ℝ → ℂ) (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2)) (R : ℝ)
    (hR : ∀ s x, R < |x| → U s x = 0) (s : ℝ) : SCSpace :=
  mk (U s) (UniquenessGeneric.contDiff_slice (F := fun p : ℝ × ℝ => U p.1 p.2) hU s)
    (HasCompactSupport.intro' isCompact_Icc isClosed_Icc fun x hx => by
      by_contra h0
      exact hx (tsupport_subset_of_vanish (hR s) (subset_tsupport _ (Function.mem_support.mpr h0))))

@[simp] theorem fn_fam (U : ℝ → ℝ → ℂ) (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2)) (R : ℝ)
    (hR : ∀ s x, R < |x| → U s x = 0) (s : ℝ) : fn (fam U hU R hR s) = U s := rfl

theorem vanish_deriv {U V : ℝ → ℝ → ℂ} (hUV : ∀ s x, HasDerivAt (fun τ => U τ x) (V s x) s) {R : ℝ}
    (hR : ∀ s x, R < |x| → U s x = 0) : ∀ s x, R < |x| → V s x = 0 := by
  intro s x hx
  have h0 : (fun τ => U τ x) = fun _ => (0 : ℂ) := funext fun τ => hR τ x hx
  have := hUV s x
  rw [h0] at this
  exact this.unique (hasDerivAt_const s 0)

/-- `hf`: the family is differentiable in `SCSpace` -/
theorem hasDerivAt_fam {U V : ℝ → ℝ → ℂ} (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2))
    (hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V p.1 p.2)) (hUV : ∀ s x, HasDerivAt (fun τ => U τ x) (V s x) s)
    {R : ℝ} (hR : ∀ s x, R < |x| → U s x = 0) (t : ℝ) :
    HasDerivAt (fam U hU R hR) (fam V hV R (vanish_deriv hUV hR) t) t := by
  refine hasDerivAt_family (fam U hU R hR) (fam V hV R (vanish_deriv hUV hR)) (Icc (-R) R) isCompact_Icc ?_ ?_
    (fun s x => hUV s x) hV.continuous t
  · intro s x hx
    exact iteratedDeriv_vanish (hR s) 0 x hx
  · intro s x hx
    exact iteratedDeriv_vanish (vanish_deriv hUV hR s) 0 x hx

/-- the time-derivative operator `A' = ∑ ∂_tC_ν ∂^ν` (no principal part) on the model space -/
def remSC (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hCf : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (f : SCSpace) : SCSpace :=
  mk (remainderOp j Cf (fn f))
    (ContDiff.sum fun ν _ => (hCf ν).clm_apply (iteratedDeriv_smooth (fn_smooth f) ν))
    (hasCompactSupport_finset_sum _ _ fun ν _ =>
      (iteratedDeriv_compact (fn_cpt f) ν).mono fun x hx h0 => hx (by simp [h0]))

@[simp] theorem fn_remSC (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (hCf : ∀ ν, ContDiff ℝ ∞ (Cf ν)) (f : SCSpace) :
    fn (remSC j Cf hCf f) = remainderOp j Cf (fn f) := rfl

/-- `hAf`: the product rule for `s ↦ A(s) f(s)` -/
theorem hasDerivAt_opSC_fam (j : ℕ) (C Ct : ℝ → ℕ → ℝ → ℂ →L[ℝ] ℂ)
    (hC : ∀ s ν, ContDiff ℝ ∞ (C s ν)) (hCt : ∀ s ν, ContDiff ℝ ∞ (Ct s ν))
    (hCd : ∀ s ν x, HasDerivAt (fun τ => C τ ν x) (Ct s ν x) s)
    (hCc : ∀ ν, Continuous (fun p : ℝ × ℝ => C p.1 ν p.2))
    (hCtc : ∀ ν, Continuous (fun p : ℝ × ℝ => Ct p.1 ν p.2))
    {U V : ℝ → ℝ → ℂ} (hU : ContDiff ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2))
    (hV : ContDiff ℝ ∞ (fun p : ℝ × ℝ => V p.1 p.2)) (hUV : ∀ s x, HasDerivAt (fun τ => U τ x) (V s x) s)
    {R : ℝ} (hR : ∀ s x, R < |x| → U s x = 0) (t : ℝ) :
    HasDerivAt (fun s => opSC j (C s) (hC s) (fam U hU R hR s))
      (remSC j (Ct t) (hCt t) (fam U hU R hR t) +
        opSC j (C t) (hC t) (fam V hV R (vanish_deriv hUV hR) t)) t := by
  have hVR := vanish_deriv hUV hR
  -- pointwise derivative of the spatial jets
  have hjet : ∀ (k : ℕ) (s x : ℝ), HasDerivAt (fun τ => iteratedDeriv k (U τ) x) (iteratedDeriv k (V s) x) s :=
    fun k s x => time_spatial_commute (c := s - 1) (d := s + 1) U V hU.contDiffOn
      (fun τ _ y => hUV τ y) k s ⟨by linarith, by linarith⟩ x
  have hjc : ∀ k, Continuous (fun p : ℝ × ℝ => iteratedDeriv k (U p.1) p.2) := fun k =>
    UniquenessGeneric.continuous_slice_jet (F := fun p : ℝ × ℝ => U p.1 p.2) hU k
  have hjcV : ∀ k, Continuous (fun p : ℝ × ℝ => iteratedDeriv k (V p.1) p.2) := fun k =>
    UniquenessGeneric.continuous_slice_jet (F := fun p : ℝ × ℝ => V p.1 p.2) hV k
  refine hasDerivAt_family (fun s => opSC j (C s) (hC s) (fam U hU R hR s))
    (fun s => remSC j (Ct s) (hCt s) (fam U hU R hR s) + opSC j (C s) (hC s) (fam V hV R hVR s))
    (Icc (-R) R) isCompact_Icc ?_ ?_ ?_ ?_ t
  · intro s x hx
    simp only [fn_opSC, fn_fam, hiOperator, principalOp, remainderOp]
    rw [iteratedDeriv_vanish (hR s) _ x hx, mul_zero, zero_add]
    exact Finset.sum_eq_zero fun ν _ => by rw [iteratedDeriv_vanish (hR s) _ x hx, map_zero]
  · intro s x hx
    simp only [fn_add, Pi.add_apply, fn_opSC, fn_remSC, fn_fam, hiOperator, principalOp, remainderOp,
      fun k => iteratedDeriv_vanish (hR s) k x hx, fun k => iteratedDeriv_vanish (hVR s) k x hx, map_zero,
      mul_zero, zero_add, Finset.sum_const_zero, add_zero]
  · intro s x
    simp only [fn_add, Pi.add_apply, fn_opSC, fn_remSC, fn_fam, hiOperator, principalOp, remainderOp]
    have hp := (hjet (2 * j) s x).const_mul ((((-1 : ℝ) ^ j : ℝ) : ℂ))
    have hr : HasDerivAt (fun τ => ∑ ν ∈ Finset.range (2 * j - 1), C τ ν x (iteratedDeriv ν (U τ) x))
        (∑ ν ∈ Finset.range (2 * j - 1), (Ct s ν x (iteratedDeriv ν (U s) x) + C s ν x (iteratedDeriv ν (V s) x))) s :=
      HasDerivAt.fun_sum fun ν _ => (hCd s ν x).clm_apply (hjet ν s x)
    convert hp.add hr using 1
    rw [Finset.sum_add_distrib]; ring
  · simp only [fn_add, fn_opSC, fn_remSC, fn_fam, hiOperator, principalOp, remainderOp]
    refine Continuous.add ?_ ?_
    · exact continuous_finset_sum _ fun ν _ => (hCtc ν).clm_apply (hjc ν)
    · refine (continuous_const.mul (hjcV _)).add (continuous_finset_sum _ fun ν _ => (hCc ν).clm_apply (hjcV ν))

end NlsGge.InfiniteVolume.Hierarchy.LocalizationModel
