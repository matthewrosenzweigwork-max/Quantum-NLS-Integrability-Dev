import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.Core
import NlsGge.InfiniteVolume.PositiveEnergy.UndampedDivergenceMO05.GaussianWeighted
import NlsGge.InfiniteVolume.Analysis.GevreyCutoffs

/-!
# MO-05 helper (hard-chain): the Gaussian step, CONDITIONAL on MO-15 and MO-17

`proof:MO-05`, first two paragraphs, for one auxiliary circle of length `L ≥ 1` and one nonzero
smooth cutoff `χ` supported in the open cell `(0, L)`, `φ = χ²` of Gevrey order `1 < σ < p/2`.

MO-15 and MO-17 enter ONLY as explicit hypotheses whose types are their approved statements:
* `MO17AbsoluteTraceStatement`: verbatim the approved type of

* `MO15ScalarTailStatement`: verbatim conjunct (1) of the approved

  `localizedRemainder` δ-unfolded to `remainderIntegral ∘ convexFieldOfCoeffs` (both are plain
  `def`s; the unfolding is definitional, so the certified MO-15 theorem discharges it by `.1`).
Nothing here asserts either statement.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO05

open NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis
open NlsGge.Hierarchy.Positive

/-- Verbatim type of the approved MO-17 command `physicalGaussian_absolute_localized_trace`. -/
def MO17AbsoluteTraceStatement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (_hβ : IsAdmissible p b β)
    (L : ℝ) (hL : 0 < L)
    (χ : ℝ → ℝ) (_hχ : ContDiff ℝ ∞ χ) (_hχper : Function.Periodic χ L)
    (_hχne : χ ≠ 0) (J₀ : ℕ),
    let γ := physicalGaussianLaw p b hp hb sc hsc L hL
    let c := ∫ x in (0 : ℝ)..L, χ x ^ 2
    let Y := fun (J : ℕ) (u : SmoothPeriodic L) =>
      ∑ j ∈ Finset.Icc J₀ J, |β j| *
        ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2
    let T := fun J : ℕ => (c / L) * ∑' n : ℤ,
      (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n)
    IntervalIntegrable (fun x => χ x ^ 2) volume 0 L ∧ 0 < c ∧
    (∀ J : ℕ, Summable (fun n : ℤ =>
      (∑ j ∈ Finset.Icc J₀ J, |β j| * physicalFrequency L n ^ (2 * j)) /
        evenSeries sc (physicalFrequency L n))) ∧
    (∀ J : ℕ, Integrable (Y J) γ ∧ (∫ u, Y J u ∂γ) = T J) ∧
    Monotone T ∧ Tendsto T atTop atTop ∧
    (∀ᵐ u ∂γ, Tendsto (fun J => Y J u) atTop atTop)

/-- Conjunct (1) of the approved MO-15 statement, `weightedRemainder` δ-unfolded. -/
def MO15ScalarTailStatement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (sc : ℕ → ℝ) (hS : IsConvexReference p b sc)
    (s : ℝ) (_hs1 : 1 / 2 < s) (_hs2 : s < 1 - 1 / p)
    (σ : ℝ) (_hσ1 : 1 < σ) (_hσ2 : σ < p / 2)
    (φ : ℝ → ℝ) (_hφ : ContDiff ℝ ∞ φ) (_hφc : HasCompactSupport φ)
    (_hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C φ)
    (B : ℝ) (a : ℕ → ℝ) (_ha0 : ∀ j, 0 ≤ a j) (_haB : ∀ j, a j ≤ B * factorialWeight p b j),
    ∀ M : ℝ, 0 ≤ M → ∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J →
      ∀ L : ℝ, ∀ hL : 1 ≤ L, ∀ τ : ℝ, tsupport (fun x => φ (x - τ)) ⊆ Set.Icc 0 L →
      ∀ c : WeightedCircle (convexSobolevWeight (by linarith) hS s) L, ‖c‖ ≤ M →
        ∑' j : ℕ, (if J < j then
            ENNReal.ofReal (a j * |remainderIntegral j (fun x => φ (x - τ)) L
              (convexFieldOfCoeffs (by linarith) hb hS s (by linarith) c)|)
          else 0) ≤ ENNReal.ofReal ε

/-- A tail bound beyond `J` makes the whole nonnegative series finite. -/
theorem tsum_ne_top_of_tail {f : ℕ → ℝ≥0∞} (hf : ∀ j, f j ≠ ⊤) (J : ℕ)
    (htail : ∑' j : ℕ, (if J < j then f j else 0) ≠ ⊤) : ∑' j, f j ≠ ⊤ := by
  have hsplit : (fun j => f j) =
      fun j => (if j ∈ Finset.range (J + 1) then f j else 0) + (if J < j then f j else 0) := by
    funext j
    by_cases h : J < j
    · have : j ∉ Finset.range (J + 1) := by simp; omega
      simp [h, this]
    · have : j ∈ Finset.range (J + 1) := by simp; omega
      simp [h, this]
  rw [hsplit, ENNReal.tsum_add]
  refine ENNReal.add_ne_top.mpr ⟨?_, htail⟩
  rw [tsum_eq_sum (s := Finset.range (J + 1)) (fun j hj => by simp [hj])]
  refine ENNReal.sum_ne_top.mpr fun j hj => ?_
  simp [hj, hf j]

/-- The Gaussian step: for the physical Gaussian on a circle of length `L ≥ 1` and a nonzero smooth
cutoff `χ` supported in `(0, L)` with `χ²` Gevrey of order `1 < σ < p/2`, almost surely the
`χ²`-localized absolute-tail energy is infinite. Conditional on MO-15 (1) and MO-17. -/
theorem gaussian_localized_absolute_divergence
    (H15 : MO15ScalarTailStatement) (H17 : MO17AbsoluteTraceStatement)
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b)
    (sc : ℕ → ℝ) (hsc : IsConvexReference p b sc)
    (β : ℕ → ℝ) (hβ : IsAdmissible p b β)
    (L : ℝ) (hL1 : 1 ≤ L) (hL : 0 < L)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχsupp : Function.support χ ⊆ Ioo 0 L) (hχne : χ ≠ 0)
    (σ : ℝ) (hσ1 : 1 < σ) (hσ2 : σ < p / 2)
    (hφG : ∃ C : ℝ, 1 ≤ C ∧ GevreyBound σ C (fun x => χ x ^ 2)) (J₀ : ℕ) :
    ∀ᵐ u ∂physicalGaussianLaw p b hp hb sc hsc L hL,
      ∫⁻ x in Ioc 0 L, ENNReal.ofReal (χ x ^ 2) * absoluteEnergy β 0 J₀ u.val x = ⊤ := by
  have hp0 : 0 < p := by linarith
  -- Sobolev index 1/2 < s < 1 - 1/p
  set s : ℝ := (1 / 2 + (1 - 1 / p)) / 2 with hs
  have hpinv : 1 / p < 1 / 2 := by
    rw [div_lt_div_iff₀ hp0 (by norm_num)]; linarith
  have hs1 : 1 / 2 < s := by rw [hs]; linarith
  have hs2 : s < 1 - 1 / p := by rw [hs]; linarith
  -- the periodized cutoff for MO-17
  set χp := periodize χ L with hχp
  have hχp_eq : ∀ x ∈ Icc 0 L, χp x = χ x := fun x hx => periodize_eq_of_mem_Icc hL hχsupp hx
  have hχpne : χp ≠ 0 := by
    intro h0
    apply hχne
    funext x
    by_cases hx : x ∈ Ioo 0 L
    · rw [← hχp_eq x (Ioo_subset_Icc_self hx)]; simp [h0]
    · exact Function.notMem_support.mp fun h => hx (hχsupp h)
  have h17 := H17 p b hp hb sc hsc β hβ L hL χp (periodize_contDiff hL hχsupp hχ)
    (periodize_periodic χ L) hχpne J₀
  dsimp only at h17
  obtain ⟨-, -, -, -, -, -, h17⟩ := h17
  -- the admissible coefficient bound for MO-15
  obtain ⟨B, κ, R, hadm⟩ := hβ
  have haB : ∀ j, |β j| ≤ B * factorialWeight p b j := hadm.2.2.2.1
  -- supports
  have htsχ : tsupport χ ⊆ Icc 0 L :=
    closure_minimal (hχsupp.trans Ioo_subset_Icc_self) isClosed_Icc
  have hsuppφ : Function.support (fun x => χ x ^ 2) ⊆ Function.support χ := by
    intro x hx; simp only [Function.mem_support] at hx ⊢; intro h; exact hx (by simp [h])
  have htsφ : tsupport (fun x => χ x ^ 2 - 0 * 0) ⊆ Icc 0 L := by
    simp only [mul_zero, sub_zero]
    exact (closure_mono hsuppφ).trans htsχ
  have hφc : HasCompactSupport (fun x => χ x ^ 2) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc
      (hsuppφ.trans (hχsupp.trans Ioo_subset_Icc_self))
  have h15 := H15 p b hp hb sc hsc s hs1 hs2 σ hσ1 hσ2 (fun x => χ x ^ 2) (hχ.pow 2) hφc hφG
    B (fun j => |β j|) (fun j => abs_nonneg _) haB
  filter_upwards [h17, ae_exists_weightedCoeffs p b hp hb sc hsc L hL s hs1 hp0] with u hY hc
  obtain ⟨c, hcu⟩ := hc
  -- finiteness of the weighted remainder series (MO-15 at M = ‖c‖, ε = 1, τ = 0)
  obtain ⟨J₁, hJ₁⟩ := h15 ‖c‖ (norm_nonneg _) 1 one_pos
  have htail := hJ₁ J₁ le_rfl L hL1 0 (by simpa using htsφ) c le_rfl
  simp only [sub_zero] at htail
  rw [hcu] at htail
  have hrem : ∑' j : ℕ, ENNReal.ofReal (|β j| *
      |remainderIntegral j (fun x => χ x ^ 2) L u.val.toFun|) ≠ ⊤ :=
    tsum_ne_top_of_tail (fun _ => ENNReal.ofReal_ne_top) J₁
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top htail)
  -- the trace divergence for χ² (χp = χ on the cell)
  have htrace : Tendsto (fun J : ℕ => ∑ j ∈ Finset.Icc J₀ J,
      |β j| * ∫ x in (0 : ℝ)..L, χ x ^ 2 * ‖iteratedDeriv j u.val.toFun x‖ ^ 2) atTop atTop := by
    refine hY.congr fun J => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le hL.le] at hx
    simp only [hχp_eq x hx]
  have hu := smoothLocal_contDiff u.val
  have hφcont : Continuous fun x => χ x ^ 2 := hχ.continuous.pow 2
  have hcore := weighted_localized_energy_eq_top hu hφcont
    (fun x => sq_nonneg _) hL.le (fun j => |β j|) (fun j => abs_nonneg _) J₀ htrace hrem
  rw [lintegral_mul_absoluteEnergy β J₀ u.val hφcont]
  rw [← hcore]
  refine tsum_congr fun j => ?_
  congr 1
  refine lintegral_congr fun x => ?_
  rw [ENNReal.ofReal_mul (sq_nonneg _)]

end NlsGge.InfiniteVolume.PositiveEnergy.MO05
