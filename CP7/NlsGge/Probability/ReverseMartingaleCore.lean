import Mathlib

/-!
# Reverse martingale convergence: finite-horizon infrastructure (helper, CP7 PB-07 plan A)

For a decreasing sequence `𝓔 n` of sub-σ-algebras of `mΩ` and a horizon `N`, the reversed
sequence `k ↦ 𝓔 (N - min k N)` is a (monotone) filtration on `ℕ`.  For `Z ∈ L¹(P)` the process
`k ↦ P[Z | reversed k]` is a martingale, hence a submartingale, so Doob's finite-horizon upcrossing
inequality applies.  This file proves these finite-horizon facts only; the infinite-horizon

-/

open MeasureTheory Filter Topology

namespace NlsGge.Probability

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The reversed filtration of a decreasing sequence of sub-σ-algebras, for horizon `N`. -/
def reverseFiltration (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ)
    (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n) (N : ℕ) : Filtration ℕ mΩ where
  seq k := 𝓔 (N - min k N)
  mono' := by
    intro k k' hkk'
    have hanti : Antitone 𝓔 := antitone_nat_of_succ_le hdec
    exact hanti (Nat.sub_le_sub_left (min_le_min_right N hkk') N)
  le' k := h𝓔 _

lemma reverseFiltration_seq (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ)
    (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n) (N k : ℕ) :
    (reverseFiltration 𝓔 h𝓔 hdec N).seq k = 𝓔 (N - min k N) := rfl

/-- For `Z` integrable, the reversed conditional expectations form a martingale. -/
lemma reverse_condExp_martingale {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (N : ℕ) :
    Martingale (fun k => condExp (reverseFiltration 𝓔 h𝓔 hdec N k) P Z)
      (reverseFiltration 𝓔 h𝓔 hdec N) P :=
  martingale_condExp Z (reverseFiltration 𝓔 h𝓔 hdec N) P

/-- Doob's finite-horizon upcrossing inequality for the reversed conditional expectations. -/
lemma reverse_doob {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (a b : ℝ) (N : ℕ) :
    (b - a) * ∫ ω, ((upcrossingsBefore a b
        (fun k => condExp (reverseFiltration 𝓔 h𝓔 hdec N k) P Z) N ω : ℕ) : ℝ) ∂P
      ≤ ∫ ω, (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω - a)⁺ ∂P := by
  have h := (reverse_condExp_martingale (P := P) 𝓔 h𝓔 hdec Z N).submartingale.mul_integral_upcrossingsBefore_le_integral_pos_part a b N
  simpa [MeasureTheory.integral_eq_lintegral_of_nonneg_ae] using h

/-- `L¹` contraction of the reversed conditional expectations. -/
lemma reverse_L1_bound {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (N k : ℕ) :
    ∫ ω, ‖condExp (reverseFiltration 𝓔 h𝓔 hdec N k) P Z ω‖ ∂P ≤ ∫ ω, ‖Z ω‖ ∂P :=
  integral_norm_condExp_le (μ := P) (m := reverseFiltration 𝓔 h𝓔 hdec N k) Z

/-- Uniform finite-horizon bound on the expected reversed upcrossings. -/
lemma reverse_doob_uniform {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓔 : ℕ → MeasurableSpace Ω) (h𝓔 : ∀ n, 𝓔 n ≤ mΩ) (hdec : ∀ n, 𝓔 (n + 1) ≤ 𝓔 n)
    (Z : Ω → ℝ) (hZ : Integrable Z P) (a b : ℝ) (hab : a < b) (N : ℕ) :
    ∫ ω, ((upcrossingsBefore a b
        (fun k => condExp (reverseFiltration 𝓔 h𝓔 hdec N k) P Z) N ω : ℕ) : ℝ) ∂P
      ≤ (∫ ω, ‖Z ω‖ ∂P + |a|) / (b - a) := by
  have hfi : Integrable (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z) P := integrable_condExp
  have hpos_int : Integrable (fun ω => (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω - a)⁺) P :=
    (hfi.sub (integrable_const a)).pos_part
  have hbound : ∀ ω, (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω - a)⁺
      ≤ ‖condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω‖ + |a| := fun ω => by
    apply max_le
    · have := le_abs_self (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω)
      have := Real.norm_eq_abs (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω)
      have := neg_abs_le a
      linarith
    · positivity
  have hI : ∫ ω, (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω - a)⁺ ∂P
      ≤ ∫ ω, ‖condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω‖ ∂P + |a| := by
    have hint2 : Integrable (fun ω => ‖condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω‖ + |a|) P :=
      hfi.norm.add (integrable_const |a|)
    have hmono : ∫ ω, (condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω - a)⁺ ∂P
        ≤ ∫ ω, (‖condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω‖ + |a|) ∂P :=
      integral_mono hpos_int hint2 hbound
    rw [integral_add hfi.norm (integrable_const |a|)] at hmono
    simpa using hmono
  have hL1 : ∫ ω, ‖condExp (reverseFiltration 𝓔 h𝓔 hdec N N) P Z ω‖ ∂P ≤ ∫ ω, ‖Z ω‖ ∂P :=
    reverse_L1_bound (P := P) 𝓔 h𝓔 hdec Z N N
  have hDoob := reverse_doob (P := P) 𝓔 h𝓔 hdec Z a b N
  rw [le_div_iff₀ (sub_pos.2 hab), mul_comm]
  linarith

end NlsGge.Probability
