import NlsGge.Signed.GaussianWordsJacobiWick
import NlsGge.Signed.GaussianWordsAtomicIntegrals
import NlsGge.Signed.GaussianWordsPhysicalWick
import NlsGge.Signed.GaussianWordsEndpointSelection
import NlsGge.Signed.GaussianWordsIntegrated
import NlsGge.Signed.GaussianWordsMomentTransport
import NlsGge.Signed.PeriodicGaussian
import NlsGge.Hierarchy.Positive.Definitions
import NlsGge.Hierarchy.Positive.DerivativePlacements
import NlsGge.Signed.SymbolDefinitions

import NlsGge.Signed.GaussianWordDefinitions
import NlsGge.Signed.CovarianceConvolution

/-!
# Absolute Jacobi-word contributions and their covariance bound

The contribution definitions have exactly the reviewed FP-17 packet bodies.
Definitional bridges identify them with the physical Jacobi/Wick expansion;
every contribution integrand is integrable. The absolute estimate applies the
raw derivative-placement bound and the full uniform FP-16 covariance input.

Statement/definition approval: FP-17 review.md, revision 2 (d83452b7), 2026-11-16.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory NlsGge.Signed
open scoped ENNReal
namespace NlsGge.Signed.Periodic

namespace GaussianWordDraft

/-- A path is indexed in application order from the seed. `true` means up,
`false` means down. Every prefix has at least as many up as down steps. -/
def paths (k : ℕ) : Finset (Fin (2 * k) → Bool) :=
  Finset.univ.filter fun p =>
    (Finset.univ.filter fun i => p i = true).card = k ∧
    ∀ s : Fin (2 * k + 1),
      (Finset.univ.filter fun i => i.val < s.val ∧ p i = false).card ≤
        (Finset.univ.filter fun i => i.val < s.val ∧ p i = true).card

/-- The actual zero-based grade after `s` off-diagonal steps. -/
def grade {k : ℕ} (p : Fin (2 * k) → Bool) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun i => i.val < s ∧ p i = true).card -
    (Finset.univ.filter fun i => i.val < s ∧ p i = false).card

/-- Slots are seed `0`, multiplications `1,...,2k`, outer conjugate `2k+1`.
Up steps and the seed are unbarred; down steps and the outer slot are barred. -/
def IsBarred {k : ℕ} (p : Fin (2 * k) → Bool) (i : Fin (2 * k + 2)) : Prop :=
  if h : 1 ≤ i.val ∧ i.val ≤ 2 * k then p ⟨i.val - 1, by omega⟩ = false
  else i.val = 2 * k + 1

abbrev Unbarred {k : ℕ} (p : Fin (2 * k) → Bool) :=
  {i : Fin (2 * k + 2) // ¬ IsBarred p i}

abbrev Barred {k : ℕ} (p : Fin (2 * k) → Bool) :=
  {i : Fin (2 * k + 2) // IsBarred p i}

/-- An equivalence pairs labelled endpoints, even if their frequency values
coincide. The outer slot is omitted by the derivative-placement suffix sums. -/
def signedFrequency {k : ℕ} (p : Fin (2 * k) → Bool)
    (e : Unbarred p ≃ Barred p) (ξ : Unbarred p → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if h : i < 2 * k + 2 then
    if hb : IsBarred p ⟨i, h⟩ then -ξ (e.symm ⟨⟨i, h⟩, hb⟩)
    else ξ ⟨⟨i, h⟩, hb⟩
  else 0

/-- One labelled Jacobi word and one proper-complex matching, after the finite
Fourier sums. Each pair carries the genuine `σ_{L,N}`, with its factor `1/L`.
`multiplier` retains every factor `grade+1` of the differential operator. -/
def contribution (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ)
    (p : Fin (2 * k) → Bool) (e : Unbarred p ≃ Barred p)
    (v : Fin (2 * n) → Option (Fin (2 * k))) : ℝ := by
  classical
  exact ∫ ξ : Unbarred p → ℝ,
    NlsGge.Hierarchy.Positive.DerivativePlacement.multiplier (grade p)
      (signedFrequency p e ξ) v
    ∂(Measure.pi (fun _ : Unbarred p => covarianceMeasure S L N))

/-- Absolute values precede both finite combinatorial sums. No cancellation
between paths, placements, or matchings is used in this quantity. -/
def absoluteContributions (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ paths k,
    ∑ v ∈ NlsGge.Hierarchy.Positive.DerivativePlacement.words n k,
      ∑ e : Unbarred p ≃ Barred p, |contribution S L N n k p e v|

end GaussianWordDraft

namespace GaussianWordDraft
open scoped Classical

/-- Each signed frequency is an evaluation, its negative, or zero. -/
theorem continuous_signedFrequency {k : ℕ} (p : Fin (2 * k) → Bool)
    (e : Unbarred p ≃ Barred p) (i : ℕ) :
    Continuous (fun ξ : Unbarred p → ℝ => signedFrequency p e ξ i) := by
  classical
  unfold signedFrequency
  split_ifs <;> fun_prop

/-- Every exact contribution integrand is integrable before integral identities are used. -/
theorem integrable_contribution_integrand (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ)
    (p : Fin (2 * k) → Bool) (e : Unbarred p ≃ Barred p)
    (v : Fin (2 * n) → Option (Fin (2 * k))) :
    Integrable (fun ξ : Unbarred p → ℝ =>
      NlsGge.Hierarchy.Positive.DerivativePlacement.multiplier (grade p)
        (signedFrequency p e ξ) v)
      (Measure.pi (fun _ : Unbarred p => covarianceMeasure S L N)) := by
  exact JacobiWick.integrable_contribution_integrand S L N n k p e v

open NlsGge.Hierarchy.Positive.DerivativePlacement

/-- Every actual derivative suffix is bounded by one absolute frequency per
labelled pair, with cancellation of pairs whose two endpoints occur in it. -/
theorem suffixFrequency_signedFrequency_abs_le {k : ℕ} (p : Fin (2 * k) → Bool)
    (e : Unbarred p ≃ Barred p) (ξ : Unbarred p → ℝ) (s : Fin (2 * k + 1)) :
    |suffixFrequency (signedFrequency p e ξ) s.val| ≤ ∑ i, |ξ i| := by
  classical
  rw [suffixFrequency, sum_prefix_eq_selected_fin (2 * k + 2) s.val (by omega)]
  have hf (i : Fin (2 * k + 2)) : signedFrequency p e ξ i.val =
      if h : IsBarred p i then -ξ (e.symm ⟨i, h⟩) else ξ ⟨i, h⟩ := by
    simp only [signedFrequency, dite_eq_left i.isLt]
  simp_rw [hf]
  exact paired_selected_subtype_sum_abs_le (IsBarred p) e ξ (fun i => i.val ≤ s.val)

/-- A matching of complementary endpoint slots forces exactly `k+1` labels. -/
theorem unbarred_card_of_pairing {k : ℕ} (p : Fin (2 * k) → Bool)
    (e : Unbarred p ≃ Barred p) : Fintype.card (Unbarred p) = k + 1 := by
  classical
  have he := Fintype.card_congr e
  have hc := Fintype.card_subtype_compl (IsBarred p)
  have hle := Fintype.card_subtype_le (IsBarred p)
  simp only [Fintype.card_fin] at hc hle
  change Fintype.card (Unbarred p) = 2 * k + 2 - Fintype.card (Barred p) at hc
  omega

/-- Adding one multiplication slot changes exactly its own sign count. -/
theorem prefix_count_succ {k : ℕ} (p : Fin (2 * k) → Bool) (r : ℕ)
    (hr : r < 2 * k) (b : Bool) :
    (Finset.univ.filter fun i => i.val < r + 1 ∧ p i = b).card =
      (Finset.univ.filter fun i => i.val < r ∧ p i = b).card +
        if p ⟨r, hr⟩ = b then 1 else 0 := by
  classical
  by_cases hb : p ⟨r, hr⟩ = b
  · have heq : (Finset.univ.filter fun i => i.val < r + 1 ∧ p i = b) =
        insert ⟨r, hr⟩ (Finset.univ.filter fun i => i.val < r ∧ p i = b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hi
        by_cases hir : i.val = r
        · exact Or.inl (Fin.ext hir)
        · exact Or.inr ⟨by omega, hi.2⟩
      · rintro (rfl | hi)
        · exact ⟨Nat.lt_succ_self r, hb⟩
        · exact ⟨by omega, hi.2⟩
    rw [heq, Finset.card_insert_of_notMem (by simp), ite_eq_left hb]
  · have heq : (Finset.univ.filter fun i => i.val < r + 1 ∧ p i = b) =
        (Finset.univ.filter fun i => i.val < r ∧ p i = b) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hi
        have hne : i.val ≠ r := by
          intro he
          exact hb ((congrArg p (Fin.ext he)).symm.trans hi.2)
        exact ⟨by omega, hi.2⟩
      · intro hi
        exact ⟨by omega, hi.2⟩
    rw [heq, ite_eq_right hb, Nat.add_zero]

/-- The candidate grade of a genuine nonnegative path changes by one. -/
theorem grade_step_of_mem_paths {k : ℕ} (p : Fin (2 * k) → Bool) (hp : p ∈ paths k)
    (r : ℕ) (hr : r < 2 * k) :
    grade p (r + 1) = grade p r + 1 ∨ grade p r = grade p (r + 1) + 1 := by
  classical
  have hprefix := (Finset.mem_filter.mp hp).2.2
  have hn0 := hprefix ⟨r, by omega⟩
  have hn1 := hprefix ⟨r + 1, by omega⟩
  have hu := prefix_count_succ p r hr true
  have hd := prefix_count_succ p r hr false
  cases hpr : p ⟨r, hr⟩ <;> simp only [hpr, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, ite_true, Nat.add_zero] at hu hd <;> unfold grade <;> dsimp only at hn0 hn1 <;> omega

/-- A path starts at grade zero. -/
theorem grade_start {k : ℕ} (p : Fin (2 * k) → Bool) : grade p 0 = 0 := by
  simp [grade]

/-- A balanced path returns to grade zero; nonnegativity is not silently assumed. -/
theorem grade_end_of_mem_paths {k : ℕ} (p : Fin (2 * k) → Bool) (hp : p ∈ paths k) :
    grade p (2 * k) = 0 := by
  classical
  have ht := (Finset.mem_filter.mp hp).2.1
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i : Fin (2 * k) => p i = true)
  have hfalse : (Finset.univ.filter fun i => ¬ p i = true) =
      (Finset.univ.filter fun i => p i = false) := by
    ext i
    cases h : p i <;> simp [h]
  rw [hfalse, ht] at hpart
  simp only [Finset.card_univ, Fintype.card_fin] at hpart
  have hfull (b : Bool) : (Finset.univ.filter fun i => i.val < 2 * k ∧ p i = b) =
      (Finset.univ.filter fun i => p i = b) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt]
  simp only [grade, hfull, ht]
  omega

/-- Exact candidate contribution bound through the finite covariance moment.
The displayed grade hypotheses are generic local path conditions; deriving them
from `p ∈ paths k` and identifying source words are still separate obligations. -/
theorem sum_abs_contribution_le_finite_moment
    (S : ℝ → ℝ) (L : ℝ) (N n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (p : Fin (2 * k) → Bool) (e : Unbarred p ≃ Barred p)
    (hstart : grade p 0 = 0) (hend : grade p (2 * k) = 0)
    (hstep : ∀ r : ℕ, r < 2 * k →
      grade p (r + 1) = grade p r + 1 ∨ grade p r = grade p (r + 1) + 1) :
    (∑ v ∈ words n k, |contribution S L N n k p e v|) ≤
      (8 : ℝ) ^ k * (n.choose k : ℝ) *
        ∫ ξ : Unbarred p → ℝ, (∑ i, |ξ i|) ^ (2 * n - 2 * k)
          ∂Measure.pi (fun _ : Unbarred p => covarianceMeasure S L N) := by
  classical
  exact sum_abs_word_integrals_finite_atomic_le
    (NlsGge.Pilot.symmetricModes N) (physicalFrequency L)
    (fun (_ : Unbarred p) j => ENNReal.ofReal (1 / (L * S (physicalFrequency L j))))
    (fun _ _ => ENNReal.ofReal_ne_top) n k hk hkn (grade p) hstart hend hstep
    (signedFrequency p e) (continuous_signedFrequency p e)
    (fun ξ s => suffixFrequency_signedFrequency_abs_le p e ξ s)

/-- Absolute contribution bound from the exact uniform FP-16 covariance input. -/
theorem candidate_absoluteContributions_bound
    (p b B_S η C₀ : ℝ) (hp : 2 < p) (hb : 0 < b) (hB : 0 < B_S)
    (hη : 0 < η) (hC₀ : 0 < C₀)
    (hFP16 :
      ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
        (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
        ∀ (L : ℝ), 1 ≤ L → ∀ N : ℕ,
          -- all moments of b_L are finite
          (∀ d : ℕ, covarianceMoment (evenSeries sc) L d ≠ ∞) ∧
          -- b_L ∗ b_L ≤ C₀ b_L
          (halfLineCovarianceMeasure (evenSeries sc) L ∗ halfLineCovarianceMeasure (evenSeries sc) L ≤
              ENNReal.ofReal C₀ • halfLineCovarianceMeasure (evenSeries sc) L) ∧
          ∀ r : ℕ, 1 ≤ r →
            -- b_{L,N}^{*r} ≤ C₀^{r-1} b_L   (b^{*r} := image of the product measure under the sum)
            ((Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)).map
                (fun x : Fin r → ℝ => ∑ i, x i) ≤
              ENNReal.ofReal (C₀ ^ (r - 1)) • halfLineCovarianceMeasure (evenSeries sc) L) ∧
            -- ∫ (x₁+…+x_r)^d ∏ db_{L,N}(x_ℓ) ≤ C₀^{r-1} M_{d,L}, a finite real integral
            (∀ d : ℕ, ∃ hfin : covarianceMoment (evenSeries sc) L d < ⊤,
              Integrable (fun x : Fin r → ℝ => (∑ i, x i) ^ d)
                  (Measure.pi (fun _ : Fin r => absoluteCovarianceMeasure (evenSeries sc) L N)) ∧
                ∫ x, (∑ i, x i) ^ d ∂(Measure.pi (fun _ : Fin r =>
                    absoluteCovarianceMeasure (evenSeries sc) L N)) ≤
                  C₀ ^ (r - 1) * covarianceMomentRealOf hfin)) :
    ∀ (sc : ℕ → ℝ), (∀ j : ℕ, |sc j| ≤ B_S * factorialWeight p b j) →
      (∀ r : ℝ, η * factorialSymbol p b r ≤ evenSeries sc r) →
      ∀ (L : ℝ), 1 ≤ L → ∀ (N n k : ℕ), 1 ≤ k → k ≤ n →
        ∃ hfin : covarianceMoment (evenSeries sc) L (2 * n - 2 * k) < ⊤,
          absoluteContributions (evenSeries sc) L N n k ≤
              (32 * C₀) ^ k * ((k + 1).factorial : ℝ) * (n.choose k : ℝ) *
                covarianceMomentRealOf hfin := by
  classical
  intro sc hsc hlower L hL N n k hk hkn
  have hdata := hFP16 sc hsc hlower L hL N
  let d := 2 * n - 2 * k
  have hfin : covarianceMoment (evenSeries sc) L d < ⊤ := (hdata.1 d).lt_top
  refine ⟨hfin, ?_⟩
  have hM : 0 ≤ covarianceMomentRealOf hfin := ENNReal.toReal_nonneg
  let B : ℝ := (8 : ℝ) ^ k * (n.choose k : ℝ) * C₀ ^ k * covarianceMomentRealOf hfin
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hmoment (path : Fin (2 * k) → Bool) (e : Unbarred path ≃ Barred path) :
      (∫ ξ : Unbarred path → ℝ, (∑ i, |ξ i|) ^ d
        ∂Measure.pi (fun _ : Unbarred path => covarianceMeasure (evenSeries sc) L N)) ≤
        C₀ ^ k * covarianceMomentRealOf hfin := by
    let ei : Unbarred path ≃ Fin (k + 1) :=
      Fintype.equivFinOfCardEq (unbarred_card_of_pairing path e)
    obtain ⟨hfin', _, hbnd⟩ := (hdata.2.2 (k + 1) (by omega)).2 d
    calc
      _ = ∫ ξ : Unbarred path → ℝ, (∑ i, ξ i) ^ d
          ∂Measure.pi (fun _ : Unbarred path => absoluteCovarianceMeasure (evenSeries sc) L N) :=
        integral_sum_abs_pow_pi (fun _ => covarianceMeasure (evenSeries sc) L N) d
      _ = ∫ ξ : Fin (k + 1) → ℝ, (∑ i, ξ i) ^ d
          ∂Measure.pi (fun _ : Fin (k + 1) => absoluteCovarianceMeasure (evenSeries sc) L N) :=
        integral_sum_pow_pi_reindex ei _ d
      _ ≤ _ := by simpa only [Nat.add_sub_cancel_right] using hbnd
  have hpair (path : Fin (2 * k) → Bool) (hp : path ∈ paths k)
      (e : Unbarred path ≃ Barred path) :
      (∑ v ∈ words n k, |contribution (evenSeries sc) L N n k path e v|) ≤ B := by
    have hraw := sum_abs_contribution_le_finite_moment (evenSeries sc) L N n k hk hkn path e
      (grade_start path) (grade_end_of_mem_paths path hp) (grade_step_of_mem_paths path hp)
    exact hraw.trans (by
      dsimp only [B]
      rw [mul_assoc ((8 : ℝ) ^ k * (n.choose k : ℝ))]
      exact mul_le_mul_of_nonneg_left (hmoment path e) (by positivity))
  have hcount (path : Fin (2 * k) → Bool) :
      Fintype.card (Unbarred path ≃ Barred path) ≤ (k + 1).factorial := by
    cases isEmpty_or_nonempty (Unbarred path ≃ Barred path) with
    | inl h => let _ := h; simp
    | inr h =>
      obtain ⟨e⟩ := h
      rw [labelled_proper_pairing_card e, unbarred_card_of_pairing path e]
  have hpath (path : Fin (2 * k) → Bool) (hp : path ∈ paths k) :
      (∑ v ∈ words n k, ∑ e : Unbarred path ≃ Barred path,
        |contribution (evenSeries sc) L N n k path e v|) ≤ ((k + 1).factorial : ℝ) * B := by
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _e : Unbarred path ≃ Barred path, B :=
        Finset.sum_le_sum (fun e _ => hpair path hp e)
      _ = (Fintype.card (Unbarred path ≃ Barred path) : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcount path) hB
  calc
    _ ≤ (paths k).card * (((k + 1).factorial : ℝ) * B) := by
      unfold absoluteContributions
      exact (Finset.sum_le_sum (fun path hp => hpath path hp)).trans_eq (by
        rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ (4 : ℝ) ^ k * (((k + 1).factorial : ℝ) * B) :=
      mul_le_mul_of_nonneg_right
        (by exact_mod_cast binary_path_family_card_le k _) (by positivity)
    _ = _ := by
      dsimp only [B]
      rw [← mul_assoc]
      exact gaussian_word_constants C₀ (covarianceMomentRealOf hfin) n k

end GaussianWordDraft


namespace GaussianWordDraft
open Classical in
/-- Exact physical-sector characterization, using unchanged packet definitions. -/
theorem wordSectorCoefficient_eq_sum_contribution (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ j ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L j)) (n k : ℕ) :
    wordSectorCoefficient S L N n k =
      ∑ path ∈ paths k, ∑ v ∈ NlsGge.Hierarchy.Positive.DerivativePlacement.words n k,
        ∑ e : Unbarred path ≃ Barred path, contribution S L N n k path e v :=
  JacobiWick.wordSectorCoefficient_eq_sum_contribution S L hL N hS n k

theorem abs_wordSectorCoefficient_le (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ j ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L j)) (n k : ℕ) :
    |wordSectorCoefficient S L N n k| ≤ absoluteContributions S L N n k :=
  JacobiWick.abs_wordSectorCoefficient_le S L hL N hS n k

end GaussianWordDraft

end NlsGge.Signed.Periodic
