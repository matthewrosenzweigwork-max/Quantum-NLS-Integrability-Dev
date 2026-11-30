import NlsGge.InfiniteVolume.PositiveEnergy.LabelledWords
import NlsGge.InfiniteVolume.PositiveEnergy.LocalizedPairing

/-!
# MO-15 adapters (A2a): exact finite-plane word expansion of `∫₀ᴸ φ ρ_{2j}`

Proof-internal helper of `thm:MO-15`.  For `u = ∑_n c_n e^{iξ_n x}` and a trigonometric
polynomial `φ = ∑_b d_b e^{i q_b x}` (both `L`-periodic, `φ` real), `∫₀ᴸ φ ρ_{2j}(u)` is the sum over
seed index, `j`-letter word, multiplier mode, `j`-letter word of the integral of `\bar u` against the
resulting pure wave (paper eq. C07-midpoint plus the word expansion).
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement

noncomputable section

theorem letterOp_sum {ι α : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (t : Letter ι) (s : Finset α)
    (h : α → GradedField) (hh : ∀ a ∈ s, GoodField (h a)) :
    letterOp c ξ t (fun k x => ∑ a ∈ s, h a k x) = fun k x => ∑ a ∈ s, letterOp c ξ t (h a) k x := by
  funext k x
  rcases t with _ | ⟨n, _ | _⟩
  · have hd : deriv (fun y => ∑ a ∈ s, h a k y) x = ∑ a ∈ s, deriv (h a k) x :=
      deriv_fun_sum fun a ha => ((hh a ha k).differentiable (by simp)) x
    simp only [letterOp, diagOp]
    rw [hd, Finset.mul_sum]
  · simp only [letterOp, downOp]
    rw [Finset.mul_sum, Finset.mul_sum]
  · simp only [letterOp, upOp]
    have : lowerGrade (fun k x => ∑ a ∈ s, h a k x) k x = ∑ a ∈ s, lowerGrade (h a) k x := by
      cases k <;> simp [Hierarchy.Positive.lowerGrade]
    rw [this, Finset.mul_sum, Finset.mul_sum]

theorem foldl_letterOp_sum {ι α : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (l : List (Letter ι))
    (s : Finset α) (h : α → GradedField) (hh : ∀ a ∈ s, GoodField (h a)) :
    l.foldl (fun g a => letterOp c ξ a g) (fun k x => ∑ a ∈ s, h a k x) =
      fun k x => ∑ a ∈ s, (l.foldl (fun g a => letterOp c ξ a g) (h a)) k x := by
  induction l generalizing h with
  | nil => rfl
  | cons t l ih =>
      simp only [List.foldl_cons]
      rw [letterOp_sum c ξ t s h hh]
      exact ih (fun a => letterOp c ξ t (h a)) (fun a ha => (hh a ha).of_letterOp c ξ t)

theorem wordSum_sum {ι α : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) (m : ℕ) (s : Finset α)
    (h : α → GradedField) (hh : ∀ a ∈ s, GoodField (h a)) (k : ℕ) (x : ℝ) :
    wordSum c ξ m (fun k x => ∑ a ∈ s, h a k x) k x = ∑ a ∈ s, wordSum c ξ m (h a) k x := by
  unfold wordSum
  simp_rw [foldl_letterOp_sum c ξ _ s h hh]
  exact Finset.sum_comm

/-- insertion of the multiplier mode `d_b e^{i q_b x}` into a state -/
def mulState {κ : Type*} (d : κ → ℂ) (qφ : κ → ℝ) (b : κ) : Option WState → Option WState :=
  Option.map fun s => (s.1, d b * s.2.1, s.2.2 + qφ b)

theorem stWave_mulState {κ : Type*} (d : κ → ℂ) (qφ : κ → ℝ) (b : κ) (st : Option WState) :
    stWave (mulState d qφ b st) = fun k x => d b * planeWave (qφ b) x * stWave st k x := by
  cases st with
  | none => funext k x; simp [mulState, stWave]
  | some s =>
      obtain ⟨g, a, q⟩ := s
      funext k x
      simp only [mulState, stWave, Option.map_some, cpw, planeWave_add]
      split_ifs <;> ring

theorem goodField_stWave (st : Option WState) : GoodField (stWave st) := by
  intro k
  cases st with
  | none => exact contDiff_const
  | some s =>
      obtain ⟨g, a, q⟩ := s
      show ContDiff ℝ ∞ (fun x => if k = g then a * planeWave q x else 0)
      by_cases hk : k = g
      · simp only [hk, if_true]; exact contDiff_const.mul (contDiff_planeWave q)
      · simp only [hk, if_false]; exact contDiff_const

theorem zeroBasedSeed_fourier {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) :
    zeroBasedSeed (fourierSeries c ξ) =
      fun k x => ∑ n : ι, stWave (some (0, c n, ξ n)) k x := by
  funext k x
  simp only [zeroBasedSeed, stWave, cpw, fourierSeries]
  split_ifs with hk <;> simp [hk]

theorem periodPairing_seed {u : ℝ → ℂ} (L : ℝ) (W : GradedField) :
    periodPairing L (zeroBasedSeed u) W = ∫ x in (0 : ℝ)..L, conj (u x) * W 0 x := by
  unfold periodPairing
  rw [finsum_eq_single _ 0]
  · simp [zeroBasedSeed]
  · intro k hk
    simp [zeroBasedSeed, hk]

/-- A2a: exact finite-plane word expansion of the localized charge. -/
theorem localized_charge_word_expansion {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ}
    (hup : Function.Periodic (fourierSeries c ξ) L) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ L) (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    ((∫ x in (0 : ℝ)..L, φ x * density j (fourierSeries c ξ) x : ℝ) : ℂ) =
      ∑ p : ι × (Fin j → Letter ι) × κ, ∑ w2 : Fin j → Letter ι,
        ∫ x in (0 : ℝ)..L, conj (fourierSeries c ξ x) *
          stWave (evalL c ξ (List.ofFn w2) (mulState d qφ p.2.2
            (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1))))) 0 x := by
  classical
  set u := fourierSeries c ξ with hu_def
  have hu : ContDiff ℝ ∞ u := by
    refine ContDiff.sum fun n _ => contDiff_const.mul (contDiff_planeWave _)
  have hseed : GoodField (zeroBasedSeed u) := by
    intro k
    show ContDiff ℝ ∞ (fun x => if k = 0 then u x else 0)
    by_cases hk : k = 0
    · simp only [hk, if_true]; exact hu
    · simp only [hk, if_false]; exact contDiff_const
  rw [NlsGge.InfiniteVolume.PositiveEnergy.localized_density_eq_pairing hu hup hφ hφp j]
  -- the inner iterate
  have hE1 : seedIterate u j = wordSum c ξ j (zeroBasedSeed u) :=
    iterate_zeroBasedOperator_fourier c ξ j hseed
  have hS : ∀ n : ι, GoodField (stWave (some (0, c n, ξ n))) := fun n => goodField_stWave _
  have hA1 : ∀ k x, seedIterate u j k x =
      ∑ p : ι × (Fin j → Letter ι), stWave (evalL c ξ (List.ofFn p.2) (some (0, c p.1, ξ p.1))) k x := by
    intro k x
    rw [hE1, zeroBasedSeed_fourier, wordSum_sum c ξ j _ _ (fun n _ => hS n),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold wordSum
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [foldl_letterOp_stWave]
  -- multiply by φ
  have hM : (fun k x => (φ x : ℂ) * seedIterate u j k x) = fun k x =>
      ∑ p : ι × (Fin j → Letter ι) × κ,
        stWave (mulState d qφ p.2.2 (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1)))) k x := by
    funext k x
    simp_rw [stWave_mulState, hA1, hφd]
    rw [Finset.sum_mul_sum]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_comm]
  have hMg : ∀ p : ι × (Fin j → Letter ι) × κ, GoodField (stWave (mulState d qφ p.2.2
      (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1))))) := fun p => goodField_stWave _
  have hsumg : GoodField (fun k x => ∑ p : ι × (Fin j → Letter ι) × κ, stWave (mulState d qφ p.2.2
      (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1)))) k x) := fun k =>
    ContDiff.sum fun p _ => hMg p k
  rw [hM, iterate_zeroBasedOperator_fourier c ξ j hsumg, periodPairing_seed]
  have hc : ∀ (p : ι × (Fin j → Letter ι) × κ) (w2 : Fin j → Letter ι),
      Continuous (fun x => conj (u x) * stWave (evalL c ξ (List.ofFn w2) (mulState d qφ p.2.2
        (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1))))) 0 x) := by
    intro p w2
    exact (Complex.continuous_conj.comp hu.continuous).mul
      ((goodField_stWave _ 0).continuous)
  simp_rw [wordSum_sum c ξ j _ _ (fun p _ => hMg p)]
  simp_rw [Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum fun p _ => ?_]
  · refine Finset.sum_congr rfl fun p _ => ?_
    unfold wordSum
    simp_rw [Finset.mul_sum, foldl_letterOp_stWave]
    rw [intervalIntegral.integral_finsetSum fun w2 _ => (hc p w2).intervalIntegrable _ _]
  · exact ((Complex.continuous_conj.comp hu.continuous).mul
      (((hMg p).of_wordSum c ξ j) 0).continuous).intervalIntegrable _ _

end

end FourierWords
end NlsGge.Hierarchy.Positive
