import NlsGge.InfiniteVolume.PositiveEnergy.FiniteWordExpansion

/-!
# MO-15 adapters (A2, E3): the spatial integral imposes momentum conservation

Proof-internal helper of `thm:MO-15`: `∫₀ᴸ e^{iθx} dx = L·[θ = 0]` for `θ ∈ (2π/L)ℤ`, and the
lattice property of the states of the word machine.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement

noncomputable section

/-- `θ ∈ (2π/L)ℤ` -/
def OnLattice (L θ : ℝ) : Prop := ∃ m : ℤ, θ = 2 * Real.pi * m / L

theorem OnLattice.add {L a b : ℝ} (ha : OnLattice L a) (hb : OnLattice L b) : OnLattice L (a + b) := by
  obtain ⟨m, rfl⟩ := ha; obtain ⟨n, rfl⟩ := hb
  exact ⟨m + n, by push_cast; ring⟩

theorem OnLattice.neg {L a : ℝ} (ha : OnLattice L a) : OnLattice L (-a) := by
  obtain ⟨m, rfl⟩ := ha
  exact ⟨-m, by push_cast; ring⟩

theorem OnLattice.sub {L a b : ℝ} (ha : OnLattice L a) (hb : OnLattice L b) : OnLattice L (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

theorem exp_period_lattice {L θ : ℝ} (hL : 0 < L) (hθ : OnLattice L θ) :
    Complex.exp (Complex.I * (θ : ℂ) * (L : ℂ)) = 1 := by
  obtain ⟨m, hm⟩ := hθ
  have : Complex.I * (θ : ℂ) * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hm]
    push_cast
    have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem planeWave_periodic {L θ : ℝ} (hL : 0 < L) (hθ : OnLattice L θ) :
    Function.Periodic (planeWave θ) L := by
  intro x
  have h := exp_period_lattice hL hθ
  simp only [planeWave, Complex.ofReal_add, mul_add, Complex.exp_add]
  rw [h, mul_one]

theorem fourierSeries_periodic {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) (c : ι → ℂ) (ξ : ι → ℝ)
    (hξ : ∀ n, OnLattice L (ξ n)) : Function.Periodic (fourierSeries c ξ) L := by
  intro x
  simp only [fourierSeries, planeWave_periodic hL (hξ _) x]

theorem integral_planeWave_lattice {L θ : ℝ} (hL : 0 < L) (hθ : OnLattice L θ) :
    ∫ x in (0 : ℝ)..L, planeWave θ x = if θ = 0 then (L : ℂ) else 0 := by
  by_cases h0 : θ = 0
  · subst h0
    simp [planeWave]
  · rw [if_neg h0]
    have hne : Complex.I * (θ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h0)
    have := integral_exp_mul_complex (a := 0) (b := L) hne
    have hper : Complex.exp (Complex.I * (θ : ℂ) * (L : ℂ)) = 1 := by
      obtain ⟨m, hm⟩ := hθ
      have : Complex.I * (θ : ℂ) * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hm]
        push_cast
        have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [planeWave]
    rw [this]
    simp [hper]

/-- the value of the grade-zero pairing of `\bar u` against a state -/
def statePair {ι : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) : Option WState → ℂ
  | none => 0
  | some (g, a, q) => if g = 0 then (L : ℂ) * a * ∑ n, (if q = ξ n then conj (c n) else 0) else 0

theorem integral_conj_stWave {ι : Type*} [Fintype ι] {L : ℝ} (hL : 0 < L) (c : ι → ℂ) (ξ : ι → ℝ)
    (hξ : ∀ n, OnLattice L (ξ n)) (st : Option WState)
    (hst : ∀ g a q, st = some (g, a, q) → OnLattice L q) :
    ∫ x in (0 : ℝ)..L, conj (fourierSeries c ξ x) * stWave st 0 x = statePair L c ξ st := by
  cases st with
  | none => simp [stWave, statePair]
  | some s =>
      obtain ⟨g, a, q⟩ := s
      by_cases hg : g = 0
      · subst hg
        simp only [statePair, stWave, cpw, if_true]
        have : ∀ x : ℝ, conj (fourierSeries c ξ x) * (a * planeWave q x) =
            ∑ n, conj (c n) * a * planeWave (-ξ n + q) x := by
          intro x
          rw [conj_fourierSeries, Finset.sum_mul]
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [planeWave_add]; ring
        simp_rw [this]
        rw [intervalIntegral.integral_finsetSum (f := fun n x =>
          conj (c n) * a * planeWave (-ξ n + q) x) (fun n _ =>
          (continuous_const.mul (contDiff_planeWave _).continuous).intervalIntegrable _ _)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul,
          integral_planeWave_lattice hL (((hξ n).neg).add (hst 0 a q rfl))]
        by_cases hq : q = ξ n
        · simp [hq]; ring
        · have : -ξ n + q ≠ 0 := fun h => hq (by linarith)
          simp [hq, this]
      · simp only [statePair, stWave, cpw, if_neg hg, if_neg (Ne.symm hg)]
        simp

/-- Lattice preservation of the word machine. -/
theorem stepL_lattice {ι : Type*} {L : ℝ} (c : ι → ℂ) (ξ : ι → ℝ) (hξ : ∀ n, OnLattice L (ξ n))
    (t : Letter ι) (s : WState) (hs : OnLattice L s.2.2) :
    ∀ g a q, stepL c ξ t s = some (g, a, q) → OnLattice L q := by
  obtain ⟨g0, a0, q0⟩ := s
  intro g a q h
  rcases t with _ | ⟨n, _ | _⟩
  · simp only [stepL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact hs
  · simp only [stepL] at h
    split_ifs at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact hs.add (hξ n).neg
  · simp only [stepL, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact hs.add (hξ n)

theorem evalL_lattice {ι : Type*} {L : ℝ} (c : ι → ℂ) (ξ : ι → ℝ) (hξ : ∀ n, OnLattice L (ξ n))
    (l : List (Letter ι)) (st : Option WState)
    (hst : ∀ g a q, st = some (g, a, q) → OnLattice L q) :
    ∀ g a q, evalL c ξ l st = some (g, a, q) → OnLattice L q := by
  induction l generalizing st with
  | nil => exact hst
  | cons t l ih =>
      rw [evalL_cons] at *
      refine ih _ ?_
      intro g a q h
      cases st with
      | none => simp at h
      | some s =>
          exact stepL_lattice c ξ hξ t s (hst _ _ _ rfl |> fun h => by
            obtain ⟨g0, a0, q0⟩ := s; exact h) g a q h

theorem OnLattice.zero {L : ℝ} : OnLattice L 0 := ⟨0, by simp⟩

/-- A2b: momentum-resolved finite-plane expansion (all frequencies on the lattice `(2π/L)ℤ`). -/
theorem localized_charge_word_expansion_pair {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ} (hL : 0 < L)
    (hξ : ∀ n, OnLattice L (ξ n)) (hq : ∀ b, OnLattice L (qφ b))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ L) (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    ((∫ x in (0 : ℝ)..L, φ x * density j (fourierSeries c ξ) x : ℝ) : ℂ) =
      ∑ p : ι × (Fin j → Letter ι) × κ, ∑ w2 : Fin j → Letter ι,
        statePair L c ξ (evalL c ξ (List.ofFn w2) (mulState d qφ p.2.2
            (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1))))) := by
  rw [localized_charge_word_expansion c ξ d qφ (fourierSeries_periodic hL c ξ hξ) hφ hφp hφd j]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun w2 _ => ?_
  refine integral_conj_stWave hL c ξ hξ _ ?_
  have h1 : ∀ g a q, evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1)) = some (g, a, q) →
      OnLattice L q := by
    refine evalL_lattice c ξ hξ _ _ ?_
    intro g a q h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, -, rfl⟩ := h; exact hξ _
  have h2 : ∀ g a q, mulState d qφ p.2.2 (evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1))) =
      some (g, a, q) → OnLattice L q := by
    intro g a q h
    cases hs : evalL c ξ (List.ofFn p.2.1) (some (0, c p.1, ξ p.1)) with
    | none => simp [hs, mulState] at h
    | some s =>
        obtain ⟨g0, a0, q0⟩ := s
        rw [hs] at h
        simp only [mulState, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl⟩ := h
        exact (h1 g0 a0 q0 hs).add (hq _)
  exact evalL_lattice c ξ hξ _ _ h2


end

end FourierWords
end NlsGge.Hierarchy.Positive
