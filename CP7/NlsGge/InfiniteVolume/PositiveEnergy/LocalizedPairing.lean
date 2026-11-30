import NlsGge.Hierarchy.Positive.JacobiIdentity
import NlsGge.Hierarchy.Positive.Densities
import NlsGge.Hierarchy.Positive.GradedSymmetry

/-!
# MO-15 adapter (A2, E-pair): the localized charge as a graded pairing

Proof-internal helper of `thm:MO-15`.  For smooth `L`-periodic `u` and a smooth `L`-periodic real
multiplier `φ`, `∫₀ᴸ φ ρ_{2j}(u) = ⟨v_u, 𝒜_u^j (φ · 𝒜_u^j v_u)⟩` (paper eq. C07-midpoint), obtained by
moving `j` factors of the symmetric operator `𝒜_u` across the pairing (IN-GRADED-SYMMETRY).
-/

set_option autoImplicit false

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive
open scoped ComplexConjugate ContDiff

noncomputable section

/-- A graded field of smooth `L`-periodic grades with finitely many nonzero grades. -/
def SmoothPeriodicGraded (L : ℝ) (g : GradedField) : Prop :=
  (∀ k, ContDiff ℝ ∞ (g k) ∧ Function.Periodic (g k) L) ∧ HasFiniteGrades g

theorem SmoothPeriodicGraded.zeroBasedOperator {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hup : Function.Periodic u L) {g : GradedField} (hg : SmoothPeriodicGraded L g) :
    SmoothPeriodicGraded L (zeroBasedOperator u g) := by
  obtain ⟨hk, N, hN⟩ := hg
  refine ⟨fun k => ⟨contDiff_zeroBasedOperator hu (fun k => (hk k).1) k, ?_⟩, N + 1, ?_⟩
  · intro x
    have hlow : lowerGrade g k (x + L) = lowerGrade g k x := by
      cases k with
      | zero => rfl
      | succ k => exact (hk k).2 x
    simp only [Hierarchy.Positive.zeroBasedOperator]
    rw [periodic_deriv (hk k).2 x, hup x, hlow, (hk (k + 1)).2 x]
  · intro k hk'
    funext x
    have h1 : g k = 0 := hN k (by omega)
    have h2 : g (k + 1) = 0 := hN (k + 1) (by omega)
    have h3 : lowerGrade g k = 0 := by
      cases k with
      | zero => omega
      | succ k => exact hN k (by omega)
    simp [Hierarchy.Positive.zeroBasedOperator, h1, h2, h3]

theorem SmoothPeriodicGraded.iterate {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hup : Function.Periodic u L) {g : GradedField} (hg : SmoothPeriodicGraded L g) (m : ℕ) :
    SmoothPeriodicGraded L ((Hierarchy.Positive.zeroBasedOperator u)^[m] g) := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih =>
      rw [Function.iterate_succ_apply]
      exact ih (hg.zeroBasedOperator hu hup)

theorem smoothPeriodicGraded_seedIterate {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hup : Function.Periodic u L) (m : ℕ) : SmoothPeriodicGraded L (seedIterate u m) :=
  ⟨fun k => ⟨contDiff_seedIterate hu m k, periodic_seedIterate hup m k⟩,
    hasFiniteGrades_seedIterate u m⟩

/-- Moving `m` factors of `𝒜_u` across the periodic pairing. -/
theorem periodPairing_iterate {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hup : Function.Periodic u L) (m : ℕ) :
    ∀ g : GradedField, SmoothPeriodicGraded L g →
      periodPairing L (seedIterate u m) g =
        periodPairing L (zeroBasedSeed u) ((Hierarchy.Positive.zeroBasedOperator u)^[m] g) := by
  induction m with
  | zero => intro g _; rfl
  | succ m ih =>
      intro g hg
      rw [seedIterate_succ, ← periodPairing_symmetric L u (seedIterate u m) g hu
        (smoothPeriodicGraded_seedIterate hu hup m).1 hg.1
        (smoothPeriodicGraded_seedIterate hu hup m).2 hg.2]
      rw [ih _ (hg.zeroBasedOperator hu hup), Function.iterate_succ_apply]

/-- The localized pairing: `φ`-weighted density as the self-pairing of `𝒜_u^j v_u` against `φ · 𝒜_u^j v_u`. -/
theorem periodPairing_mul_self {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    periodPairing L (seedIterate u j) (fun k x => (φ x : ℂ) * seedIterate u j k x) =
      ((∫ x in (0 : ℝ)..L, φ x * density j u x : ℝ) : ℂ) := by
  have hN : ∀ k, j + 1 ≤ k → seedIterate u j k = 0 :=
    fun k hk => iterate_zeroBasedSeed_support u j k (by omega)
  have cG : ∀ k, Continuous (seedIterate u j k) := fun k => (contDiff_seedIterate hu j k).continuous
  have cφ : Continuous (fun x => (φ x : ℂ)) := Complex.continuous_ofReal.comp hφ.continuous
  unfold periodPairing
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (j + 1)) (fun k hk => by
    by_contra hkn
    apply hk
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hkn
    simp [hN k hkn])]
  rw [← intervalIntegral.integral_finsetSum (f := fun k x =>
      conj (seedIterate u j k x) * ((φ x : ℂ) * seedIterate u j k x)) (fun k _ =>
    ((Complex.continuous_conj.comp (cG k)).mul (cφ.mul (cG k))).intervalIntegrable _ _)]
  rw [← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr (fun x _ => ?_)
  rw [density_eq_pointwiseSqNorm, pointwiseSqNorm_eq_sum hN, Complex.ofReal_mul,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]

/-- E-pair: `∫₀ᴸ φ ρ_{2j}(u) = ⟨v_u, 𝒜_u^j (φ · 𝒜_u^j v_u)⟩` for smooth periodic `u`, `φ`. -/
theorem localized_density_eq_pairing {L : ℝ} {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hup : Function.Periodic u L) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφp : Function.Periodic φ L) (j : ℕ) :
    ((∫ x in (0 : ℝ)..L, φ x * density j u x : ℝ) : ℂ) =
      periodPairing L (zeroBasedSeed u)
        ((Hierarchy.Positive.zeroBasedOperator u)^[j]
          (fun k x => (φ x : ℂ) * seedIterate u j k x)) := by
  rw [← periodPairing_mul_self hu hφ j]
  refine periodPairing_iterate hu hup j _ ⟨fun k => ⟨?_, ?_⟩, ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp hφ).mul (contDiff_seedIterate hu j k)
  · intro x
    simp only [hφp x, periodic_seedIterate hup j k x]
  · obtain ⟨N, hN⟩ := hasFiniteGrades_seedIterate u j
    exact ⟨N, fun k hk => by funext x; simp [hN k hk]⟩

end

end NlsGge.InfiniteVolume.PositiveEnergy
