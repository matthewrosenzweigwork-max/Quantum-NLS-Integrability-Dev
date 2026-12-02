import LiebLiniger.FixedPeriod.Spectral.RootLocalization
import LiebLiniger.FixedPeriod.Spectral.BetheMinimizer

/-! The source localization proposition for the uniquely constructed auxiliary Bethe roots. -/
set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Spectral

/-- The positive reciprocal estimate consumes only existence of actual auxiliary roots,
with no assumed localization, separation, or moment estimate. -/
theorem positive_reciprocal_of_auxiliary_existence {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε)
    (hsolve : ∀ (n : ℕ) (p : Fin n → ℝ), Monotone p →
      ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ a, betheResidual L ε p y a = 0)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0)
    (i : Fin N) (hpi : 0 < labels i)
    (hlarge : 16 * Real.sqrt (ε * N / L) ≤ labels i) :
    |x i - labels i| ≤
      (8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / labels i := by
  classical
  have hq : Monotone (prefixLabels labels i) :=
    hp.comp (subsystemEnum (Finset.Iic i)).monotone
  obtain ⟨ys, hys, hysroot⟩ := hsolve (Finset.Ici i).card (fun _ => labels i) monotone_const
  obtain ⟨y, hy, hyroot⟩ := hsolve (Finset.Iic i).card
    (twoGroupLabels (prefixLabels labels i) (labels i))
    (twoGroupLabels_mono _ hq hpi)
  obtain ⟨z, hz, hzroot⟩ := hsolve (upperGroup (prefixLabels labels i) (labels i)).card
    (fun _ => labels i + 8 * ε * N / (L * labels i)) monotone_const
  apply positive_reciprocal_from_auxiliary_solutions hL hε labels x hp hx hxroot i hpi hlarge
    ys hys hysroot y hy hyroot ?_ ?_ z hz hzroot
  · intro u _hu
    exact hsolve (Finset.Ici u).card (fun _ => labels i) monotone_const
  · intro b _hb
    exact hsolve (Finset.Iic b).card (fun _ => labels i / 2) monotone_const

/-- Both inequalities of the frozen root-localization proposition. The sole additional
contract is actual auxiliary-root existence (S1-010), discharged in the final theorem below. -/
theorem root_localization_of_auxiliary_existence {N : ℕ} {L ε : ℝ}
    (hL : 0 < L) (hε : 0 < ε)
    (hsolve : ∀ (n : ℕ) (p : Fin n → ℝ), Monotone p →
      ∃ y : Fin n → ℝ, StrictMono y ∧ ∀ a, betheResidual L ε p y a = 0)
    (labels x : Fin N → ℝ) (hp : Monotone labels) (hx : StrictMono x)
    (hxroot : ∀ a, betheResidual L ε labels x a = 0) :
    (∀ i, |x i - labels i| ≤ 2 * Real.sqrt (ε * N / L)) ∧
      ∀ i, labels i ≠ 0 → 16 * Real.sqrt (ε * N / L) ≤ |labels i| →
        |x i - labels i| ≤
          (8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / |labels i| := by
  classical
  constructor
  · intro i
    obtain ⟨yp, hyp, hyproot⟩ := hsolve (Finset.Iic i).card (fun _ => labels i) monotone_const
    obtain ⟨ys, hys, hysroot⟩ := hsolve (Finset.Ici i).card (fun _ => labels i) monotone_const
    exact global_displacement_from_constant_block_solutions hL hε labels x hp hx hxroot
      i yp hyp hyproot ys hys hysroot
  · intro i hpi hlarge
    rcases lt_or_gt_of_ne hpi with hneg | hpos
    · have hpr : Monotone (reflectedVector labels) := by
        intro a b hab
        exact neg_le_neg (hp (Fin.rev_le_rev.mpr hab))
      have hxr : StrictMono (reflectedVector x) := strictMono_reflect hx
      have hxrr (a : Fin N) :
          betheResidual L ε (reflectedVector labels) (reflectedVector x) a = 0 := by
        have heq := betheResidual_reflect L ε labels x a
        rw [hxroot a.rev, neg_zero] at heq
        exact heq
      have hposr : 0 < reflectedVector labels i.rev := by
        simpa only [reflectedVector, Fin.rev_rev] using neg_pos.mpr hneg
      have hlarger : 16 * Real.sqrt (ε * N / L) ≤ reflectedVector labels i.rev := by
        simpa only [reflectedVector, Fin.rev_rev, abs_of_neg hneg] using hlarge
      have hb := positive_reciprocal_of_auxiliary_existence hL hε hsolve
        (reflectedVector labels) (reflectedVector x) hpr hxr hxrr i.rev hposr hlarger
      have hmoment := label_second_moment_reflect ε labels
      simpa only [reflectedVector, Fin.rev_rev, neg_sub_neg, abs_sub_comm,
        hmoment, abs_of_neg hneg] using hb
    · simpa only [abs_of_pos hpos] using
        positive_reciprocal_of_auxiliary_existence hL hε hsolve labels x hp hx hxroot i hpos
          (by simpa only [abs_of_pos hpos] using hlarge)

/-- The canonical auxiliary roots are chosen from the proved unique strict
zero of the literal residual, with the original real labels. -/
noncomputable def auxiliaryRoots {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) : Fin N → ℝ :=
  Classical.choose (LiebLiniger.FixedPeriod.auxiliary_bethe_exists_unique hL hε labels hp).exists

/-- The chosen roots satisfy the source ordering and exact Bethe equations. -/
theorem auxiliaryRoots_spec {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) :
    StrictMono (auxiliaryRoots L ε hL hε labels hp) ∧
      ∀ a, betheResidual L ε labels (auxiliaryRoots L ε hL hε labels hp) a = 0 :=
  Classical.choose_spec
    (LiebLiniger.FixedPeriod.auxiliary_bethe_exists_unique hL hε labels hp).exists

/-- Every exact strictly ordered solution is the chosen source root vector. -/
theorem auxiliaryRoots_unique {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) {x : Fin N → ℝ}
    (hx : StrictMono x) (hz : ∀ a, betheResidual L ε labels x a = 0) :
    x = auxiliaryRoots L ε hL hε labels hp := by
  have hs := auxiliaryRoots_spec L ε hL hε labels hp
  exact ordered_solution_unique hL hε labels x (auxiliaryRoots L ε hL hε labels hp)
    hx hs.1 hz hs.2

/-- Full characterization of the canonical roots by the source equations and chamber. -/
theorem eq_auxiliaryRoots_iff {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) (x : Fin N → ℝ) :
    x = auxiliaryRoots L ε hL hε labels hp ↔
      StrictMono x ∧ ∀ a, betheResidual L ε labels x a = 0 := by
  constructor
  · intro heq
    subst x
    exact auxiliaryRoots_spec L ε hL hε labels hp
  · intro hs
    exact auxiliaryRoots_unique L ε hL hε labels hp hs.1 hs.2

/-- The frozen localization proposition for the actual uniquely constructed
auxiliary roots; no imported existence or localization contract remains. -/
theorem auxiliary_root_localization {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) :
    (∀ i, |auxiliaryRoots L ε hL hε labels hp i - labels i| ≤
      2 * Real.sqrt (ε * N / L)) ∧
      ∀ i, labels i ≠ 0 → 16 * Real.sqrt (ε * N / L) ≤ |labels i| →
        |auxiliaryRoots L ε hL hε labels hp i - labels i| ≤
          (8 * ε * N / L + 4 * Real.sqrt ((ε * ∑ a, (labels a) ^ 2) / L)) / |labels i| := by
  have hroots := auxiliaryRoots_spec L ε hL hε labels hp
  exact root_localization_of_auxiliary_existence hL hε
    (fun n p hmono =>
      (LiebLiniger.FixedPeriod.auxiliary_bethe_exists_unique hL hε p hmono).exists)
    labels (auxiliaryRoots L ε hL hε labels hp) hp hroots.1 hroots.2

end LiebLiniger.FixedPeriod.Spectral
