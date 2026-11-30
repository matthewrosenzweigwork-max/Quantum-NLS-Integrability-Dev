import NlsGge.Signed.GaussianWordsJacobiWickExpand
import NlsGge.Signed.GaussianWordsPhysicalJets

/-!
# Fourier label expansion of each integrated Jacobi word (FP-17 (ii), J3)

For the actual finite Fourier field `u = fourierPartial L N z` (zero mode retained,
normalization `(√L)⁻¹` per field factor), the integrated word
`∫₀ᴸ conj u · action u m (toWord p v) seed 0` is, for EVERY direction vector `p` and
placement `v ∈ wordsJ m j`, an explicit finite sum over label assignments
`μ : Fin (j+2) → modes` (slot `j+1` = outer conjugate) of a Gaussian monomial
`∏ physCoef` times a deterministic kernel. Barred slots (down letters and the outer
slot, `barJ`) carry `conj((√L)⁻¹ z)` and the NEGATIVE frequency. Each monomial is
integrable under the physical coordinate law, so every integrated word is integrable.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff

namespace NlsGge.Signed.Periodic
namespace JacobiWick

open NlsGge.Hierarchy.Positive
open DerivativePlacement
open GaussianWordExpansion

/-- The cutoff mode set as a finite type (zero mode included). -/
abbrev Modes (N : ℕ) := ↥(NlsGge.Pilot.symmetricModes N)

/-- Barred slots of `Fin (j+2)`: down letters and the outer slot `j+1`. For `j = 2k` this
is literally `IsBarred`. -/
def barJ {j : ℕ} (p : Fin j → Bool) (i : Fin (j + 2)) : Prop :=
  if h : 1 ≤ i.val ∧ i.val ≤ j then p ⟨i.val - 1, by omega⟩ = false else i.val = j + 1

theorem isBarred_eq_barJ {k : ℕ} (p : Fin (2 * k) → Bool) : IsBarred p = barJ p := rfl

/-- The orthonormal-basis normalization of one field factor. -/
def fieldNorm (L : ℝ) : ℂ := (Real.sqrt L : ℂ)⁻¹

/-- Coefficient of label `a` in slot `i`. -/
def physCoef {j : ℕ} (L : ℝ) (p : Fin j → Bool) (z : ℤ → ℂ) (i : Fin (j + 2)) (a : ℤ) : ℂ := by
  classical
  exact if barJ p i then conj (fieldNorm L * z a) else fieldNorm L * z a

/-- Signed frequency of label `a` in slot `i`. -/
def physFreq {j : ℕ} (L : ℝ) (p : Fin j → Bool) (i : Fin (j + 2)) (a : ℤ) : ℝ := by
  classical
  exact if barJ p i then -physicalFrequency L a else physicalFrequency L a

theorem physCoef_of_bar {j : ℕ} (L : ℝ) (p : Fin j → Bool) (z : ℤ → ℂ) {i : Fin (j + 2)}
    (hb : barJ p i) (a : ℤ) : physCoef L p z i a = conj (fieldNorm L * z a) := by
  unfold physCoef
  rw [ite_eq_left hb]

theorem physCoef_of_not_bar {j : ℕ} (L : ℝ) (p : Fin j → Bool) (z : ℤ → ℂ) {i : Fin (j + 2)}
    (hb : ¬ barJ p i) (a : ℤ) : physCoef L p z i a = fieldNorm L * z a := by
  unfold physCoef
  rw [ite_eq_right hb]

theorem physFreq_of_bar {j : ℕ} (L : ℝ) (p : Fin j → Bool) {i : Fin (j + 2)}
    (hb : barJ p i) (a : ℤ) : physFreq L p i a = -physicalFrequency L a := by
  unfold physFreq
  rw [ite_eq_left hb]

theorem physFreq_of_not_bar {j : ℕ} (L : ℝ) (p : Fin j → Bool) {i : Fin (j + 2)}
    (hb : ¬ barJ p i) (a : ℤ) : physFreq L p i a = physicalFrequency L a := by
  unfold physFreq
  rw [ite_eq_right hb]

theorem barJ_last {j : ℕ} (p : Fin j → Bool) : barJ p (Fin.last (j + 1)) := by
  unfold barJ
  rw [dite_eq_right (by simp)]
  simp

theorem conj_planeWave (q x : ℝ) : conj (planeWave q x) = planeWave (-q) x := by
  unfold planeWave
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring

theorem fourierPartial_eq_sum (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    fourierPartial L N z x =
      ∑ a : Modes N, fieldNorm L * z a * planeWave (physicalFrequency L a) x := by
  unfold fourierPartial
  rw [Finset.mul_sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold planeWave fieldNorm
  have he : Complex.exp (((physicalFrequency L a * x : ℝ) : ℂ) * Complex.I) =
      Complex.exp (Complex.I * (physicalFrequency L a : ℂ) * (x : ℂ)) := by
    congr 1
    push_cast
    ring
  rw [he]
  ring

theorem conj_fourierPartial_eq_sum (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (x : ℝ) :
    conj (fourierPartial L N z x) =
      ∑ a : Modes N, conj (fieldNorm L * z a) * planeWave (-physicalFrequency L a) x := by
  rw [fourierPartial_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, conj_planeWave]

theorem slotField_of_bar {j : ℕ} (p : Fin j → Bool) (u : ℝ → ℂ) {t : ℕ} (ht : t ≤ j)
    (hb : barJ p ⟨t, by omega⟩) (x : ℝ) : slotField p u t x = conj (u x) := by
  unfold barJ at hb
  split_ifs at hb with h1
  · unfold slotField
    have h1' : 1 ≤ t ∧ t ≤ j := h1
    rw [dite_eq_left (show 0 < t ∧ t - 1 < j by omega)]
    simp [hb]
  · simp at hb
    omega

theorem slotField_of_not_bar {j : ℕ} (p : Fin j → Bool) (u : ℝ → ℂ) {t : ℕ} (ht : t ≤ j)
    (hb : ¬ barJ p ⟨t, by omega⟩) (x : ℝ) : slotField p u t x = u x := by
  unfold slotField
  by_cases h : 0 < t ∧ t - 1 < j
  · have hp : p ⟨t - 1, h.2⟩ = true := by
      unfold barJ at hb
      split_ifs at hb with h1
      · simpa using hb
      · simp at h1
        omega
    rw [dite_eq_left h, ite_eq_left hp]
  · rw [dite_eq_right h]

/-- Every slot of the physical word is a finite sum of labelled plane waves. -/
theorem slotField_fourier_eq {j : ℕ} (p : Fin j → Bool) (L : ℝ) (N : ℕ) (z : ℤ → ℂ)
    {t : ℕ} (ht : t ≤ j) (x : ℝ) :
    slotField p (fourierPartial L N z) t x =
      ∑ a : Modes N, physCoef L p z ⟨t, by omega⟩ a *
        planeWave (physFreq L p ⟨t, by omega⟩ a) x := by
  by_cases hb : barJ p ⟨t, by omega⟩
  · rw [slotField_of_bar p _ ht hb, conj_fourierPartial_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [physCoef_of_bar L p z hb, physFreq_of_bar L p hb]
  · rw [slotField_of_not_bar p _ ht hb, fourierPartial_eq_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [physCoef_of_not_bar L p z hb, physFreq_of_not_bar L p hb]

theorem contDiff_planeWave (q : ℝ) : ContDiff ℝ ∞ (planeWave q) := by
  unfold planeWave
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

/-- The deterministic kernel of one label assignment: outer plane wave times the
single-label word action, integrated over one period. -/
def wordKernel {m j : ℕ} (L : ℝ) (p : Fin j → Bool) (v : Fin m → Option (Fin j))
    (μ : Fin (j + 2) → ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..L, planeWave (physFreq L p (Fin.last (j + 1)) (μ (Fin.last (j + 1)))) x *
    bAction p (extSlot fun t => planeWave (physFreq L p t.castSucc (μ t.castSucc))) v 0 x

theorem continuous_bAction_zero {m j : ℕ} (p : Fin j → Bool) {F : ℕ → ℝ → ℂ}
    (hF : ∀ s, ContDiff ℝ ∞ (F s)) (v : Fin m → Option (Fin j)) :
    Continuous (bAction p F v 0) :=
  (smooth_foldl p hF _ (smooth_seedField (hF 0)) 0).continuous

/-- J3: the integrated physical Jacobi word as a finite sum of Gaussian monomials
times deterministic kernels, for every direction vector and placement. -/
theorem wordIntegral_toWord_eq {m j : ℕ} (L : ℝ) (N : ℕ) (z : ℤ → ℂ) (p : Fin j → Bool)
    (v : Fin m → Option (Fin j)) (hv : v ∈ wordsJ m j) :
    (∫ x in (0 : ℝ)..L, conj (fourierPartial L N z x) *
        action (fourierPartial L N z) m (toWord p v) (zeroBasedSeed (fourierPartial L N z)) 0 x) =
      ∑ μ : Fin (j + 2) → Modes N,
        (∏ i, physCoef L p z i (μ i)) * wordKernel L p v (fun i => (μ i : ℤ)) := by
  classical
  set u := fourierPartial L N z
  let φ : Fin (j + 1) → Modes N → ℝ → ℂ := fun t a => planeWave (physFreq L p t.castSucc a)
  let c : Fin (j + 1) → Modes N → ℂ := fun t a => physCoef L p z t.castSucc a
  have hφ : ∀ t a, ContDiff ℝ ∞ (φ t a) := fun t a => contDiff_planeWave _
  have hslot : bAction p (slotField p u) v = bAction p (slotMap φ c) v := by
    apply bAction_congr
    intro s hs
    funext x
    rw [slotField_fourier_eq p L N z hs x]
    simp only [slotMap, extSlot, dite_eq_left (Nat.lt_succ_of_le hs), φ, c]
    rfl
  rw [action_toWord, hslot, bAction_expand p v hv φ hφ c]
  have hB (lam : Fin (j + 1) → Modes N) : Continuous
      (bAction p (extSlot fun t => φ t (lam t)) v 0) :=
    continuous_bAction_zero p (contDiff_extSlot fun t => hφ t _) v
  have hpt (x : ℝ) : conj (u x) *
      (∑ lam : Fin (j + 1) → Modes N, (∏ t, c t (lam t)) •
        bAction p (extSlot fun t => φ t (lam t)) v) 0 x =
      ∑ μ : Fin (j + 2) → Modes N, (∏ i, physCoef L p z i (μ i)) *
        (planeWave (physFreq L p (Fin.last (j + 1)) (μ (Fin.last (j + 1)))) x *
          bAction p (extSlot fun t => planeWave (physFreq L p t.castSucc (μ t.castSucc))) v
            0 x) := by
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (j + 2) => Modes N)),
      Fintype.sum_prod_type]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [conj_fourierPartial_eq_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
      Fin.snoc_last, physCoef_of_bar L p z (barJ_last p), physFreq_of_bar L p (barJ_last p), c, φ]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun μ _ => ?_
    rw [intervalIntegral.integral_const_mul]
    rfl
  · intro μ _
    exact (continuous_const.mul ((contDiff_planeWave _).continuous.mul
      (continuous_bAction_zero p (contDiff_extSlot fun t => contDiff_planeWave _) v))).intervalIntegrable _ _

/-! ### Gaussian monomials as products of labelled linear forms -/

theorem sum_indicator_modes (N : ℕ) (e : Fin (NlsGge.Pilot.symmetricModes N).card ≃
    NlsGge.Pilot.symmetricModes N) (κ : ℂ) (z : ℤ → ℂ) (q : Modes N) :
    (∑ n, (if (e n : ℤ) = q then κ else 0) * z (e n)) = κ * z q := by
  classical
  rw [Equiv.sum_comp e (fun y : Modes N => (if (y : ℤ) = q then κ else 0) * z y)]
  rw [Fintype.sum_eq_single q]
  · simp
  · intro y hy
    have : (y : ℤ) ≠ q := fun h => hy (Subtype.ext h)
    simp [this]

/-- The monomial of a label assignment, split into unbarred linear forms and barred
conjugate linear forms of the actual Fourier coordinates. -/
theorem prod_physCoef_eq_linear {j : ℕ} (L : ℝ) (N : ℕ) (p : Fin j → Bool) (z : ℤ → ℂ)
    (μ : Fin (j + 2) → Modes N) [DecidablePred (barJ p)]
    (e : Fin (NlsGge.Pilot.symmetricModes N).card ≃ NlsGge.Pilot.symmetricModes N) :
    (∏ i, physCoef L p z i (μ i)) =
      (∏ i : {i // ¬ barJ p i}, ∑ n,
          (if (e n : ℤ) = μ i then fieldNorm L else 0) * z (e n)) *
        ∏ i : {i // barJ p i}, star (∑ n,
          (if (e n : ℤ) = μ i then fieldNorm L else 0) * z (e n)) := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (barJ p), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_indicator_modes, physCoef_of_not_bar L p z i.property]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [sum_indicator_modes, physCoef_of_bar L p z i.property]
    rfl

theorem integrable_prod_physCoef {j : ℕ} (S : ℝ → ℝ) (L : ℝ) (N : ℕ) (p : Fin j → Bool)
    (μ : Fin (j + 2) → Modes N) :
    Integrable (fun z : ℤ → ℂ => ∏ i, physCoef L p z i (μ i)) (fourierCoordinateLaw S L) := by
  classical
  let e := (NlsGge.Pilot.symmetricModes N).equivFin.symm
  simp_rw [prod_physCoef_eq_linear L N p _ μ e]
  exact integrable_physical_labelled_product S L _ e _ _

/-- Every integrated physical Jacobi word is integrable under the coordinate law. -/
theorem integrable_wordIntegral_toWord {m j : ℕ} (S : ℝ → ℝ) (L : ℝ) (N : ℕ)
    (p : Fin j → Bool) (v : Fin m → Option (Fin j)) (hv : v ∈ wordsJ m j) :
    Integrable (fun z : ℤ → ℂ => ∫ x in (0 : ℝ)..L, conj (fourierPartial L N z x) *
        action (fourierPartial L N z) m (toWord p v) (zeroBasedSeed (fourierPartial L N z)) 0 x)
      (fourierCoordinateLaw S L) := by
  simp_rw [wordIntegral_toWord_eq L N _ p v hv]
  exact integrable_finsetSum _ fun μ _ =>
    (integrable_prod_physCoef S L N p μ).mul_const _

end JacobiWick
end NlsGge.Signed.Periodic
