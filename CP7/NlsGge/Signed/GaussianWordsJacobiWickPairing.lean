import NlsGge.Signed.GaussianWordsJacobiWickFourier

/-!
# Wick pairing of a returning physical Jacobi word (FP-17 (ii), J4/J5)

For a return path `p ∈ paths k` and a placement `v ∈ words n k`:
* `expect_prod_physCoef`: the proper-complex Wick formula (`physical_labelled_wick`) for
  the monomial of a label assignment; every matched pair gives exactly
  `(√L)⁻¹ · conj((√L)⁻¹) / S(ξ) = 1/(L S(ξ))`, the zero mode included.
* `wordKernel_ext`: on a matched label assignment the signed frequencies of all
  `2k+2` slots cancel, the period integral is exactly `L`, and the kernel is
  `L · multiplier (grade p) (signedFrequency p e ξ) v` (certified `wordAction_eq_multiplier`).
* `integral_pi_covarianceMeasure`: the literal finite atomic product integral.
* `expect_wordIntegral_toWord`: `L⁻¹ 𝔼 ∫₀ᴸ conj u · action = ∑ₑ contribution`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal

namespace NlsGge.Signed.Periodic
namespace JacobiWick

open NlsGge.Hierarchy.Positive
open DerivativePlacement
open GaussianWordExpansion

/-! ### Pairing witnesses -/

theorem card_unbarred {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    [DecidablePred (IsBarred p)] : Fintype.card (Unbarred p) = k + 1 := by
  rw [Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : ¬ IsBarred p 0 := by
    unfold IsBarred
    simp
  have hl : IsBarred p (Fin.last (2 * k)).succ := by
    unfold IsBarred
    simp
  have hm (r : Fin (2 * k)) : (¬ IsBarred p r.castSucc.succ) ↔ p r = true := by
    unfold IsBarred
    rw [dite_eq_left (show 1 ≤ (r.castSucc.succ).val ∧ (r.castSucc.succ).val ≤ 2 * k by
      simp)]
    have hr : (⟨(r.castSucc.succ).val - 1, by simp⟩ : Fin (2 * k)) = r := Fin.ext (by simp)
    rw [hr]
    simp
  simp only [h0, hl, hm, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
    Nat.add_zero]
  have hk := (Finset.mem_filter.mp hp).2.1
  rw [← Finset.card_filter, hk, Nat.add_comm]

theorem nonempty_pairing {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k) :
    Nonempty (Unbarred p ≃ Barred p) := by
  classical
  have hU := card_unbarred hp
  have hc := Fintype.card_subtype_compl (IsBarred p)
  have hle := Fintype.card_subtype_le (IsBarred p)
  simp only [Fintype.card_fin] at hc hle
  have hB : Fintype.card (Barred p) = k + 1 := by
    change Fintype.card {i // IsBarred p i} = k + 1
    change Fintype.card {i // ¬ IsBarred p i} = k + 1 at hU
    omega
  exact ⟨Fintype.equivOfCardEq (hU.trans hB.symm)⟩

/-! ### Wick formula for one label assignment -/

theorem fieldNorm_mul_star {L : ℝ} (hL : 0 < L) :
    fieldNorm L * star (fieldNorm L) = (L : ℂ)⁻¹ := by
  have hsq : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hL.le
  unfold fieldNorm
  rw [show star ((Real.sqrt L : ℂ)⁻¹) = (Real.sqrt L : ℂ)⁻¹ by
    rw [star_inv₀]; congr 1; exact Complex.conj_ofReal _]
  rw [← mul_inv, hsq]

open Classical in
/-- J4: Wick's formula for the monomial of a label assignment on a return path. Each
matched (unbarred, barred) pair carries the literal covariance weight `1/(L S(ξ))`. -/
theorem expect_prod_physCoef {k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (μ : Fin (2 * k + 2) → Modes N) :
    (∫ z, ∏ i, physCoef L p z i (μ i) ∂fourierCoordinateLaw S L) =
      ∑ f : {i // ¬ barJ p i} ≃ {i // barJ p i}, ∏ i : {i // ¬ barJ p i},
        if μ i.val = μ (f i).val then
          (((1 / (L * S (physicalFrequency L (μ i.val)))) : ℝ) : ℂ) else 0 := by
  obtain ⟨pair⟩ := nonempty_pairing hp
  let e := (NlsGge.Pilot.symmetricModes N).equivFin.symm
  simp_rw [prod_physCoef_eq_linear L N p _ μ e]
  rw [physical_labelled_wick (ι := {i // ¬ barJ p i}) (κ := {i // barJ p i}) pair S L _ e hS]
  refine Finset.sum_congr rfl fun f _ => Finset.prod_congr rfl fun i _ => ?_
  rw [Equiv.sum_comp e (fun y : Modes N =>
    (if (y : ℤ) = μ i then fieldNorm L else 0) *
      star (if (y : ℤ) = μ (f i) then fieldNorm L else 0) /
        (S (physicalFrequency L y) : ℂ))]
  rw [Fintype.sum_eq_single (μ i)]
  · by_cases h : μ i.val = μ (f i).val
    · have h' : ((μ i : ℤ) = μ (f i)) := congrArg Subtype.val h
      rw [ite_eq_left h]
      simp only [h', ite_true]
      rw [fieldNorm_mul_star hL]
      have hS' := hS _ (μ (f i)).property
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
      have hS'' : (S (physicalFrequency L (μ (f i))) : ℂ) ≠ 0 := by exact_mod_cast hS'.ne'
      push_cast
      field_simp
    · have h' : ¬ ((μ i : ℤ) = μ (f i)) := fun h2 => h (Subtype.ext h2)
      rw [ite_eq_right h]
      simp [h']
  · intro y hy
    have : ¬ ((y : ℤ) = μ i) := fun h2 => hy (Subtype.ext h2)
    simp [this]

/-! ### Constraint reindexing -/

/-- Label assignments respecting the matching `f` are exactly the extensions of
assignments on the unbarred slots. -/
def extendAlong {σ β : Type*} {bar : σ → Prop} [DecidablePred bar]
    (f : {i // ¬ bar i} ≃ {i // bar i}) (ν : {i // ¬ bar i} → β) : σ → β :=
  fun s => if h : bar s then ν (f.symm ⟨s, h⟩) else ν ⟨s, h⟩

theorem sum_constraint_eq {σ β R : Type*} [Fintype σ] [DecidableEq σ] [Fintype β]
    [DecidableEq β] [AddCommMonoid R] (bar : σ → Prop) [DecidablePred bar]
    (f : {i // ¬ bar i} ≃ {i // bar i}) (G : (σ → β) → R) :
    (∑ μ : σ → β, if (∀ i : {i // ¬ bar i}, μ i.val = μ (f i).val) then G μ else 0) =
      ∑ ν : {i // ¬ bar i} → β, G (extendAlong f ν) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun μ i => μ i.val) (extendAlong f) ?_ ?_ ?_ ?_ ?_
  · intro μ _
    exact Finset.mem_univ _
  · intro ν _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
    simp [extendAlong, i.property, (f i).property]
  · intro μ hμ
    have hc := (Finset.mem_filter.mp hμ).2
    funext s
    by_cases h : bar s
    · simp only [extendAlong, h, dite_true]
      have := hc (f.symm ⟨s, h⟩)
      rw [this]
      simp
    · simp [extendAlong, h]
  · intro ν _
    funext i
    simp [extendAlong, i.property]
  · intro μ hμ
    have hc := (Finset.mem_filter.mp hμ).2
    congr 1
    funext s
    by_cases h : bar s
    · simp only [extendAlong, h, dite_true]
      rw [hc (f.symm ⟨s, h⟩)]
      simp
    · simp [extendAlong, h]

/-! ### Frequency cancellation and the kernel -/

theorem signedFrequency_sum_eq_zero {k : ℕ} (p : Fin (2 * k) → Bool)
    (f : Unbarred p ≃ Barred p) (ξ : Unbarred p → ℝ) :
    suffixFrequency (signedFrequency p f ξ) (2 * k + 1) = 0 := by
  classical
  unfold suffixFrequency
  rw [Finset.sum_range (fun t => signedFrequency p f ξ t)]
  have hval (i : Fin (2 * k + 1 + 1)) : signedFrequency p f ξ i.val =
      if hb : IsBarred p i then -ξ (f.symm ⟨i, hb⟩) else ξ ⟨i, hb⟩ := by
    unfold signedFrequency
    rw [dite_eq_left i.isLt]
  simp_rw [hval]
  rw [← Fintype.sum_subtype_add_sum_subtype (IsBarred p)]
  have h1 : (∑ i : {i // IsBarred p i},
      (if hb : IsBarred p i.val then -ξ (f.symm ⟨i.val, hb⟩) else ξ ⟨i.val, hb⟩)) =
      -∑ i : Unbarred p, ξ i := by
    rw [← Equiv.sum_comp f.symm (fun i : Unbarred p => ξ i), ← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ fun i => ?_
    simp [i.property]
  have h2 : (∑ i : {i // ¬ IsBarred p i},
      (if hb : IsBarred p i.val then -ξ (f.symm ⟨i.val, hb⟩) else ξ ⟨i.val, hb⟩)) =
      ∑ i : Unbarred p, ξ i := by
    refine Fintype.sum_congr _ _ fun i => ?_
    simp [i.property]
  rw [h1, h2, neg_add_cancel]

theorem physFreq_extend {k : ℕ} (L : ℝ) (N : ℕ) (p : Fin (2 * k) → Bool)
    [DecidablePred (barJ p)] (f : {i // ¬ barJ p i} ≃ {i // barJ p i})
    (ν : {i // ¬ barJ p i} → Modes N) (i : Fin (2 * k + 2)) :
    physFreq L p i ((extendAlong (bar := barJ p) f ν i : Modes N) : ℤ) =
      signedFrequency p f (fun j => physicalFrequency L (ν j)) i.val := by
  unfold signedFrequency
  rw [dite_eq_left i.isLt]
  by_cases hb : barJ p i
  · have hb' : IsBarred p i := hb
    rw [physFreq_of_bar L p hb]
    simp [extendAlong, hb, hb']
    rfl
  · have hb' : ¬ IsBarred p i := hb
    rw [physFreq_of_not_bar L p hb]
    simp [extendAlong, hb, hb']
    rfl

theorem planeWave_zero (x : ℝ) : planeWave 0 x = 1 := by
  simp [planeWave]

/-- J5 (kernel): on a matched assignment the period integral is exactly `L` times the
certified multiplier of the signed frequencies. -/
theorem wordKernel_extend {n k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    (L : ℝ) (N : ℕ) [DecidablePred (barJ p)] (f : {i // ¬ barJ p i} ≃ {i // barJ p i})
    (ν : {i // ¬ barJ p i} → Modes N) (v : Fin (2 * n) → Option (Fin (2 * k)))
    (hv : v ∈ DerivativePlacement.words n k) :
    wordKernel L p v (fun i => ((extendAlong (bar := barJ p) f ν i : Modes N) : ℤ)) =
      (L : ℂ) * (multiplier (grade p)
        (signedFrequency p f (fun j => physicalFrequency L (ν j))) v : ℂ) := by
  set xi := signedFrequency p f (fun j => physicalFrequency L (ν j))
  have hslot : bAction p (extSlot fun t : Fin (2 * k + 1) => planeWave (physFreq L p t.castSucc
      ((extendAlong (bar := barJ p) f ν t.castSucc : Modes N) : ℤ))) v =
      bAction p (fun t => planeWave (xi t)) v := by
    apply bAction_congr
    intro s hs
    funext x
    simp only [extSlot, dite_eq_left (Nat.lt_succ_of_le hs)]
    rw [physFreq_extend]
    rfl
  have hlast : physFreq L p (Fin.last (2 * k + 1))
      ((extendAlong (bar := barJ p) f ν (Fin.last (2 * k + 1)) : Modes N) : ℤ) =
      xi (2 * k + 1) := by
    rw [physFreq_extend]
    rfl
  unfold wordKernel
  rw [hslot, hlast]
  have hpt (x : ℝ) : planeWave (xi (2 * k + 1)) x * bAction p (fun t => planeWave (xi t)) v 0 x =
      (multiplier (grade p) xi v : ℂ) := by
    rw [bAction_planeWave_eq hp xi v hv x]
    calc
      _ = (multiplier (grade p) xi v : ℂ) *
          (planeWave (suffixFrequency xi (2 * k)) x * planeWave (xi (2 * k + 1)) x) := by ring
      _ = _ := by
        rw [← planeWave_add, ← suffixFrequency_succ,
          show suffixFrequency xi (2 * k + 1) = 0 from signedFrequency_sum_eq_zero p f _,
          planeWave_zero, mul_one]
  simp_rw [hpt]
  rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]

/-! ### Finite atomic product integrals -/

theorem pi_atomic_eq {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (w : β → ℝ≥0∞) (hw : ∀ b, w b ≠ ⊤) (pt : β → ℝ) :
    Measure.pi (fun _ : ι => ∑ b, w b • Measure.dirac (pt b)) =
      ∑ ν : ι → β, (∏ i, w (ν i)) • Measure.dirac (fun i => pt (ν i)) := by
  classical
  have hfin : IsFiniteMeasure (∑ b, w b • Measure.dirac (pt b)) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr (fun b _ => by simpa using (hw b).lt_top)
  apply Measure.pi_eq
  intro s hs
  rw [Measure.finsetSum_apply]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs), Finset.prod_mul_distrib]
  congr 1
  by_cases h : ∀ i, pt (ν i) ∈ s i
  · have hm : (fun i => pt (ν i)) ∈ Set.univ.pi s := fun i _ => h i
    rw [Set.indicator_of_mem hm]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_mem (h i)]
    rfl
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hm : (fun i => pt (ν i)) ∉ Set.univ.pi s := fun hm => hi (hm i (Set.mem_univ i))
    rw [Set.indicator_of_notMem hm]
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Measure.dirac_apply' _ (hs i), Set.indicator_of_notMem hi]

theorem integral_pi_atomic {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (w : β → ℝ≥0∞) (hw : ∀ b, w b ≠ ⊤) (pt : β → ℝ) (g : (ι → ℝ) → ℝ) :
    (∫ x, g x ∂Measure.pi (fun _ : ι => ∑ b, w b • Measure.dirac (pt b))) =
      ∑ ν : ι → β, (∏ i, (w (ν i)).toReal) * g (fun i => pt (ν i)) := by
  rw [pi_atomic_eq w hw pt, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ν _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_prod, smul_eq_mul]
  · intro ν _
    exact (integrable_dirac enorm_lt_top).smul_measure
      (ENNReal.prod_lt_top fun i _ => (hw _).lt_top).ne

theorem covarianceMeasure_eq_sum (S : ℝ → ℝ) (L : ℝ) (N : ℕ) :
    covarianceMeasure S L N = ∑ b : Modes N,
      ENNReal.ofReal (1 / (L * S (physicalFrequency L b))) •
        Measure.dirac (physicalFrequency L b) := by
  unfold covarianceMeasure
  exact (Finset.sum_coe_sort _ _).symm

/-- The literal finite atomic covariance product integral. -/
theorem integral_pi_covarianceMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    (g : (ι → ℝ) → ℝ) :
    (∫ x, g x ∂Measure.pi (fun _ : ι => covarianceMeasure S L N)) =
      ∑ ν : ι → Modes N, (∏ i, 1 / (L * S (physicalFrequency L (ν i)))) *
        g (fun i => physicalFrequency L (ν i)) := by
  rw [covarianceMeasure_eq_sum, integral_pi_atomic _ (fun _ => ENNReal.ofReal_ne_top)]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have := hS (ν i) (ν i).property
  rw [ENNReal.toReal_ofReal (by positivity)]

/-! ### Expectation of one returning word -/

open Classical in
/-- J4/J5: the normalized expectation of one returning integrated Jacobi word is the
sum over matchings of the literal `contribution` integrals. -/
theorem expect_wordIntegral_toWord (S : ℝ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hS : ∀ n ∈ NlsGge.Pilot.symmetricModes N, 0 < S (physicalFrequency L n))
    {n k : ℕ} {p : Fin (2 * k) → Bool} (hp : p ∈ paths k)
    {v : Fin (2 * n) → Option (Fin (2 * k))} (hv : v ∈ DerivativePlacement.words n k) :
    (L : ℂ)⁻¹ * (∫ z, (∫ x in (0 : ℝ)..L, conj (fourierPartial L N z x) *
        action (fourierPartial L N z) (2 * n) (toWord p v)
          (zeroBasedSeed (fourierPartial L N z)) 0 x) ∂fourierCoordinateLaw S L) =
      ((∑ f : {i // ¬ barJ p i} ≃ {i // barJ p i}, contribution S L N n k p f v : ℝ) : ℂ) := by
  simp_rw [wordIntegral_toWord_eq L N _ p v hv]
  rw [integral_finsetSum _ fun μ _ => (integrable_prod_physCoef S L N p μ).mul_const _]
  simp_rw [integral_mul_const, expect_prod_physCoef hp S L hL N hS, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Fintype.prod_ite_zero, ite_mul, zero_mul]
  have hc (f : {i // ¬ barJ p i} ≃ {i // barJ p i}) := sum_constraint_eq (σ := Fin (2 * k + 2))
    (β := Modes N) (R := ℂ) (barJ p) f (fun μ =>
      (∏ i : {i // ¬ barJ p i}, (((1 / (L * S (physicalFrequency L (μ i.val)))) : ℝ) : ℂ)) *
        wordKernel L p v (fun i => (μ i : ℤ)))
  simp_rw [hc, wordKernel_extend hp L N _ _ v hv]
  rw [Finset.mul_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold contribution
  rw [integral_pi_covarianceMeasure S L hL N hS, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have hex (i : {i // ¬ barJ p i}) : (extendAlong (bar := barJ p) f ν i.val) = ν i := by
    simp [extendAlong, i.property]
  simp_rw [hex]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  exact mul_comm _ _

end JacobiWick
end NlsGge.Signed.Periodic
