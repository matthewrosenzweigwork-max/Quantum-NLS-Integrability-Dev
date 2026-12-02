import LiebLiniger.FixedPeriod.Quantum.OrderedScalarIntegrals
import LiebLiniger.FixedPeriod.Quantum.GenericOffDiagonalDyson

/-! Ordered-product realization of genuine even off-diagonal Dyson iterates.
The two scalar entries are actual L¹ functions. The lower endpoint is handled
by explicit translation, retaining arbitrary source centered intervals. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace LiebLiniger.FixedPeriod.Quantum
open NlsGge.SpectralFoundations

/-- Source alternating chronological factors: a at the first switch, b next. -/
def orderedAlternatingIntegral (μ : Measure ℝ) (a b : ℝ → ℂ) (n : ℕ) (t : ℝ) : ℂ :=
  orderedScalarIntegral μ n (fun i s => if Even i.val then a s else b s) t

/-- The fixed source interval measure can be truncated at an interior endpoint
without introducing endpoint masses into the interval integral. -/
theorem integral_truncated_closed_interval (a b t : ℝ) (hat : a ≤ t) (htb : t ≤ b)
    (f : ℝ → ℂ) :
    (∫ s, (if s < t then f s else 0) ∂volume.restrict (Icc a b)) = ∫ s in a..t, f s := by
  classical
  change (∫ s, (Iio t).indicator f s ∂volume.restrict (Icc a b)) = _
  rw [integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio]
  have he : Iio t ∩ Icc a b = Ico a t := by
    ext x
    constructor
    · rintro ⟨hxt, hax, hxb⟩
      exact ⟨hax, hxt⟩
    · rintro ⟨hax, hxt⟩
      exact ⟨hxt, hax, hxt.le.trans htb⟩
  rw [he, integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le hat]

theorem orderedAlternatingIntegral_zero (μ : Measure ℝ) (a b : ℝ → ℂ) (t : ℝ) :
    orderedAlternatingIntegral μ a b 0 t = 1 := by
  simp [orderedAlternatingIntegral, orderedScalarIntegral, orderedScalarIntegrand,
    orderedScalarCut, StrictMono, measureReal_def, Measure.pi_empty_univ]

/-- Actual last-switch recurrence of the source ordered integral. -/
theorem orderedAlternatingIntegral_succ_interval (a b : ℝ → ℂ) (α β : ℝ)
    (ha : Integrable a (volume.restrict (Icc α β)))
    (hb : Integrable b (volume.restrict (Icc α β))) (n : ℕ)
    (t : ℝ) (ht : t ∈ Icc α β) :
    orderedAlternatingIntegral (volume.restrict (Icc α β)) a b (n+1) t =
      ∫ s in α..t, (if Even n then a s else b s) *
        orderedAlternatingIntegral (volume.restrict (Icc α β)) a b n s := by
  classical
  unfold orderedAlternatingIntegral
  rw [orderedScalarIntegral_succ _ n _ (fun i => by
    by_cases hi : Even i.val
    · simpa only [hi, ↓reduceIte] using ha
    · simpa only [hi, ↓reduceIte] using hb)]
  simpa only [Fin.val_last, Fin.val_castSucc] using
    integral_truncated_closed_interval α β t ht.1 ht.2
      (fun s => (if Even n then a s else b s) *
        orderedScalarIntegral (volume.restrict (Icc α β)) n
          (fun i v => if Even i.val then a v else b v) s)

/-- Two chronological source switches, with no product-integral premise. -/
theorem orderedAlternatingIntegral_pair_interval (a b : ℝ → ℂ) (α β : ℝ)
    (ha : Integrable a (volume.restrict (Icc α β)))
    (hb : Integrable b (volume.restrict (Icc α β))) (r : ℕ)
    (t : ℝ) (ht : t ∈ Icc α β) :
    orderedAlternatingIntegral (volume.restrict (Icc α β)) a b (2*r+2) t =
      ∫ s in α..t, b s * (∫ v in α..s, a v *
        orderedAlternatingIntegral (volume.restrict (Icc α β)) a b (2*r) v) := by
  have he : Even (2*r) := ⟨r, by omega⟩
  have ho : ¬Even (2*r+1) := by rintro ⟨k, hk⟩; omega
  rw [show 2*r+2 = (2*r+1)+1 by omega,
    orderedAlternatingIntegral_succ_interval a b α β ha hb _ t ht]
  simp only [ho, ↓reduceIte]
  apply intervalIntegral.integral_congr_Ioo_of_le ht.1
  intro s hs
  dsimp only
  rw [show 2*r+1 = (2*r)+1 by omega,
    orderedAlternatingIntegral_succ_interval a b α β ha hb _ s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  simp only [he, ↓reduceIte]

/-- Literal off-diagonal source coefficient, based at its actual lower endpoint. -/
def scalarOffDiagonalCoefficient (a b : ℝ → ℂ) (α : ℝ) (t : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ := !![0, b (t + α); a (t + α), 0]

theorem integral_zero_lower_shift (f : ℝ → ℂ) (α t : ℝ) :
    (∫ s in (0 : ℝ)..(t-α), f s) = ∫ x in α..t, f (x-α) := by
  have h := intervalIntegral.integral_comp_add_right f (-α) (a := α) (b := t)
  simpa only [add_neg_cancel, ← sub_eq_add_neg] using h.symm

/-- The genuine two-step Dyson recurrence in literal source coordinates. -/
theorem scalarOffDiagonalDyson_pair_centered (a b : ℝ → ℂ) (α : ℝ)
    (r : ℕ) (t : ℝ) :
    genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r+2) (t-α) 0 0 =
      ∫ s in α..t, b s * (∫ v in α..s, a v *
        genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r) (v-α) 0 0) := by
  have h := (genericOffDiagonalDyson_pair_recurrence32
    (scalarOffDiagonalCoefficient a b α)
    (fun s => by simp [scalarOffDiagonalCoefficient]) r (t-α)).1
  rw [h, integral_zero_lower_shift]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  have hsα : s - α + α = s := by ring
  change b (s-α+α) * _ = b s * _
  rw [hsα]
  apply congrArg (fun z : ℂ => b s * z)
  rw [integral_zero_lower_shift]
  apply intervalIntegral.integral_congr
  intro v hv
  dsimp only
  have hvα : v - α + α = v := by ring
  change a (v-α+α) * _ = a v * _
  rw [hvα]

/-- Every even actual Dyson diagonal entry is the literal ordered product
integral. The actual L¹ entries are the only analytic premises; Fubini was
proved separately from their genuine product integrability. -/
theorem scalarOffDiagonalDyson_even_eq_orderedIntegral (a b : ℝ → ℂ) (α β : ℝ)
    (ha : Integrable a (volume.restrict (Icc α β)))
    (hb : Integrable b (volume.restrict (Icc α β))) (r : ℕ) :
    ∀ t ∈ Icc α β,
      genericRoughMatrixDysonTerm32 (scalarOffDiagonalCoefficient a b α) (2*r) (t-α) 0 0 =
        orderedAlternatingIntegral (volume.restrict (Icc α β)) a b (2*r) t := by
  induction r with
  | zero =>
      intro t ht
      simp only [mul_zero, genericRoughMatrixDysonTerm32, orderedAlternatingIntegral_zero]
      rfl
  | succ r ih =>
      intro t ht
      rw [show 2*(r+1) = 2*r+2 by omega,
        scalarOffDiagonalDyson_pair_centered,
        orderedAlternatingIntegral_pair_interval a b α β ha hb r t ht]
      apply intervalIntegral.integral_congr_Ioo_of_le ht.1
      intro s hs
      dsimp only
      apply congrArg (fun z : ℂ => b s * z)
      apply intervalIntegral.integral_congr_Ioo_of_le hs.1.le
      intro v hv
      dsimp only
      rw [ih v ⟨hv.1.le, hv.2.le.trans (hs.2.le.trans ht.2)⟩]

end LiebLiniger.FixedPeriod.Quantum
