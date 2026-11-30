import NlsGge.InfiniteVolume.Nls.PathSpacesTopology
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The deterministic fundamental-theorem rectangle estimate of proof:NS-09,
eq:D02-rectangle-sup. All real integrals below have compact, continuous
integrands. These lemmas impose no equation, periodicity, or probabilistic
moment estimate on their smooth functions.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Nls

/-- Displacement inside an interval is bounded by the integral of the speed
on that whole interval. Compact integrability precedes the FTC identity. -/
theorem norm_sub_le_interval_integral_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f D : ℝ → E) (hD : Continuous D) (hd : ∀ x, HasDerivAt f (D x) x)
    (a b x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    ‖f x - f y‖ ≤ ∫ s in a..b, ‖D s‖ := by
  have hforward (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hyx : y ≤ x) : ‖f x - f y‖ ≤ ∫ s in a..b, ‖D s‖ := by
    have hInt : IntervalIntegrable D volume y x := hD.intervalIntegrable y x
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) hInt]
    exact (intervalIntegral.norm_integral_le_integral_norm hyx).trans
      (intervalIntegral.integral_mono_interval hy.1 hyx hx.2
        (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hD.norm.intervalIntegrable a b))
  rcases le_total y x with h | h
  · exact hforward x y hx hy h
  · rw [norm_sub_rev]
    exact hforward y x hy hx h

/-- The source one-dimensional inequality, pointwise on the closed interval.
The strictly positive length is the only denominator hypothesis. -/
theorem norm_le_interval_average_add_integral_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f D : ℝ → E) (hD : Continuous D) (hd : ∀ x, HasDerivAt f (D x) x)
    (a b : ℝ) (hab : a < b) (x : ℝ) (hx : x ∈ Icc a b) :
    ‖f x‖ ≤ (b - a)⁻¹ * (∫ y in a..b, ‖f y‖) + ∫ y in a..b, ‖D y‖ := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hpoint (y : ℝ) (hy : y ∈ Icc a b) :
      ‖f x‖ ≤ ‖f y‖ + ∫ s in a..b, ‖D s‖ := by
    calc ‖f x‖ = ‖f y + (f x - f y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖f y‖ + ‖f x - f y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right
        (norm_sub_le_interval_integral_derivative f D hD hd a b x y hx hy) _
  have hInt := intervalIntegral.integral_mono_on hab.le
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => ‖f x‖) volume a b)
    ((hf.norm.intervalIntegrable a b).add intervalIntegrable_const) hpoint
  rw [intervalIntegral.integral_const,
    intervalIntegral.integral_add (hf.norm.intervalIntegrable a b) intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul] at hInt
  have hlen : 0 < b - a := sub_pos.mpr hab
  calc
    ‖f x‖ = (b - a)⁻¹ * ((b - a) * ‖f x‖) := by
      rw [← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul]
    _ ≤ (b - a)⁻¹ * ((∫ y in a..b, ‖f y‖) +
        (b - a) * ∫ y in a..b, ‖D y‖) :=
      mul_le_mul_of_nonneg_left hInt (inv_nonneg.mpr hlen.le)
    _ = _ := by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hlen.ne', one_mul]

/-- Applying the one-dimensional bound in time and then in space gives
the four actual rectangle integrals, with their exact length factors.
Dtx is the spatial derivative of Dt; no commutation identity is assumed. -/
theorem norm_le_rectangle_integrals
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h Dx Dt Dtx : ℝ × ℝ → E)
    (hc : Continuous h) (hxc : Continuous Dx) (htc : Continuous Dt) (htxc : Continuous Dtx)
    (hx : ∀ t x, HasDerivAt (fun y => h (t, y)) (Dx (t, x)) x)
    (ht : ∀ t x, HasDerivAt (fun s => h (s, x)) (Dt (t, x)) t)
    (htx : ∀ t x, HasDerivAt (fun y => Dt (t, y)) (Dtx (t, x)) x)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d)
    (t x : ℝ) (htmem : t ∈ Icc a b) (hxmem : x ∈ Icc c d) :
    ‖h (t, x)‖ ≤
      (b - a)⁻¹ * ((d - c)⁻¹ * (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖) +
        ∫ s in a..b, ∫ y in c..d, ‖Dx (s, y)‖) +
      ((d - c)⁻¹ * (∫ s in a..b, ∫ y in c..d, ‖Dt (s, y)‖) +
        ∫ s in a..b, ∫ y in c..d, ‖Dtx (s, y)‖) := by
  have hi (F : ℝ × ℝ → E) (hF : Continuous F) :
      Continuous (fun s => ∫ y in c..d, ‖F (s, y)‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hF.norm c d
  have hbound (F G : ℝ × ℝ → E) (hF : Continuous F) (hG : Continuous G)
      (hd : ∀ s y, HasDerivAt (fun z => F (s, z)) (G (s, y)) y) :
      (∫ s in a..b, ‖F (s, x)‖) ≤
        (d - c)⁻¹ * (∫ s in a..b, ∫ y in c..d, ‖F (s, y)‖) +
          ∫ s in a..b, ∫ y in c..d, ‖G (s, y)‖ := by
    have hI := intervalIntegral.integral_mono_on (μ := volume) hab.le
      ((hF.comp (continuous_id.prodMk continuous_const)).norm.intervalIntegrable a b)
      ((((hi F hF).const_mul (d - c)⁻¹).add (hi G hG)).intervalIntegrable a b)
      (fun s _ => norm_le_interval_average_add_integral_derivative
        (fun y => F (s, y)) (fun y => G (s, y))
        (hG.comp (continuous_const.prodMk continuous_id)) (hd s) c d hcd x hxmem)
    change (∫ s in a..b, ‖F (s, x)‖) ≤
      ∫ s in a..b, (d - c)⁻¹ * (∫ y in c..d, ‖F (s, y)‖) +
        ∫ y in c..d, ‖G (s, y)‖ at hI
    rw [intervalIntegral.integral_add
      (((hi F hF).const_mul (d - c)⁻¹).intervalIntegrable a b)
      ((hi G hG).intervalIntegrable a b), intervalIntegral.integral_const_mul] at hI
    exact hI
  calc ‖h (t, x)‖ ≤ (b - a)⁻¹ * (∫ s in a..b, ‖h (s, x)‖) +
        ∫ s in a..b, ‖Dt (s, x)‖ :=
      norm_le_interval_average_add_integral_derivative (fun s => h (s, x))
        (fun s => Dt (s, x)) (htc.comp (continuous_id.prodMk continuous_const))
        (fun s => ht s x) a b hab t htmem
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hbound h Dx hc hxc hx)
      (inv_nonneg.mpr (sub_nonneg.mpr hab.le))) (hbound Dt Dtx htc htxc htx)

/-- The compact supremum version for every smooth vector-valued function.
The four terms are h, its spatial derivative, its time derivative, and
the spatial derivative of its time derivative, all on the original rectangle. -/
theorem smooth_rectangle_sup_norm_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ℝ × ℝ → E) (hc : ContDiff ℝ ∞ h)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    let Dx := fun z => fderiv ℝ h z (0, 1)
    let Dt := fun z => fderiv ℝ h z (1, 0)
    let Dtx := fun z => fderiv ℝ Dt z (0, 1)
    ‖(⟨h, hc.continuous⟩ : C(ℝ × ℝ, E)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (a, c) (b, d), ℝ × ℝ))‖ ≤
      (b - a)⁻¹ * ((d - c)⁻¹ * (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖) +
        ∫ s in a..b, ∫ y in c..d, ‖Dx (s, y)‖) +
      ((d - c)⁻¹ * (∫ s in a..b, ∫ y in c..d, ‖Dt (s, y)‖) +
        ∫ s in a..b, ∫ y in c..d, ‖Dtx (s, y)‖) := by
  dsimp only
  let Dx := fun z => fderiv ℝ h z (0, 1)
  let Dt := fun z => fderiv ℝ h z (1, 0)
  let Dtx := fun z => fderiv ℝ Dt z (0, 1)
  have hxc : ContDiff ℝ ∞ Dx :=
    (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have htc : ContDiff ℝ ∞ Dt :=
    (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have htxc : ContDiff ℝ ∞ Dtx :=
    (htc.fderiv_right (by simp)).clm_apply contDiff_const
  have hx (t x : ℝ) : HasDerivAt (fun y => h (t, y)) (Dx (t, x)) x :=
    (hc.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have ht (t x : ℝ) : HasDerivAt (fun s => h (s, x)) (Dt (t, x)) t :=
    (hc.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have htx (t x : ℝ) : HasDerivAt (fun y => Dt (t, y)) (Dtx (t, x)) x :=
    (htc.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have hbnd := norm_le_rectangle_integrals h Dx Dt Dtx hc.continuous
    hxc.continuous htc.continuous htxc.continuous hx ht htx a b c d hab hcd
  have : Nonempty (Icc (a, c) (b, d)) :=
    ⟨⟨(a, c), ⟨le_rfl, ⟨hab.le, hcd.le⟩⟩⟩⟩
  apply (ContinuousMap.norm_le_of_nonempty _).mpr
  intro z
  exact hbnd z.val.1 z.val.2 ⟨z.property.1.1, z.property.2.1⟩
    ⟨z.property.1.2, z.property.2.2⟩

/-- Every admitted coordinate mixed derivative is smooth. In particular the
preceding rectangle-sup inequality applies at every derivative order. -/
theorem contDiff_mixedPartial (u : NlsGge.InfiniteVolume.SmoothNlsPath)
    (α : NlsGge.InfiniteVolume.SmoothNlsPath.JetIndex) :
    ContDiff ℝ ∞ (u.mixedPartial α) := by
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin α.1 => ℝ × ℝ) ℂ
    (fun i => NlsGge.InfiniteVolume.SmoothNlsPath.coordinateDirection (α.2 i))).contDiff.comp
      (u.contDiff.iteratedFDeriv_right (by simp))

/-- Cauchy--Schwarz on a finite interval, in squared form. The proof
integrates the nonnegative square about the mean; every integral is compact
and continuous before any expansion is used. -/
theorem interval_integral_sq_le_length_mul
    (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a < b) :
    (∫ y in a..b, f y) ^ 2 ≤ (b - a) * ∫ y in a..b, f y ^ 2 := by
  let A := ∫ y in a..b, f y
  let c := A / (b - a)
  have hn : 0 ≤ ∫ y in a..b, (f y - c) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall hab.le (fun _ => sq_nonneg _)
  have he : (∫ y in a..b, (f y - c) ^ 2) =
      (∫ y in a..b, f y ^ 2) - A ^ 2 / (b - a) := by
    have hfun : (fun y => (f y - c) ^ 2) =
        fun y => f y ^ 2 - (2 * c) * f y + c ^ 2 := by funext y; ring
    rw [hfun, intervalIntegral.integral_add
      (f := fun y => f y ^ 2 - (2 * c) * f y) (g := fun _ => c ^ 2)
      (((hf.pow 2).sub (hf.const_mul (2 * c))).intervalIntegrable a b)
      intervalIntegrable_const,
      intervalIntegral.integral_sub (f := fun y => f y ^ 2)
        (g := fun y => (2 * c) * f y) ((hf.pow 2).intervalIntegrable a b)
        ((hf.const_mul (2 * c)).intervalIntegrable a b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [c, A]
    field_simp
    ring
  rw [he] at hn
  have h := (div_le_iff₀ (sub_pos.mpr hab)).mp (sub_nonneg.mp hn)
  simpa only [A, mul_comm (b - a)] using h

/-- Squared rectangle integrals are bounded by area times the integral
of the square. This is the two successive Cauchy--Schwarz steps of NS-09. -/
theorem rectangle_integral_norm_sq_le
    {E : Type*} [NormedAddCommGroup E]
    (h : ℝ × ℝ → E) (hc : Continuous h)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖) ^ 2 ≤
      ((b - a) * (d - c)) * ∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖ ^ 2 := by
  have hi : Continuous (fun s => ∫ y in c..d, ‖h (s, y)‖) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc.norm c d
  have hi2 : Continuous (fun s => ∫ y in c..d, ‖h (s, y)‖ ^ 2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (hc.norm.pow 2) c d
  have hbound := intervalIntegral.integral_mono_on (μ := volume) hab.le
    ((hi.pow 2).intervalIntegrable a b) ((hi2.const_mul (d - c)).intervalIntegrable a b)
    (fun s _ => interval_integral_sq_le_length_mul (fun y => ‖h (s, y)‖)
      (hc.comp (continuous_const.prodMk continuous_id)).norm c d hcd)
  rw [intervalIntegral.integral_const_mul] at hbound
  calc
    _ ≤ (b - a) * ∫ s in a..b, (∫ y in c..d, ‖h (s, y)‖) ^ 2 :=
      interval_integral_sq_le_length_mul _ hi a b hab
    _ ≤ (b - a) * ((d - c) * ∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (sub_nonneg.mpr hab.le)
    _ = _ := by ring

/-- The rectangle-sup second-moment estimate used for compact containment.
The constant is explicit and depends only on the two positive side lengths. -/
theorem smooth_rectangle_sup_norm_sq_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : ℝ × ℝ → E) (hc : ContDiff ℝ ∞ h)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    let Dx := fun z => fderiv ℝ h z (0, 1)
    let Dt := fun z => fderiv ℝ h z (1, 0)
    let Dtx := fun z => fderiv ℝ Dt z (0, 1)
    ‖(⟨h, hc.continuous⟩ : C(ℝ × ℝ, E)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (a, c) (b, d), ℝ × ℝ))‖ ^ 2 ≤
      4 * ((b - a) * (d - c)) *
        (((b - a)⁻¹ * (d - c)⁻¹) ^ 2 *
            (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖ ^ 2) +
          ((b - a)⁻¹) ^ 2 * (∫ s in a..b, ∫ y in c..d, ‖Dx (s, y)‖ ^ 2) +
          ((d - c)⁻¹) ^ 2 * (∫ s in a..b, ∫ y in c..d, ‖Dt (s, y)‖ ^ 2) +
          (∫ s in a..b, ∫ y in c..d, ‖Dtx (s, y)‖ ^ 2)) := by
  dsimp only
  let Dx := fun z => fderiv ℝ h z (0, 1)
  let Dt := fun z => fderiv ℝ h z (1, 0)
  let Dtx := fun z => fderiv ℝ Dt z (0, 1)
  have hxc : ContDiff ℝ ∞ Dx := (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have htc : ContDiff ℝ ∞ Dt := (hc.fderiv_right (by simp)).clm_apply contDiff_const
  have htxc : ContDiff ℝ ∞ Dtx := (htc.fderiv_right (by simp)).clm_apply contDiff_const
  let A := (b - a)⁻¹ * (d - c)⁻¹
  let B := (b - a)⁻¹
  let C := (d - c)⁻¹
  let H := ∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖
  let X := ∫ s in a..b, ∫ y in c..d, ‖Dx (s, y)‖
  let T := ∫ s in a..b, ∫ y in c..d, ‖Dt (s, y)‖
  let TX := ∫ s in a..b, ∫ y in c..d, ‖Dtx (s, y)‖
  have hbound : ‖(⟨h, hc.continuous⟩ : C(ℝ × ℝ, E)).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (a, c) (b, d), ℝ × ℝ))‖ ≤
      A * H + B * X + C * T + TX := by
    have hbnd := smooth_rectangle_sup_norm_le h hc a b c d hab hcd
    dsimp only at hbnd
    convert hbnd using 1
    dsimp only [A, B, C, H, X, T, TX, Dx, Dt, Dtx]
    ring
  have hfour : (A * H + B * X + C * T + TX) ^ 2 ≤
      4 * ((A * H) ^ 2 + (B * X) ^ 2 + (C * T) ^ 2 + TX ^ 2) := by
    nlinarith only [sq_nonneg (A * H - B * X), sq_nonneg (A * H - C * T),
      sq_nonneg (A * H - TX), sq_nonneg (B * X - C * T),
      sq_nonneg (B * X - TX), sq_nonneg (C * T - TX)]
  have hH := mul_le_mul_of_nonneg_left (rectangle_integral_norm_sq_le h hc.continuous a b c d hab hcd)
    (sq_nonneg A)
  have hX := mul_le_mul_of_nonneg_left (rectangle_integral_norm_sq_le Dx hxc.continuous a b c d hab hcd)
    (sq_nonneg B)
  have hT := mul_le_mul_of_nonneg_left (rectangle_integral_norm_sq_le Dt htc.continuous a b c d hab hcd)
    (sq_nonneg C)
  have hTX := rectangle_integral_norm_sq_le Dtx htxc.continuous a b c d hab hcd
  have hsum := add_le_add (add_le_add (add_le_add hH hX) hT) hTX
  calc
    _ ≤ (A * H + B * X + C * T + TX) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hbound 2
    _ ≤ 4 * ((A * H) ^ 2 + (B * X) ^ 2 + (C * T) ^ 2 + TX ^ 2) := hfour
    _ ≤ _ := by
      have hsum' := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 4)
      convert hsum' using 1 <;> dsimp only [A, B, C] <;> ring

/-- The preceding L² rectangle estimate applies to every actual mixed
derivative, including the order-zero coordinate. No PDE premise is needed. -/
theorem mixedPartial_rectangle_sup_norm_sq_le
    (u : NlsGge.InfiniteVolume.SmoothNlsPath)
    (α : NlsGge.InfiniteVolume.SmoothNlsPath.JetIndex)
    (a b c d : ℝ) (hab : a < b) (hcd : c < d) :
    let h := u.mixedPartial α
    let Dx := fun z => fderiv ℝ h z (0, 1)
    let Dt := fun z => fderiv ℝ h z (1, 0)
    let Dtx := fun z => fderiv ℝ Dt z (0, 1)
    ‖(u.jet α).comp
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Icc (a, c) (b, d), ℝ × ℝ))‖ ^ 2 ≤
      4 * ((b - a) * (d - c)) *
        (((b - a)⁻¹ * (d - c)⁻¹) ^ 2 *
            (∫ s in a..b, ∫ y in c..d, ‖h (s, y)‖ ^ 2) +
          ((b - a)⁻¹) ^ 2 * (∫ s in a..b, ∫ y in c..d, ‖Dx (s, y)‖ ^ 2) +
          ((d - c)⁻¹) ^ 2 * (∫ s in a..b, ∫ y in c..d, ‖Dt (s, y)‖ ^ 2) +
          (∫ s in a..b, ∫ y in c..d, ‖Dtx (s, y)‖ ^ 2)) :=
  smooth_rectangle_sup_norm_sq_le (u.mixedPartial α) (contDiff_mixedPartial u α) a b c d hab hcd

end NlsGge.InfiniteVolume.Nls
