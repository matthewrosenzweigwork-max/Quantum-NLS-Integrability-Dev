import NlsGge.Hierarchy.Positive.Definitions

/-!
# Homogeneous periodic interpolation


`thm:IN-PERIODIC-INTERPOLATION` and its proof. The proof establishes finite
norms on the period cell, uses periodic integration by parts and Hölder,
and exponentiates the corrected discrete logarithmic chord inequality.
-/

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

namespace NlsGge.Hierarchy.Positive

/-- Smooth derivatives have finite Lp norm on a finite period cell, for every
extended exponent. This does not require periodicity. -/
theorem memLp_iteratedDeriv_periodCell (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (m : ℕ) (L : ℝ) (p : ℝ≥0∞) :
    MemLp (iteratedDeriv m u) p (volume.restrict (Set.Ioc 0 L)) := by
  have hcont : Continuous (iteratedDeriv m u) :=
    hu.continuous_iteratedDeriv m (by exact_mod_cast le_top)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x ⟨le_of_lt hx.1, hx.2⟩

/-- A finite real sequence with nonnegative second differences lies below
the chord between its endpoints; multiplication by n avoids division. -/
theorem discrete_midpoint_chord (b : ℕ → ℝ) (n : ℕ)
    (hmid : ∀ i : ℕ, 1 ≤ i → i < n →
      2 * b i ≤ b (i - 1) + b (i + 1))
    (k : ℕ) (hk : k ≤ n) :
    (n : ℝ) * b k ≤ ((n : ℝ) - (k : ℝ)) * b 0 + (k : ℝ) * b n := by
  induction n generalizing k with
  | zero =>
      have hk0 : k = 0 := by omega
      subst k
      simp only [Nat.cast_zero, zero_mul, sub_zero, add_zero, le_refl]
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        have hk01 : k = 0 ∨ k = 1 := by omega
        rcases hk01 with rfl | rfl <;> norm_num
      have hn1 : 1 ≤ n := by omega
      have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hm : ∀ i : ℕ, 1 ≤ i → i < n →
          2 * b i ≤ b (i - 1) + b (i + 1) :=
        fun i hi hin => hmid i hi (by omega)
      have hprev := ih hm (n - 1) (Nat.sub_le n 1)
      have hrec := hmid n hn1 (Nat.lt_succ_self n)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [hcast] at hprev
      have hlast : ((n : ℝ) + 1) * b n ≤ b 0 + (n : ℝ) * b (n + 1) := by
        nlinarith only [hprev, hrec, hnR]
      by_cases hkn : k = n + 1
      · subst k
        simp only [sub_self, zero_mul, zero_add, le_refl]
      have hk' : k ≤ n := by omega
      have hinner := ih hm k hk'
      have hkR : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      rw [Nat.cast_succ]
      nlinarith only [hinner, hlast, hnR, hkR,
        mul_nonneg hkR (sub_nonneg.mpr hlast)]

/-- Differentiation preserves a real period, including for totalized derivatives. -/
theorem periodic_deriv {u : ℝ → ℂ} {L : ℝ} (hperiod : Function.Periodic u L) :
    Function.Periodic (deriv u) L := by
  have heq : (fun x => u (x + L)) = u := funext hperiod
  intro x
  calc
    deriv u (x + L) = deriv (fun y => u (y + L)) x :=
      (deriv_comp_add_const u L x).symm
    _ = deriv u x := congrFun (congrArg deriv heq) x

/-- Every iterated derivative has the same period. -/
theorem periodic_iteratedDeriv {u : ℝ → ℂ} {L : ℝ}
    (hperiod : Function.Periodic u L) (m : ℕ) :
    Function.Periodic (iteratedDeriv m u) L := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hperiod
  | succ m ih =>
      rw [iteratedDeriv_succ]
      exact periodic_deriv ih

/-- Logarithmic form of the source's finite log-convex argument. This is a
numerical lemma; the analytic neighboring-norm estimate is a separate step. -/
theorem log_le_of_neighbor_bound (a : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (C : ℝ) (hC : 0 < C)
    (ha : ∀ i : ℕ, i ≤ j → 0 < a i)
    (hrec : ∀ i : ℕ, 1 ≤ i → i < j → a i ^ 2 ≤ C * a (i - 1) * a (i + 1))
    (k : ℕ) (hk : k ≤ j) :
    Real.log (a k) ≤ (k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2 * Real.log C +
      (1 - (k : ℝ) / (j : ℝ)) * Real.log (a 0) +
      ((k : ℝ) / (j : ℝ)) * Real.log (a j) := by
  let b : ℕ → ℝ := fun i => Real.log (a i) -
    (i : ℝ) * ((j : ℝ) - (i : ℝ)) / 2 * Real.log C
  have hmid : ∀ i : ℕ, 1 ≤ i → i < j →
      2 * b i ≤ b (i - 1) + b (i + 1) := by
    intro i hi hij
    have hi0 := ha i (Nat.le_of_lt hij)
    have him := ha (i - 1) (by omega)
    have hip := ha (i + 1) (by omega)
    have hlog := Real.log_le_log (pow_pos hi0 2) (hrec i hi hij)
    rw [Real.log_pow, Real.log_mul (mul_ne_zero hC.ne' him.ne') hip.ne',
      Real.log_mul hC.ne' him.ne'] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
      rw [Nat.cast_sub hi, Nat.cast_one]
    dsimp only [b]
    rw [hcast, Nat.cast_add, Nat.cast_one]
    nlinarith only [hlog]
  have hchord := discrete_midpoint_chord b j hmid k hk
  dsimp only [b] at hchord
  simp only [Nat.cast_zero, sub_zero, zero_mul, sub_self, mul_zero, sub_zero, zero_div] at hchord
  have hjR : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  apply (mul_le_mul_iff_right₀ hjR).mp
  have heq :
      (j : ℝ) * ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2 * Real.log C +
        (1 - (k : ℝ) / (j : ℝ)) * Real.log (a 0) +
        ((k : ℝ) / (j : ℝ)) * Real.log (a j)) =
      (j : ℝ) * ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2 * Real.log C) +
        ((j : ℝ) - (k : ℝ)) * Real.log (a 0) + (k : ℝ) * Real.log (a j) := by
    field_simp
  rw [heq]
  nlinarith only [hchord]

/-- Exponentiating the finite logarithmic chord yields exactly the source
constant. Positivity is used only in this numerical lemma. -/
theorem le_of_positive_neighbor_bound (a : ℕ → ℝ) (j : ℕ) (hj : 1 ≤ j)
    (C : ℝ) (hC : 0 < C)
    (ha : ∀ i : ℕ, i ≤ j → 0 < a i)
    (hrec : ∀ i : ℕ, 1 ≤ i → i < j → a i ^ 2 ≤ C * a (i - 1) * a (i + 1))
    (k : ℕ) (hk : k ≤ j) :
    a k ≤ C ^ ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2) *
      a 0 ^ (1 - (k : ℝ) / (j : ℝ)) * a j ^ ((k : ℝ) / (j : ℝ)) := by
  have hlog := log_le_of_neighbor_bound a j hj C hC ha hrec k hk
  rw [Real.rpow_def_of_pos hC,
    Real.rpow_def_of_pos (ha 0 (Nat.zero_le j)),
    Real.rpow_def_of_pos (ha j le_rfl), ← Real.exp_add, ← Real.exp_add]
  rw [← Real.exp_log (ha k hk)]
  apply Real.exp_le_exp.mpr
  nlinarith only [hlog]

/-- The two endpoint normalizations in periodic interpolation are identities,
including zero norms. No real power with exponent zero is used. -/
theorem interpolation_endpoint_norms (j : ℕ) (u : ℝ → ℂ) (μ : Measure ℝ) :
    let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let N : ℕ → ℝ := fun m =>
      (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
    N 0 = (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal ∧
    N j = (eLpNorm (iteratedDeriv j u) 2 μ).toReal := by
  have hp0 : 2 * ((j : ℝ) + 1) / ((0 : ℕ) + 1 : ℝ) = 2 * (j : ℝ) + 2 := by
    ring
  have hpj : 2 * ((j : ℝ) + 1) / ((j : ℝ) + 1) = 2 := by
    have hj : (j : ℝ) + 1 ≠ 0 := ne_of_gt (by positivity)
    field_simp
  dsimp only
  rw [hp0, hpj, iteratedDeriv_zero]
  norm_num

/-- The radial power map has derivative zero at the origin for every positive
power. This is the zero-value case needed in the complex integration by parts. -/
theorem hasFDerivAt_norm_rpow_smul_zero (s : ℝ) (hs : 0 < s) :
    HasFDerivAt (fun z : ℂ => ‖z‖ ^ s • z) (0 : ℂ →L[ℝ] ℂ) 0 := by
  apply HasFDerivAt.of_isLittleO
  simp only [norm_zero, smul_zero, sub_zero, zero_apply]
  apply Asymptotics.IsLittleO.of_norm_left
  rw [← Asymptotics.isLittleO_norm_right]
  simp_rw [norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  have hsmall : (fun z : ℂ => ‖z‖ ^ s) =o[𝓝 0] (fun _ => (1 : ℝ)) := by
    apply (Asymptotics.isLittleO_const_iff (by norm_num)).mpr
    have hc : ContinuousAt (fun z : ℂ => ‖z‖ ^ s) 0 :=
      continuousAt_id.norm.rpow_const (Or.inr hs.le)
    simpa only [norm_zero, Real.zero_rpow hs.ne'] using hc.tendsto
  simpa only [one_mul] using
    hsmall.mul_isBigO (Asymptotics.isBigO_refl (fun z : ℂ => ‖z‖) (𝓝 0))

/-- The radial power map is differentiable even when its scalar power is
less than one, because the vanishing vector factor regularizes the origin. -/
theorem differentiable_norm_rpow_smul (s : ℝ) (hs : 0 < s) :
    Differentiable ℝ (fun z : ℂ => ‖z‖ ^ s • z) := by
  intro z
  by_cases hz : z = 0
  · subst z
    exact (hasFDerivAt_norm_rpow_smul_zero s hs).differentiableAt
  have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) z :=
    differentiableAt_id.norm ℂ hz
  exact (hn.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz))).smul differentiableAt_id

/-- The derivative bound for the radial power map. Taking s=p−2 gives the
source constant p−1 in the periodic integration by parts. -/
theorem norm_fderiv_norm_rpow_smul_le (s : ℝ) (hs : 0 < s) (z : ℂ) :
    ‖fderiv ℝ (fun w : ℂ => ‖w‖ ^ s • w) z‖ ≤ (s + 1) * ‖z‖ ^ s := by
  by_cases hz : z = 0
  · subst z
    rw [(hasFDerivAt_norm_rpow_smul_zero s hs).fderiv]
    simp only [norm_zero, Real.zero_rpow hs.ne', mul_zero, le_refl]
  have hn : DifferentiableAt ℝ (fun z : ℂ => ‖z‖) z :=
    differentiableAt_id.norm ℂ hz
  have hd := (hn.hasFDerivAt.rpow_const (p := s) (Or.inl (norm_ne_zero_iff.mpr hz))).smul
    (hasFDerivAt_id z)
  have hdf : fderiv ℝ (fun w : ℂ => ‖w‖ ^ s • w) z =
      ‖z‖ ^ s • ContinuousLinearMap.id ℝ ℂ +
        ((s * ‖z‖ ^ (s - 1)) • fderiv ℝ (fun w : ℂ => ‖w‖) z).smulRight z :=
    hd.fderiv
  rw [hdf]
  calc
    ‖‖z‖ ^ s • ContinuousLinearMap.id ℝ ℂ +
        ((s * ‖z‖ ^ (s - 1)) • fderiv ℝ (fun w : ℂ => ‖w‖) z).smulRight z‖ ≤
        ‖‖z‖ ^ s • ContinuousLinearMap.id ℝ ℂ‖ +
          ‖((s * ‖z‖ ^ (s - 1)) • fderiv ℝ (fun w : ℂ => ‖w‖) z).smulRight z‖ :=
      norm_add_le _ _
    _ = ‖z‖ ^ s + s * ‖z‖ ^ (s - 1) * ‖z‖ := by
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (norm_nonneg z) s),
        abs_of_nonneg (mul_nonneg hs.le (Real.rpow_nonneg (norm_nonneg z) (s - 1))),
        ContinuousLinearMap.norm_smulRight_apply, ContinuousLinearMap.norm_id,
        norm_fderiv_norm hn, mul_one]
    _ = (s + 1) * ‖z‖ ^ s := by
      have hm : ‖z‖ ^ (s - 1) * ‖z‖ = ‖z‖ ^ s := by
        rw [← Real.rpow_add_one (norm_ne_zero_iff.mpr hz)]
        congr 1
        ring
      rw [mul_assoc, hm]
      ring

/-- Chain-rule form of the radial-map derivative estimate. -/
theorem norm_deriv_norm_rpow_smul_le (s : ℝ) (hs : 0 < s)
    (v : ℝ → ℂ) (hv : Differentiable ℝ v) (x : ℝ) :
    ‖deriv (fun y => ‖v y‖ ^ s • v y) x‖ ≤
      (s + 1) * ‖v x‖ ^ s * ‖deriv v x‖ := by
  have hd := differentiable_norm_rpow_smul s hs
  simp only [norm_deriv_eq_norm_fderiv]
  have heq : fderiv ℝ (fun y => ‖v y‖ ^ s • v y) x =
      (fderiv ℝ (fun z : ℂ => ‖z‖ ^ s • z) (v x)).comp (fderiv ℝ v x) :=
    fderiv_comp x (hd (v x)) (hv x)
  rw [heq]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_norm_rpow_smul_le s hs (v x))
      (norm_nonneg _))

/-- A positive interior value forces both neighboring values positive in a
nonnegative sequence satisfying the source's recurrence. -/
theorem neighbors_pos_of_bound (a : ℕ → ℝ) (j : ℕ) (C : ℝ)
    (ha : ∀ i : ℕ, i ≤ j → 0 ≤ a i)
    (hrec : ∀ i : ℕ, 1 ≤ i → i < j → a i ^ 2 ≤ C * a (i - 1) * a (i + 1))
    (i : ℕ) (hi : 1 ≤ i) (hij : i < j) (hai : 0 < a i) :
    0 < a (i - 1) ∧ 0 < a (i + 1) := by
  have hp : 0 < C * a (i - 1) * a (i + 1) :=
    lt_of_lt_of_le (pow_pos hai 2) (hrec i hi hij)
  constructor
  · by_contra h
    have hz : a (i - 1) = 0 := le_antisymm (le_of_not_gt h) (ha _ (by omega))
    simp only [hz, mul_zero, zero_mul, lt_self_iff_false] at hp
  · by_contra h
    have hz : a (i + 1) = 0 := le_antisymm (le_of_not_gt h) (ha _ (by omega))
    simp only [hz, mul_zero, lt_self_iff_false] at hp

/-- The finite log-convex estimate also handles vanishing norms. A zero
interior value makes its desired inequality immediate; a positive value
propagates positivity to the endpoints, where logarithms are legitimate. -/
theorem le_of_nonneg_neighbor_bound (a : ℕ → ℝ) (j : ℕ) (C : ℝ) (hC : 0 < C)
    (ha : ∀ i : ℕ, i ≤ j → 0 ≤ a i)
    (hrec : ∀ i : ℕ, 1 ≤ i → i < j → a i ^ 2 ≤ C * a (i - 1) * a (i + 1))
    (k : ℕ) (hk0 : 1 ≤ k) (hkj : k < j) :
    a k ≤ C ^ ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2) *
      a 0 ^ (1 - (k : ℝ) / (j : ℝ)) * a j ^ ((k : ℝ) / (j : ℝ)) := by
  by_cases hak : 0 < a k
  · have hleft : ∀ m : ℕ, m ≤ k → 0 < a (k - m) := by
      intro m
      induction m with
      | zero => intro _; simpa only [Nat.sub_zero] using hak
      | succ m ih =>
          intro hm
          have hprev := (neighbors_pos_of_bound a j C ha hrec (k - m)
            (by omega) (by omega) (ih (by omega))).1
          simpa only [show k - (m + 1) = (k - m) - 1 by omega] using hprev
    have hright : ∀ m : ℕ, k + m ≤ j → 0 < a (k + m) := by
      intro m
      induction m with
      | zero => intro _; simpa only [Nat.add_zero] using hak
      | succ m ih =>
          intro hm
          have hnext := (neighbors_pos_of_bound a j C ha hrec (k + m)
            (by omega) (by omega) (ih (by omega))).2
          simpa only [Nat.add_assoc] using hnext
    have hpos : ∀ i : ℕ, i ≤ j → 0 < a i := by
      intro i hij
      by_cases hik : i ≤ k
      · simpa only [Nat.sub_sub_self hik] using hleft (k - i) (Nat.sub_le k i)
      · have hki : k ≤ i := by omega
        simpa only [Nat.add_sub_of_le hki] using hright (i - k) (by omega)
    exact le_of_positive_neighbor_bound a j (by omega) C hC hpos hrec k hkj.le
  · have hz : a k = 0 := le_antisymm (le_of_not_gt hak) (ha k hkj.le)
    rw [hz]
    exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (ha 0 (Nat.zero_le j)) _))
      (Real.rpow_nonneg (ha j le_rfl) _)

/-- Complex conjugation preserves the radial-map derivative bound. -/
theorem norm_deriv_conj_radial_le (s : ℝ) (hs : 0 < s)
    (v : ℝ → ℂ) (hv : Differentiable ℝ v) (x : ℝ) :
    ‖deriv (fun y => star (‖v y‖ ^ s • v y)) x‖ ≤
      (s + 1) * ‖v x‖ ^ s * ‖deriv v x‖ := by
  rw [deriv.star, norm_star]
  exact norm_deriv_norm_rpow_smul_le s hs v hv x

/-- Derivatives of the conjugate radial map are integrable on the period
cell. This verifies the integrability needed before integration by parts. -/
theorem memLp_deriv_conj_radial_periodCell (s : ℝ) (hs : 0 < s)
    (v : ℝ → ℂ) (hv : ContDiff ℝ ∞ v) (L : ℝ) (p : ℝ≥0∞) :
    MemLp (deriv (fun y => star (‖v y‖ ^ s • v y))) p
      (volume.restrict (Set.Ioc 0 L)) := by
  have hvc : Continuous (deriv v) := hv.continuous_deriv (by exact_mod_cast le_top)
  have hB : Continuous (fun x => (s + 1) * ‖v x‖ ^ s * ‖deriv v x‖) :=
    (continuous_const.mul (hv.continuous.norm.rpow_const (fun _ => Or.inr hs.le))).mul
      hvc.norm
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB.continuousOn
  apply MemLp.of_bound (aestronglyMeasurable_deriv _ _) C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  calc
    ‖deriv (fun y => star (‖v y‖ ^ s • v y)) x‖ ≤
        (s + 1) * ‖v x‖ ^ s * ‖deriv v x‖ :=
      norm_deriv_conj_radial_le s hs v (hv.differentiable (by decide)) x
    _ ≤ ‖(s + 1) * ‖v x‖ ^ s * ‖deriv v x‖‖ := le_abs_self _
    _ ≤ C := hC x ⟨le_of_lt hx.1, hx.2⟩

/-- Periodic integration by parts for the conjugate radial map, with its
derivative integrability proved before applying the integral identity. -/
theorem periodic_integrationByParts_conj_radial (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (L : ℝ) (hL : 0 < L)
    (hperiod : Function.Periodic u L) :
    ∫ x in (0 : ℝ)..L, star (‖deriv u x‖ ^ s • deriv u x) * deriv u x =
      - ∫ x in (0 : ℝ)..L,
        deriv (fun y => star (‖deriv u y‖ ^ s • deriv u y)) x * u x := by
  let G : ℝ → ℂ := fun y => star (‖deriv u y‖ ^ s • deriv u y)
  have hv : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have hGdiff : Differentiable ℝ G :=
    ((differentiable_norm_rpow_smul s hs).comp
      (hv.differentiable (by decide))).star
  have huint : IntervalIntegrable (deriv u) volume 0 L :=
    hv.continuous.intervalIntegrable 0 L
  have hGint : IntervalIntegrable (deriv G) volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
    exact memLp_one_iff_integrable.mp
      (memLp_deriv_conj_radial_periodCell s hs (deriv u) hv L 1)
  have hID := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hGdiff x).hasDerivAt)
    (fun x _ => (hu.differentiable (by decide) x).hasDerivAt) hGint huint
  have hL0 : u L = u 0 := by simpa only [zero_add] using hperiod 0
  have hvL0 : deriv u L = deriv u 0 := by
    simpa only [zero_add] using periodic_deriv hperiod 0
  have hGL0 : G L = G 0 := by dsimp only [G]; rw [hvL0]
  simpa only [hGL0, hL0, sub_self, zero_sub] using hID

/-- The radial test function pairs with its argument to give its exact
nonnegative norm power. -/
theorem conj_radial_mul_self (s : ℝ) (hs : 0 < s) (z : ℂ) :
    star (‖z‖ ^ s • z) * z = ((‖z‖ ^ (s + 2) : ℝ) : ℂ) := by
  rw [Real.rpow_add' (norm_nonneg z) (by linarith : s + 2 ≠ 0)]
  simp only [Real.rpow_two, star_smul, star_trivial, smul_mul_assoc, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  rw [Complex.real_smul, ← Complex.ofReal_mul]

/-- The analytic integration-by-parts bound preceding Hölder in the source.
The real-power exponent is s+2>2 and the coefficient is exactly s+1. -/
theorem periodic_integral_derivative_power_le (s : ℝ) (hs : 0 < s)
    (u : ℝ → ℂ) (hu : ContDiff ℝ ∞ u) (L : ℝ) (hL : 0 < L)
    (hperiod : Function.Periodic u L) :
    ∫ x in (0 : ℝ)..L, ‖deriv u x‖ ^ (s + 2) ≤
      (s + 1) * ∫ x in (0 : ℝ)..L,
        ‖u x‖ * ‖deriv u x‖ ^ s * ‖deriv (deriv u) x‖ := by
  let G : ℝ → ℂ := fun y => star (‖deriv u y‖ ^ s • deriv u y)
  have hv : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
  have hvv : ContDiff ℝ ∞ (deriv (deriv u)) := (contDiff_infty_iff_deriv.mp hv).2
  have hGint : IntervalIntegrable (deriv G) volume 0 L := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mpr
    exact memLp_one_iff_integrable.mp
      (memLp_deriv_conj_radial_periodCell s hs (deriv u) hv L 1)
  have hprodint : IntervalIntegrable (fun x => deriv G x * u x) volume 0 L :=
    hGint.mul_continuousOn hu.continuous.continuousOn
  have hBcont : Continuous (fun x =>
      (s + 1) * ‖deriv u x‖ ^ s * ‖deriv (deriv u) x‖ * ‖u x‖) :=
    ((continuous_const.mul (hv.continuous.norm.rpow_const (fun _ => Or.inr hs.le))).mul
      hvv.continuous.norm).mul hu.continuous.norm
  have hpower : (∫ x in (0 : ℝ)..L, G x * deriv u x) =
      ((∫ x in (0 : ℝ)..L, ‖deriv u x‖ ^ (s + 2) : ℝ) : ℂ) := by
    simp_rw [G, conj_radial_mul_self s hs]
    exact intervalIntegral.integral_ofReal
  have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..L, ‖deriv u x‖ ^ (s + 2) :=
    intervalIntegral.integral_nonneg hL.le (fun x _ => Real.rpow_nonneg (norm_nonneg _) _)
  calc
    (∫ x in (0 : ℝ)..L, ‖deriv u x‖ ^ (s + 2)) =
        ‖∫ x in (0 : ℝ)..L, G x * deriv u x‖ := by
      rw [hpower, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    _ = ‖∫ x in (0 : ℝ)..L, deriv G x * u x‖ := by
      rw [periodic_integrationByParts_conj_radial s hs u hu L hL hperiod, norm_neg]
    _ ≤ ∫ x in (0 : ℝ)..L, ‖deriv G x * u x‖ :=
      intervalIntegral.norm_integral_le_integral_norm hL.le
    _ ≤ ∫ x in (0 : ℝ)..L,
        (s + 1) * ‖deriv u x‖ ^ s * ‖deriv (deriv u) x‖ * ‖u x‖ := by
      apply intervalIntegral.integral_mono hL.le hprodint.norm
        (hBcont.intervalIntegrable 0 L)
      intro x
      dsimp only
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (norm_deriv_conj_radial_le s hs (deriv u) (hv.differentiable (by decide)) x)
        (norm_nonneg _)
    _ = (s + 1) * ∫ x in (0 : ℝ)..L,
        ‖u x‖ * ‖deriv u x‖ ^ s * ‖deriv (deriv u) x‖ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro x _
      ring

/-- Finite Lp norms recover the actual power integral; finiteness is an
explicit premise before converting an extended norm to a real number. -/
theorem integral_norm_rpow_eq_toReal_eLpNorm_rpow
    {E : Type*} [NormedAddCommGroup E] (f : ℝ → E) (μ : Measure ℝ)
    (p : ℝ) (hp : 0 < p) (hf : MemLp f (ENNReal.ofReal p) μ) :
    ∫ x, ‖f x‖ ^ p ∂μ = (eLpNorm f (ENNReal.ofReal p) μ).toReal ^ p := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by positivity) (by simp) hf]
  simp only [ENNReal.toReal_ofReal hp.le]
  have hnonneg : 0 ≤ ∫ x, ‖f x‖ ^ p ∂μ :=
    integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnonneg _),
    ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hp.ne', Real.rpow_one]

/-- A continuous real function has finite Lp norm on a finite cell. -/
theorem memLp_continuous_real_periodCell (f : ℝ → ℝ) (hf : Continuous f)
    (L : ℝ) (p : ℝ≥0∞) : MemLp f p (volume.restrict (Set.Ioc 0 L)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x ⟨le_of_lt hx.1, hx.2⟩

/-- The three-factor Hölder estimate used for neighboring derivative orders.
Its reciprocal identity is exactly the source's exponent relation. -/
theorem integral_three_norms_holder (f g h : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (L : ℝ) (a p c : ℝ) (ha : 0 < a) (hp : 2 < p) (hc : 0 < c)
    (hexp : a⁻¹ + c⁻¹ = 2 / p) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    ∫ x, ‖f x‖ * ‖g x‖ ^ (p - 2) * ‖h x‖ ∂μ ≤
      (eLpNorm f (ENNReal.ofReal a) μ).toReal *
        (eLpNorm g (ENNReal.ofReal p) μ).toReal ^ (p - 2) *
        (eLpNorm h (ENNReal.ofReal c) μ).toReal := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let A : ℝ → ℝ := fun x => ‖f x‖ * ‖h x‖
  let B : ℝ → ℝ := fun x => ‖g x‖ ^ (p - 2)
  have hp0 : 0 < p := by linarith only [hp]
  have hs : 0 < p - 2 := by linarith only [hp]
  have htr : Real.HolderTriple a c (p / 2) := by
    refine ⟨?_, ha, hc⟩
    rw [hexp]
    field_simp
  have : ENNReal.HolderTriple (ENNReal.ofReal a) (ENNReal.ofReal c)
      (ENNReal.ofReal (p / 2)) := htr.ennrealOfReal
  have htr' : Real.HolderConjugate (p / (p - 2)) (p / 2) := by
    refine ⟨?_, div_pos hp0 hs, div_pos hp0 (by norm_num)⟩
    field_simp
    ring
  have : ENNReal.HolderTriple (ENNReal.ofReal (p / (p - 2)))
      (ENNReal.ofReal (p / 2)) 1 := htr'.ennrealOfReal
  have hfN := memLp_continuous_real_periodCell (fun x => ‖f x‖) hf.norm L (ENNReal.ofReal a)
  have hhN := memLp_continuous_real_periodCell (fun x => ‖h x‖) hh.norm L (ENNReal.ofReal c)
  have hA : MemLp A (ENNReal.ofReal (p / 2)) μ := hfN.mul hhN
  have hB : MemLp B (ENNReal.ofReal (p / (p - 2))) μ :=
    memLp_continuous_real_periodCell B
      (hg.norm.rpow_const (fun _ => Or.inr hs.le)) L _
  have hBA : MemLp (B * A) 1 μ := hB.mul hA
  have hbound : eLpNorm (B * A) 1 μ ≤
      eLpNorm B (ENNReal.ofReal (p / (p - 2))) μ *
        (eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal a) μ *
          eLpNorm (fun x => ‖h x‖) (ENNReal.ofReal c) μ) := by
    exact (eLpNorm_smul_le_mul_eLpNorm (p := ENNReal.ofReal (p / (p - 2)))
      (q := ENNReal.ofReal (p / 2)) (r := 1)
      hB.aestronglyMeasurable hA.aestronglyMeasurable).trans
      (mul_le_mul_of_nonneg_left (eLpNorm_smul_le_mul_eLpNorm
        (p := ENNReal.ofReal a) (q := ENNReal.ofReal c) (r := ENNReal.ofReal (p / 2))
        hfN.aestronglyMeasurable hhN.aestronglyMeasurable) bot_le)
  have hfinite : eLpNorm B (ENNReal.ofReal (p / (p - 2))) μ *
      (eLpNorm (fun x => ‖f x‖) (ENNReal.ofReal a) μ *
        eLpNorm (fun x => ‖h x‖) (ENNReal.ofReal c) μ) ≠ ⊤ :=
    ENNReal.mul_ne_top hB.eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top hfN.eLpNorm_lt_top.ne hhN.eLpNorm_lt_top.ne)
  have hindex : ENNReal.ofReal (p / (p - 2)) * ENNReal.ofReal (p - 2) =
      ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_mul (div_nonneg hp0.le hs.le)]
    congr 1
    field_simp
  have hBAeq : ∫ x, ‖f x‖ * ‖g x‖ ^ (p - 2) * ‖h x‖ ∂μ =
      (eLpNorm (B * A) 1 μ).toReal := by
    have hnorm := integral_norm_rpow_eq_toReal_eLpNorm_rpow (B * A) μ 1
      (by norm_num) (by simpa only [ENNReal.ofReal_one] using hBA)
    simp only [Real.rpow_one, ENNReal.ofReal_one] at hnorm
    rw [← hnorm]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [A, B, Pi.mul_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))]
    ring
  change _ ≤ _
  rw [hBAeq]
  have ht := ENNReal.toReal_mono hfinite hbound
  rw [eLpNorm_norm_rpow g hg.aestronglyMeasurable hs, hindex,
    eLpNorm_norm f hf.aestronglyMeasurable,
    eLpNorm_norm h hh.aestronglyMeasurable,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at ht
  nlinarith only [ht]

/-- The neighboring derivative norms satisfy the source's quadratic bound.
All norms are finite by smoothness on the compact cell. -/
theorem neighboring_periodic_norm_bound
    (j k : ℕ) (hk0 : 1 ≤ k) (hkj : k < j)
    (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hperiod : Function.Periodic u L) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let N : ℕ → ℝ := fun m =>
      (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
    N k ^ 2 ≤ (2 * (j : ℝ) + 1) * N (k - 1) * N (k + 1) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
  let N : ℕ → ℝ := fun m =>
    (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
  change N k ^ 2 ≤ (2 * (j : ℝ) + 1) * N (k - 1) * N (k + 1)
  have hdiff : ∀ m : ℕ, ContDiff ℝ ∞ (iteratedDeriv m u) := by
    intro m
    rw [iteratedDeriv_eq_iterate]
    exact hu.iterate_deriv m
  have hpk : 2 < p k := by
    dsimp only [p]
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
    have hkjR : (k : ℝ) < (j : ℝ) := by exact_mod_cast hkj
    linarith only [hkjR]
  have hpall : ∀ m : ℕ, 0 < p m := by intro m; dsimp only [p]; positivity
  have hexp : (p (k - 1))⁻¹ + (p (k + 1))⁻¹ = 2 / p k := by
    dsimp only [p]
    rw [Nat.cast_sub hk0, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hs : 0 < p k - 2 := by linarith only [hpk]
  have hder : deriv (iteratedDeriv (k - 1) u) = iteratedDeriv k u := by
    rw [← iteratedDeriv_succ, Nat.sub_add_cancel hk0]
  have hnext : deriv (iteratedDeriv k u) = iteratedDeriv (k + 1) u :=
    iteratedDeriv_succ.symm
  have hIBP := periodic_integral_derivative_power_le (p k - 2) hs
    (iteratedDeriv (k - 1) u) (hdiff (k - 1)) L hL
    (periodic_iteratedDeriv hperiod (k - 1))
  simp only [hder, hnext, show p k - 2 + 2 = p k by ring,
    show p k - 2 + 1 = p k - 1 by ring,
    intervalIntegral.integral_of_le hL.le] at hIBP
  have hI := integral_norm_rpow_eq_toReal_eLpNorm_rpow (iteratedDeriv k u) μ
    (p k) (hpall k) (memLp_iteratedDeriv_periodCell u hu k L _)
  change (∫ x, ‖iteratedDeriv k u x‖ ^ p k ∂μ) = N k ^ p k at hI
  rw [hI] at hIBP
  have hHold := integral_three_norms_holder
    (iteratedDeriv (k - 1) u) (iteratedDeriv k u) (iteratedDeriv (k + 1) u)
    (hdiff (k - 1)).continuous (hdiff k).continuous (hdiff (k + 1)).continuous
    L (p (k - 1)) (p k) (p (k + 1)) (hpall (k - 1)) hpk (hpall (k + 1)) hexp
  change (∫ x, ‖iteratedDeriv (k - 1) u x‖ * ‖iteratedDeriv k u x‖ ^ (p k - 2) *
      ‖iteratedDeriv (k + 1) u x‖ ∂μ) ≤
    N (k - 1) * N k ^ (p k - 2) * N (k + 1) at hHold
  have hraw : N k ^ p k ≤
      (p k - 1) * (N (k - 1) * N k ^ (p k - 2) * N (k + 1)) :=
    hIBP.trans (mul_le_mul_of_nonneg_left hHold (by linarith only [hpk]))
  have hN : ∀ m : ℕ, 0 ≤ N m := fun _ => ENNReal.toReal_nonneg
  by_cases hNk : N k = 0
  · rw [hNk]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) + 1) (hN (k - 1)))
        (hN (k + 1))
  have hpos : 0 < N k := lt_of_le_of_ne (hN k) (Ne.symm hNk)
  have hS : 0 < N k ^ (p k - 2) := Real.rpow_pos_of_pos hpos _
  have heq : N k ^ p k = N k ^ (p k - 2) * N k ^ 2 := by
    calc
      N k ^ p k = N k ^ ((p k - 2) + 2) := by congr 1; ring
      _ = N k ^ (p k - 2) * N k ^ 2 := by rw [Real.rpow_add hpos, Real.rpow_two]
  rw [heq] at hraw
  have hcanc : N k ^ 2 ≤ (p k - 1) * N (k - 1) * N (k + 1) := by
    apply (mul_le_mul_iff_right₀ hS).mp
    nlinarith only [hraw]
  have hpkupper : p k ≤ 2 * ((j : ℝ) + 1) :=
    div_le_self (by positivity) (by
      have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith only [hkR])
  have hcoeff : p k - 1 ≤ 2 * (j : ℝ) + 1 := by linarith only [hpkupper]
  exact hcanc.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoeff (hN (k - 1))) (hN (k + 1)))

/-- Homogeneous interpolation with the exact source constant, independent of period. -/
theorem period_independent_interpolation
    (j k : ℕ) (hj : 1 ≤ j) (hk : k ≤ j)
    (L : ℝ) (hL : 0 < L) (u : ℝ → ℂ)
    (hu : ContDiff ℝ ∞ u) (hperiod : Function.Periodic u L) :
    let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
    let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
    let N : ℕ → ℝ := fun m =>
      (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
    if k = 0 then
      N k = (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal
    else if k = j then
      N k = (eLpNorm (iteratedDeriv j u) 2 μ).toReal
    else
      N k ≤ ((2 * (j : ℝ) + 1) ^
          ((k : ℝ) * ((j : ℝ) - (k : ℝ)) / 2)) *
        ((eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal ^
          (1 - (k : ℝ) / (j : ℝ))) *
        ((eLpNorm (iteratedDeriv j u) 2 μ).toReal ^
          ((k : ℝ) / (j : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  let p : ℕ → ℝ := fun m => 2 * ((j : ℝ) + 1) / ((m : ℝ) + 1)
  let N : ℕ → ℝ := fun m =>
    (eLpNorm (iteratedDeriv m u) (ENNReal.ofReal (p m)) μ).toReal
  have hend := interpolation_endpoint_norms j u μ
  change N 0 = (eLpNorm u (ENNReal.ofReal (2 * (j : ℝ) + 2)) μ).toReal ∧
    N j = (eLpNorm (iteratedDeriv j u) 2 μ).toReal at hend
  dsimp only
  split_ifs with hk0 hkj
  · subst k
    exact hend.1
  · subst k
    exact hend.2
  · have hrec : ∀ i : ℕ, 1 ≤ i → i < j →
        N i ^ 2 ≤ (2 * (j : ℝ) + 1) * N (i - 1) * N (i + 1) := by
      intro i hi hij
      exact neighboring_periodic_norm_bound j i hi hij L hL u hu hperiod
    have hnum := le_of_nonneg_neighbor_bound N j (2 * (j : ℝ) + 1)
      (by positivity) (fun _ _ => ENNReal.toReal_nonneg) hrec k (by omega) (by omega)
    simpa only [hend.1, hend.2] using hnum


end NlsGge.Hierarchy.Positive
