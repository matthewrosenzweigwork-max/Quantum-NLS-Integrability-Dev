import NlsGge.Signed.FourierPartitionBoundSchurGauss
import NlsGge.Signed.FourierPartitionBoundSchurSymbol

/-! CP7 FP-13 item (2): identification of the Fourier plane `Plane N = Fin (2N+1) → ℂ` with the real coordinates
`ModeIdx N → ℝ` of the Schur ball bound (measure-preserving), the unit `H¹` norm, and the scalings to the physical
period `L`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory NlsGge.Schur NlsGge.Pilot NlsGge.SpectralFoundations
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe NlsGge.Hierarchy.Positive

/-- `Fin (2N+1) ≃ Icc(-N,N)`, `i ↦ i − N`. -/
def eFin (N : ℕ) : Fin (2 * N + 1) ≃ ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) :=
  Equiv.ofBijective (fun i => ⟨mode N i, by
      have := i.2
      simp only [Finset.mem_Icc, mode]
      omega⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => ?_, by simp; omega⟩
    have h' : mode N i = mode N j := congrArg Subtype.val h
    unfold mode at h'
    apply Fin.ext
    omega)

theorem eFin_val (N : ℕ) (i : Fin (2 * N + 1)) : ((eFin N i : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))) : ℤ) = mode N i := rfl

/-- Real coordinates of a plane vector. -/
def planeToReal (N : ℕ) (x : Plane N) : ModeIdx N → ℝ :=
  realCoords N (fun m => x ((eFin N).symm m))

/-- The inverse: plane vector of real coordinates. -/
def realToPlane (N : ℕ) (y : ModeIdx N → ℝ) : Plane N :=
  fun i => (y (eFin N i, false) : ℂ) + Complex.I * (y (eFin N i, true) : ℂ)

theorem measurePreserving_planeToReal (N : ℕ) :
    MeasurePreserving (planeToReal N) (volume : Measure (Plane N)) (volume : Measure (ModeIdx N → ℝ)) := by
  have h1 := MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)) => ℂ) (eFin N)
  have h2 := measurePreserving_realCoords N
  have := h2.comp h1
  convert this using 1
  funext x
  simp only [planeToReal, Function.comp_apply]
  congr 1
  funext m
  rw [MeasurableEquiv.coe_piCongrLeft]
  simp [Equiv.piCongrLeft_apply_eq_cast]

theorem realToPlane_planeToReal (N : ℕ) (x : Plane N) : realToPlane N (planeToReal N x) = x := by
  funext i
  simp only [realToPlane, planeToReal, realCoords, schurComp, Equiv.symm_apply_apply]
  simp
  apply Complex.ext <;> simp

theorem measurable_realToPlane (N : ℕ) : Measurable (realToPlane N) := by
  refine measurable_pi_iff.mpr fun i => ?_
  unfold realToPlane
  fun_prop

theorem embE_eq_sum (N : ℕ) (y : ModeIdx N → ℝ) :
    embE N y = ∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      (if h : m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) then (y (⟨m, h⟩, false) : ℂ) + Complex.I * (y (⟨m, h⟩, true) : ℂ) else 0) •
        actualH1ModeVector38 m := by
  apply Subtype.ext
  funext k
  rw [embE_coeff]
  change _ = ((∑ m ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), _ • actualH1ModeVector38 m : SchurH1) : ℤ → ℂ) k
  rw [schurH1_sum_apply]
  by_cases hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) <;> simp [hk]

/-- Unit-period `H¹` norm of the embedded plane vector. -/
theorem norm_sq_embE_planeToReal (N : ℕ) (x : Plane N) :
    ‖embE N (planeToReal N x)‖ ^ 2 = ∑ i : Fin (2 * N + 1), (1 + ((mode N i : ℤ) : ℝ) ^ 2) * ‖x i‖ ^ 2 := by
  rw [embE_eq_sum, norm_sq_sum_modes]
  rw [← Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ))]
  rw [← Equiv.sum_comp (eFin N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hm : (eFin N i).1 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := (eFin N i).2
  simp only [dif_pos hm]
  have hc : (planeToReal N x (⟨(eFin N i).1, hm⟩, false) : ℂ) + Complex.I * (planeToReal N x (⟨(eFin N i).1, hm⟩, true) : ℂ)
      = x i := by
    simp only [planeToReal, realCoords, schurComp]
    have : (⟨(eFin N i).1, hm⟩ : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ))) = eFin N i := rfl
    rw [this, Equiv.symm_apply_apply]
    apply Complex.ext <;> simp
  rw [hc]
  rfl

/-- Unit plane energy `E¹_s(x) = ∑' s_j Q_j(planeField 1 N x)`. -/
def unitPlaneEnergy (s : ℕ → ℝ) (N : ℕ) (x : Plane N) : ℝ :=
  ∑' j : ℕ, s j * periodCharge j 1 (planeField 1 N x)

/-- **Unit-period energy lower bound on the `H¹`-ball** for a reference `s` (`ρ = 2/p`): with `a_n = S(2πn)`,
`S = evenSeries s`, `u = embE y`,
`∑_{n∈S} e^{-C₁R⁴/n²} e^{-C₃R³|n|^{ρ-2}} a_n |q_n|² ≤ ∑' s_j Q_j(planeField 1 N (realToPlane y))`
(source: `θ_{n,R} = exp(-C(R³|n|^{ρ-2} + R⁴n^{-2}))`, proof of FP-13). -/
def UnitEnergyLower (p : ℝ) (s : ℕ → ℝ) : Prop :=
  ∃ C₁ C₂ C₃ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ ∀ R : ℝ, 1 ≤ R → ∀ M N : ℕ, C₂ * R ^ 6 ≤ (M : ℝ) →
    ∀ y : ModeIdx N → ℝ, ‖embE N y‖ < R →
    tailQ N (tailSet M N) (fun n => Real.exp (-(C₁ * R ^ 4 / (n : ℝ) ^ 2)) *
        (Real.exp (-(C₃ * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) * evenSeries s (2 * Real.pi * n)))
      (psiE N (tailSet M N) y) ≤ unitPlaneEnergy s N (realToPlane N y)

theorem unit_plane_ball_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {s : ℕ → ℝ} (hs : IsConvexReference p b s)
    (hE : UnitEnergyLower p s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
      ∫⁻ x in {x : Plane N | ‖embE N (planeToReal N x)‖ < R}, ENNReal.ofReal (Real.exp (-unitPlaneEnergy s N x)) ≤
        ENNReal.ofReal (Real.exp (C * (1 + R) ^ 12) *
          ∏ i : Fin (2 * N + 1), Real.pi / evenSeries s (physicalFrequency 1 (mode N i))) := by
  have hp0 : 0 < p := by linarith
  have hpos : ∀ r, 0 < evenSeries s r := IsConvexReference.evenSeries_pos hp0 hs
  obtain ⟨C₀, hC₀, hlog⟩ := log_symbol_le (by linarith : 1 ≤ p) hb hs hp0
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, hE'⟩ := hE
  have hρ0 : (0 : ℝ) ≤ 2 / p := by positivity
  have hρ1 : 2 / p ≤ 1 := by rw [div_le_one hp0]; linarith
  obtain ⟨Cs, hCs, hbb0⟩ := ball_bound_relative C₀ C₁ (2 / p) hC₀ hC₁ hρ0 hρ1
  set C' : ℝ := 176 * Cs ^ 2 + 9 * Cs with hC'
  have hC'0 : 0 < C' := by positivity
  set K : ℝ := max C' C₂ with hKdef
  have hKC' : C' ≤ K := le_max_left _ _
  have hKC₂ : C₂ ≤ K := le_max_right _ _
  obtain ⟨C, hC, hbb⟩ := hbb0 (K + 1) (by linarith)
  have hsumE : Summable (fun n : ℤ => |(n : ℝ)| ^ (2 / p - 2)) := by
    have := Real.summable_abs_int_rpow (b := 2 - 2 / p) (by
      have : 2 / p < 1 := by rw [div_lt_one hp0]; exact hp
      linarith)
    simpa [show -(2 - 2 / p) = 2 / p - 2 by ring] using this
  set Kinf : ℝ := ∑' n : ℤ, |(n : ℝ)| ^ (2 / p - 2) with hKinf
  have hKinf0 : 0 ≤ Kinf := tsum_nonneg fun n => by positivity
  refine ⟨C + C₃ * Kinf, by positivity, fun N R hR => ?_⟩
  have hR6 : (1 : ℝ) ≤ R ^ 6 := one_le_pow₀ hR
  have hK0 : 0 < K := lt_of_lt_of_le hC'0 hKC'
  set M : ℕ := ⌈K * R ^ 6⌉₊ with hM
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.ceil_pos.mpr (show 0 < K * R ^ 6 by positivity)
    omega)
  have hM0 : K * R ^ 6 ≤ (M : ℝ) := Nat.le_ceil _
  have hM2 : C' * R ^ 6 ≤ (M : ℝ) := le_trans (mul_le_mul_of_nonneg_right hKC' (by positivity)) hM0
  have hM2' : C₂ * R ^ 6 ≤ (M : ℝ) := le_trans (mul_le_mul_of_nonneg_right hKC₂ (by positivity)) hM0
  have hM3 : (M : ℝ) ≤ (K + 1) * R ^ 6 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ K * R ^ 6 by positivity)
    nlinarith
  set a : ℤ → ℝ := fun n => evenSeries s (2 * Real.pi * n) with ha
  have hmeasE : Measurable (fun y : ModeIdx N → ℝ => unitPlaneEnergy s N (realToPlane N y)) :=
    by unfold unitPlaneEnergy; exact (measurable_planeEnergy s 1 one_pos N).comp (measurable_realToPlane N)
  have hmeasball : MeasurableSet {y : ModeIdx N → ℝ | ‖embE N y‖ < R} :=
    measurableSet_lt (continuous_norm.comp (embE N).continuous).measurable measurable_const
  set a' : ℤ → ℝ := fun n => Real.exp (-(C₃ * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) * a n with ha'
  have ha'pos : ∀ n, 0 < a' n := fun n => mul_pos (Real.exp_pos _) (hpos _)
  have ha'le : ∀ n, a' n ≤ a n := fun n => by
    have h1 : Real.exp (-(C₃ * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ C₃ * R ^ 3 * |(n : ℝ)| ^ (2 / p - 2) := by positivity
      linarith
    calc a' n ≤ 1 * a n := mul_le_mul_of_nonneg_right h1 (hpos _).le
      _ = a n := one_mul _
  have h1 := hbb R hR M N hM1 hM2 hM3 a' ha'pos
    (fun n => (Real.log_le_log (ha'pos n) (ha'le n)).trans (by simpa [ha] using hlog n))
    (fun y => unitPlaneEnergy s N (realToPlane N y)) (fun y hy => hE' R hR M N hM2' y hy)
  -- transfer to the plane
  have hG : Measurable (fun y : ModeIdx N → ℝ => Set.indicator {y : ModeIdx N → ℝ | ‖embE N y‖ < R}
      (fun y => ENNReal.ofReal (Real.exp (-unitPlaneEnergy s N (realToPlane N y)))) y) := by
    refine Measurable.indicator ?_ hmeasball
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hmeasE.neg)
  have htrans := (measurePreserving_planeToReal N).lintegral_comp hG
  have hA : MeasurableSet {x : Plane N | ‖embE N (planeToReal N x)‖ < R} :=
    (hmeasball.preimage (measurePreserving_planeToReal N).measurable)
  have hlhs : ∫⁻ x in {x : Plane N | ‖embE N (planeToReal N x)‖ < R}, ENNReal.ofReal (Real.exp (-unitPlaneEnergy s N x)) =
      ∫⁻ y in {y : ModeIdx N → ℝ | ‖embE N y‖ < R},
        ENNReal.ofReal (Real.exp (-unitPlaneEnergy s N (realToPlane N y))) := by
    rw [← lintegral_indicator hA, ← lintegral_indicator hmeasball, ← htrans]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ∈ {x : Plane N | ‖embE N (planeToReal N x)‖ < R}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show planeToReal N x ∈ _ from hx),
        realToPlane_planeToReal]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show planeToReal N x ∉ _ from hx)]
  rw [hlhs]
  refine h1.trans ?_
  have hprod : ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 =
      ∏ i : Fin (2 * N + 1), Real.pi / evenSeries s (physicalFrequency 1 (mode N i)) := by
    rw [← Equiv.prod_comp (eFin N)]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [ha, eFin_val, physicalFrequency, div_one]
  rw [← hprod]
  refine ENNReal.ofReal_le_ofReal ?_
  have hpt : ∀ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a' n.1 =
      Real.pi / a n.1 * Real.exp (C₃ * R ^ 3 * |((n.1 : ℤ) : ℝ)| ^ (2 / p - 2)) := by
    intro n
    simp only [ha']
    rw [Real.exp_neg]
    have := hpos (2 * Real.pi * n.1)
    have hn : a n.1 = evenSeries s (2 * Real.pi * n.1) := rfl
    rw [hn]
    field_simp
  have hP0 : 0 ≤ ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 :=
    Finset.prod_nonneg fun n _ => div_nonneg Real.pi_pos.le (hpos _).le
  have hsumle : ∑ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), C₃ * R ^ 3 * |((n.1 : ℤ) : ℝ)| ^ (2 / p - 2) ≤
      C₃ * Kinf * (1 + R) ^ 12 := by
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) (N : ℤ)) (fun n => C₃ * R ^ 3 * |((n : ℤ) : ℝ)| ^ (2 / p - 2)),
      ← Finset.mul_sum]
    have h1 : ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |((n : ℤ) : ℝ)| ^ (2 / p - 2) ≤ Kinf :=
      hsumE.sum_le_tsum _ (fun n _ => by positivity)
    have hR3 : R ^ 3 ≤ (1 + R) ^ 12 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : R ≤ 1 + R) 3).trans
        (pow_le_pow_right₀ (by linarith) (by norm_num))
    calc C₃ * R ^ 3 * ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), |((n : ℤ) : ℝ)| ^ (2 / p - 2)
        ≤ C₃ * (1 + R) ^ 12 * Kinf :=
          mul_le_mul (mul_le_mul_of_nonneg_left hR3 hC₃) h1
            (Finset.sum_nonneg fun n _ => by positivity) (by positivity)
      _ = C₃ * Kinf * (1 + R) ^ 12 := by ring
  have hprod' : ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a' n.1 ≤
      (∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) * Real.exp (C₃ * Kinf * (1 + R) ^ 12) := by
    rw [Finset.prod_congr rfl (fun n _ => hpt n), Finset.prod_mul_distrib, ← Real.exp_sum]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsumle) hP0
  calc Real.exp (C * (1 + R) ^ 12) * ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a' n.1
      ≤ Real.exp (C * (1 + R) ^ 12) * ((∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1) *
          Real.exp (C₃ * Kinf * (1 + R) ^ 12)) :=
        mul_le_mul_of_nonneg_left hprod' (Real.exp_pos _).le
    _ = Real.exp ((C + C₃ * Kinf) * (1 + R) ^ 12) * ∏ n : ↥(Finset.Icc (-(N : ℤ)) (N : ℤ)), Real.pi / a n.1 := by
        rw [add_mul, Real.exp_add]; ring

/-- The unit `H¹` norm of `√L z` is controlled by the physical `H¹` norm, with an `L`-dependent constant. -/
theorem unit_norm_le (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Plane N) :
    ‖embE N (planeToReal N ((Real.sqrt L) • z))‖ ^ 2 ≤
      (L * max 1 ((L / (2 * Real.pi)) ^ 2)) * NlsGge.Signed.FourierPartitionCharge.h1sq L N z := by
  rw [norm_sq_embE_planeToReal]
  unfold NlsGge.Signed.FourierPartitionCharge.h1sq
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hn : ‖((Real.sqrt L) • z) i‖ ^ 2 = L * ‖z i‖ ^ 2 := by
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg L), mul_pow, Real.sq_sqrt hL.le]
  rw [hn]
  set m : ℝ := ((mode N i : ℤ) : ℝ) with hm
  have hfreq : NlsGge.InfiniteVolume.freq L ((i.val : ℤ) - (N : ℤ)) = 2 * Real.pi * m / L := by
    rfl
  rw [hfreq]
  have hpi := Real.pi_pos
  have hm2 : m ^ 2 = (L / (2 * Real.pi)) ^ 2 * (2 * Real.pi * m / L) ^ 2 := by
    field_simp
  have h1 : 1 + m ^ 2 ≤ max 1 ((L / (2 * Real.pi)) ^ 2) * (1 + (2 * Real.pi * m / L) ^ 2) := by
    have hmx1 : (1 : ℝ) ≤ max 1 ((L / (2 * Real.pi)) ^ 2) := le_max_left _ _
    have hmx2 : (L / (2 * Real.pi)) ^ 2 ≤ max 1 ((L / (2 * Real.pi)) ^ 2) := le_max_right _ _
    rw [hm2]
    nlinarith [sq_nonneg (2 * Real.pi * m / L), mul_nonneg (sub_nonneg.mpr hmx1) (sq_nonneg (2 * Real.pi * m / L)),
      mul_nonneg (sub_nonneg.mpr hmx2) (sq_nonneg (2 * Real.pi * m / L))]
  calc (1 + m ^ 2) * (L * ‖z i‖ ^ 2) = L * ((1 + m ^ 2) * ‖z i‖ ^ 2) := by ring
    _ ≤ L * (max 1 ((L / (2 * Real.pi)) ^ 2) * (1 + (2 * Real.pi * m / L) ^ 2) * ‖z i‖ ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ hL.le
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = (L * max 1 ((L / (2 * Real.pi)) ^ 2)) * ((1 + (2 * Real.pi * m / L) ^ 2) * ‖z i‖ ^ 2) := by ring

set_option maxHeartbeats 1000000 in
/-- **`BallBound L τ 12` from the unit-period ball bound** (conditional on the unit energy lower bound `hE` for the
scaled reference `S_L(r) = L⁻¹ S(r/L)`). -/
theorem ballBound_of_unit {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {τ : ℕ → ℝ} (hτ : IsConvexReference p b τ)
    (L : ℝ) (hL : 0 < L) (hE : UnitEnergyLower p (scaledCoefficients L τ)) : BallBound L τ 12 := by
  have hp0 : 0 < p := by linarith
  obtain ⟨B, η, hW⟩ := hτ
  obtain ⟨hscale, hW1, -⟩ := convexReference_physical_period L hL p b hp hb τ B η hW
  have hsL : IsConvexReference p (b / L) (scaledCoefficients L τ) := ⟨_, _, hW1⟩
  obtain ⟨C₀, hC₀, hbd⟩ := unit_plane_ball_bound hp (div_pos hb hL) hsL hE
  set c₁' : ℝ := max 1 (L * max 1 ((L / (2 * Real.pi)) ^ 2)) with hc₁'
  have hc₁'1 : 1 ≤ c₁' := le_max_left _ _
  set κ : ℝ := Real.sqrt c₁' with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; exact Real.one_le_sqrt.mpr hc₁'1
  have hκ0 : 0 < κ := by linarith
  refine ⟨C₀ * κ ^ 12, by positivity, fun N R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hR' : 1 ≤ κ * R := by nlinarith
  have hU := hbd N (κ * R) hR'
  set τL := scaledCoefficients L τ with hτL
  set g : Plane N → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-unitPlaneEnergy τL N x)) with hg
  have hgm : Measurable g := by
    have : Measurable (fun x : Plane N => unitPlaneEnergy τL N x) := by
      unfold unitPlaneEnergy; exact measurable_planeEnergy τL 1 one_pos N
    exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp this.neg)
  set A' : Set (Plane N) := {x | ‖embE N (planeToReal N x)‖ < κ * R} with hA'
  have hA'm : MeasurableSet A' :=
    measurableSet_lt (continuous_norm.comp (embE N).continuous |>.measurable.comp
      (measurePreserving_planeToReal N).measurable) measurable_const
  set f : Plane N → ℝ≥0∞ := A'.indicator g with hf
  have hfm : Measurable f := hgm.indicator hA'm
  -- physical integrand = unit integrand at √L z
  have henergy : ∀ z : Plane N, ∑' j : ℕ, τ j * periodCharge j L (planeField L N z) =
      unitPlaneEnergy τL N ((Real.sqrt L) • z) := by
    intro z
    unfold unitPlaneEnergy
    refine tsum_congr fun j => ?_
    rw [hτL, plane_energy_term_scaling L hL τ N z j]
  set P : Set (Plane N) := {z | Real.sqrt (NlsGge.Signed.FourierPartitionCharge.h1sq L N z) < R} with hP
  have hPsub : P ⊆ {z | (Real.sqrt L) • z ∈ A'} := by
    intro z hz
    have hz' : Real.sqrt (NlsGge.Signed.FourierPartitionCharge.h1sq L N z) < R := hz
    have hh0 : 0 ≤ NlsGge.Signed.FourierPartitionCharge.h1sq L N z := by
      unfold NlsGge.Signed.FourierPartitionCharge.h1sq
      exact Finset.sum_nonneg fun i _ => by positivity
    have hh : NlsGge.Signed.FourierPartitionCharge.h1sq L N z < R ^ 2 := by
      by_contra hcon
      push_neg at hcon
      have h2 := Real.sqrt_le_sqrt hcon
      rw [Real.sqrt_sq hR0.le] at h2
      linarith
    have hnorm := unit_norm_le L hL N z
    have hle : ‖embE N (planeToReal N ((Real.sqrt L) • z))‖ ^ 2 ≤ c₁' * NlsGge.Signed.FourierPartitionCharge.h1sq L N z :=
      hnorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hh0)
    have hsq : ‖embE N (planeToReal N ((Real.sqrt L) • z))‖ ^ 2 < (κ * R) ^ 2 := by
      calc _ ≤ c₁' * NlsGge.Signed.FourierPartitionCharge.h1sq L N z := hle
        _ < c₁' * R ^ 2 := mul_lt_mul_of_pos_left hh (by linarith)
        _ = (κ * R) ^ 2 := by rw [mul_pow, hκ, Real.sq_sqrt (by linarith)]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have h1 : ∫⁻ z in P, ENNReal.ofReal (Real.exp (-∑' j : ℕ, τ j * periodCharge j L (planeField L N z))) ≤
      ∫⁻ z, f ((Real.sqrt L) • z) := by
    calc ∫⁻ z in P, ENNReal.ofReal (Real.exp (-∑' j : ℕ, τ j * periodCharge j L (planeField L N z)))
        = ∫⁻ z in P, g ((Real.sqrt L) • z) := by
          refine setLIntegral_congr_fun_ae (by exact (measurableSet_lt (Real.continuous_sqrt.measurable.comp
            (by unfold NlsGge.Signed.FourierPartitionCharge.h1sq; fun_prop)) measurable_const)) (Filter.Eventually.of_forall fun z _ => ?_)
          simp only [hg, henergy z]
      _ ≤ ∫⁻ z in {z | (Real.sqrt L) • z ∈ A'}, g ((Real.sqrt L) • z) := lintegral_mono_set hPsub
      _ = ∫⁻ z, f ((Real.sqrt L) • z) := by
          rw [← lintegral_indicator]
          · refine lintegral_congr fun z => ?_
            by_cases hz : (Real.sqrt L) • z ∈ A'
            · rw [Set.indicator_of_mem (show z ∈ {z | (Real.sqrt L) • z ∈ A'} from hz), hf, Set.indicator_of_mem hz]
            · rw [Set.indicator_of_notMem (show z ∉ {z | (Real.sqrt L) • z ∈ A'} from hz), hf, Set.indicator_of_notMem hz]
          · exact hA'm.preimage (by fun_prop)
  -- scaling of the plane measure
  have hscal := plane_lintegral_scaling L hL N f hfm
  have hLn : (0 : ℝ) < L ^ (2 * N + 1) := pow_pos hL _
  have hint : ∫⁻ x, f x = ∫⁻ x in A', g x := by rw [hf, lintegral_indicator hA'm]
  have hprodL : ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τL (physicalFrequency 1 (mode N i)) =
      L ^ (2 * N + 1) * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i)) := by
    have hpt : ∀ i : Fin (2 * N + 1), Real.pi / evenSeries τL (physicalFrequency 1 (mode N i)) =
        L * (Real.pi / evenSeries τ (physicalFrequency L (mode N i))) := by
      intro i
      have hS : 0 < evenSeries τ (physicalFrequency L (mode N i)) :=
        IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩ _
      have hfr : physicalFrequency 1 (mode N i) / L = physicalFrequency L (mode N i) := by
        unfold physicalFrequency; field_simp
      rw [hτL, hscale, hfr]
      field_simp
    simp_rw [hpt]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP0 : 0 ≤ ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i)) :=
    Finset.prod_nonneg fun i _ => div_nonneg Real.pi_pos.le
      (IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩ _).le
  have hexp : Real.exp (C₀ * (1 + κ * R) ^ 12) ≤ Real.exp (C₀ * κ ^ 12 * (1 + R) ^ 12) := by
    refine Real.exp_le_exp.mpr ?_
    have : (1 + κ * R) ^ 12 ≤ κ ^ 12 * (1 + R) ^ 12 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith) 12
    nlinarith [hC₀]
  set X : ℝ≥0∞ := ∫⁻ z, f ((Real.sqrt L) • z) with hX
  have hkey : ENNReal.ofReal (L ^ (2 * N + 1)) * X ≤ ENNReal.ofReal (Real.exp (C₀ * κ ^ 12 * (1 + R) ^ 12) *
      (L ^ (2 * N + 1) * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i)))) := by
    rw [← hscal, hint]
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hprodL]
    exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hX2 : X ≤ ENNReal.ofReal (Real.exp (C₀ * κ ^ 12 * (1 + R) ^ 12) *
      ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i))) := by
    have h0 : ENNReal.ofReal (L ^ (2 * N + 1)) ≠ 0 := (ENNReal.ofReal_pos.mpr hLn).ne'
    have h1' : X * ENNReal.ofReal (L ^ (2 * N + 1)) ≤ ENNReal.ofReal (Real.exp (C₀ * κ ^ 12 * (1 + R) ^ 12) *
        (L ^ (2 * N + 1) * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i)))) := by
      rw [mul_comm]; exact hkey
    have h2 := (ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl ENNReal.ofReal_ne_top)).mpr h1'
    refine h2.trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos hLn]
    congr 1
    field_simp
  have hpw : ((1 + R) ^ (12 : ℝ)) = (1 + R) ^ (12 : ℕ) := by norm_cast
  rw [hpw]
  refine h1.trans (hX2.trans (le_of_eq ?_))
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le]

/-- **Conditional FP-13** (the exact conclusion of the approved probe), conditional only on the unit-period spectral
energy lower bound `UnitEnergyLower` for convex references (the IN-SPECTRAL-CONVEXITY consequence; see `UnitEnergyLower`). -/
theorem fourier_partition_upper_bound_of_energy (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (hE : ∀ b' : ℝ, 0 < b' → ∀ s : ℕ → ℝ, IsConvexReference p b' s → UnitEnergyLower p s) :
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C)) := by
  refine fourier_partition_upper_bound_of_ball p b hp hb σ hσ L hL ⟨12, by norm_num, fun τ hτ => ?_⟩
  obtain ⟨B, η, hW⟩ := hτ
  obtain ⟨-, hW1, -⟩ := convexReference_physical_period L hL p b hp hb τ B η hW
  exact ballBound_of_unit hp hb ⟨B, η, hW⟩ L hL (hE (b / L) (div_pos hb hL) _ ⟨_, _, hW1⟩)

end NlsGge.Signed.Periodic
