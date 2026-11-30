import NlsGge.Signed.EnsembleTransport
import NlsGge.Signed.ChargeInterpolationProofFinal
import NlsGge.Signed.FinitePerturbation

/-! Positive finite canonical integrals for an arbitrary real polynomial tilt
of a convex reference on the unit Fourier plane. -/
set_option autoImplicit false
open MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open NlsGge.Pilot NlsGge.HierarchyRiccati.Core NlsGge.Hierarchy.Positive
open NlsGge.Signed.EnsembleAux

/-- The retained Riccati charge is the literal positive graded period charge. -/
theorem plane_localCharge_eq_periodCharge (N : ℕ) (z : FourierPlane N) (j : ℕ) :
    localCharge38 (planeReal N z) j = periodCharge j 1 (planeReal N z) := by
  unfold localCharge38
  simp_rw [NlsGge.Signed.CIProof.charge_integrand_eq]
  rw [intervalIntegral.integral_const_mul,
    ← periodCharge_eq_riccati one_pos (planeReal_smooth38 N z) (planeReal_periodic N z),
    Complex.ofReal_re]

/-- A polynomial tilt is absorbed by a reserved positive high charge; the
remaining reference controls the mass with a strictly positive coefficient. -/
theorem unit_plane_energy_coercive {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ (N : ℕ) (z : FourierPlane N),
      c * ∑ i, ‖z i‖ ^ 2 - C ≤ ∑' j, (σ j + P j) * localCharge38 (planeReal N z) j := by
  classical
  obtain ⟨B, η, hσW⟩ := hσ
  let m := P.support.sup id
  let k := m + 1
  let ε := η / 2
  have hε : 0 < ε := half_pos hσW.2.1
  have hω : 0 < factorialWeight p b k := factorialWeight_pos hb k
  obtain ⟨hdec, -⟩ := (admissible_finite_perturbation hp hb).2 σ B η hσW k ε hε le_rfl
  let δ : ℕ → ℝ := fun j => σ j - if j = k then ε * factorialWeight p b k else 0
  let t : Fin (m + 1) → ℝ := fun j => |P j|
  obtain ⟨C, hC, hAbs⟩ := charge_interpolation.2 m t (fun j => abs_nonneg _) k
    (Nat.lt_succ_self m) (ε * factorialWeight p b k) (mul_pos hε hω)
  obtain ⟨Bβ, hβ⟩ := exists_coeff_bound_convex_add_poly hb ⟨B, η, hσW⟩ P
  refine ⟨η - ε, C, by dsimp [ε]; linarith [hσW.2.1], hC, fun N z => ?_⟩
  let Q : ℕ → ℝ := fun j => localCharge38 (planeReal N z) j
  have hQnn : ∀ j, 0 ≤ Q j := fun j => localCharge38_plane_nonneg N z j
  have hσsum := (plane_spectral_energy hp hb σ B hσW.2.2.1 N z).1.of_abs
  have hβsum := (plane_spectral_energy hp hb (fun j => σ j + P j) Bβ hβ N z).1.of_abs
  have hPsum : Summable (fun j => P j * Q j) :=
    summable_of_ne_finset_zero (s := P.support) (fun j hj => by simp [Finsupp.notMem_support_iff.mp hj])
  have hDsum : Summable (fun j => (if j = k then ε * factorialWeight p b k else 0) * Q j) :=
    summable_of_ne_finset_zero (s := {k}) (fun j hj => by simp_all)
  have hsplit : (∑' j, (σ j + P j) * Q j) = (∑' j, σ j * Q j) + ∑' j, P j * Q j := by
    simp_rw [add_mul]
    exact hσsum.tsum_add hPsum
  have hreserve : (η - ε) * Q 0 ≤ (∑' j, σ j * Q j) - ε * factorialWeight p b k * Q k := by
    have h := plane_energy_ge_eta_mass hp hb hdec N z
    change (η - ε) * Q 0 ≤ ∑' j, δ j * Q j at h
    dsimp only [δ] at h
    simp_rw [sub_mul] at h
    rw [hσsum.tsum_sub hDsum] at h
    have he : (∑' j, (if j = k then ε * factorialWeight p b k else 0) * Q j) =
        ε * factorialWeight p b k * Q k := by
      rw [tsum_eq_single k] <;> simp_all
    rw [he] at h
    simpa only [sub_mul] using h
  let u : SmoothPeriodic 1 :=
    ⟨NlsGge.InfiniteVolume.SmoothField.ofContDiff (planeReal N z) (planeReal_smooth38 N z),
      planeReal_periodic N z⟩
  have hAbs' := hAbs 1 one_pos u
  change (∑ j : Fin (m + 1), |P j| * periodCharge j.val 1 (planeReal N z)) ≤
    ε * factorialWeight p b k * periodCharge k 1 (planeReal N z) + C * 1 at hAbs'
  simp_rw [← plane_localCharge_eq_periodCharge] at hAbs'
  have htilt : -(∑ j : Fin (m + 1), |P j| * Q j) ≤ ∑' j, P j * Q j := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [← Fin.sum_univ_eq_sum_range]
      have h := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (m + 1)) _ =>
        mul_le_mul_of_nonneg_right (neg_abs_le (P j)) (hQnn j))
      simpa only [neg_mul, Finset.sum_neg_distrib] using h
    · intro j hj
      have hjm : m < j := by simpa using hj
      have hjP : j ∉ P.support := by
        intro hmem
        have := Finset.le_sup (f := id) hmem
        exact (not_le.mpr hjm) this
      simp [Finsupp.notMem_support_iff.mp hjP]
  rw [hsplit]
  have hmass : Q 0 = ∑ i, ‖z i‖ ^ 2 := localCharge38_zero_plane N z
  rw [← hmass]
  linarith only [hreserve, htilt, hAbs']

/-- Complete energy summability, measurable density and a positive finite
canonical integral, for every signed polynomial perturbation. -/
theorem unit_plane_partition_pos_finite {p b : ℝ} (hp : 2 < p) (hb : 0 < b)
    (σ : ℕ → ℝ) (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (N : ℕ) :
    (∀ z : FourierPlane N, Summable (fun j => (σ j + P j) * localCharge38 (planeReal N z) j)) ∧
    Measurable (fun z : FourierPlane N => ∑' j, (σ j + P j) * localCharge38 (planeReal N z) j) ∧
    0 < (∫⁻ z : FourierPlane N, ENNReal.ofReal (Real.exp
      (-∑' j, (σ j + P j) * localCharge38 (planeReal N z) j))) ∧
    (∫⁻ z : FourierPlane N, ENNReal.ofReal (Real.exp
      (-∑' j, (σ j + P j) * localCharge38 (planeReal N z) j))) < ⊤ := by
  obtain ⟨B, hB⟩ := exists_coeff_bound_convex_add_poly hb hσ P
  have hs := fun z => (plane_spectral_energy hp hb (fun j => σ j + P j) B hB N z).1.of_abs
  have hm : Measurable (fun z : FourierPlane N => ∑' j, (σ j + P j) * localCharge38 (planeReal N z) j) := by
    exact Measurable.tsum (fun j => (continuous_const.mul (continuous_localCharge38 N j)).measurable)
  obtain ⟨c, C, hc, -, hcoer⟩ := unit_plane_energy_coercive hp hb σ hσ P
  refine ⟨hs, hm, ?_⟩
  exact lintegral_exp_neg_pos_lt_top_of_coercive N _ c C hc hm.aestronglyMeasurable (hcoer N)

end NlsGge.Signed.Periodic
