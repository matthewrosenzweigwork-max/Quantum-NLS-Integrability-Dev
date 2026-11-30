import NlsGge.InfiniteVolume.Moments.ReferenceReservesExtensive
import NlsGge.Signed.FiniteTiltsMomentsPartial

/-! The period-uniform MO-04 packaging step after an all-index reference
reserve. This analytic implication uses the literal smooth-field carrier and
normalized physical polynomial tilt. It does not construct canonical laws or
prove their reference reserves; no source-facing root is replaced by this
supporting result. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal
namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Choose one index above both finite supports, before the period and all
compact parameters. The all-index reserve then gives the MO-04 extensive log
estimate, integrability, and finite extended expectation for the SAME tilt.
The reference reserve is explicit analytic input, not an assumed MO-13 root. -/
theorem period_uniform_compact_charge_moments_of_all_index_reserves
    {p b η E : ℝ} (hb : 0 < b) (hη : 0 < η) (hE : 0 ≤ E)
    (μ : ∀ L : ℝ, 0 < L → Measure (SmoothPeriodic L))
    (hμ : ∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL))
    (hreserve : ∀ (j : ℕ) (L : ℝ) (hL : 0 < L), 1 ≤ L →
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun)) (μ L hL) ∧
      Real.log (∫ u : SmoothPeriodic L,
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun) ∂μ L hL) ≤
        E * L * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
      let F := fun u : SmoothPeriodic L =>
        -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
      let A := fun u : SmoothPeriodic L =>
        ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
      Integrable (fun u => Real.exp (F u)) (μ L hL) ∧
      IsProbabilityMeasure ((μ L hL).tilted F) ∧
      Integrable (fun u => Real.exp (A u)) ((μ L hL).tilted F) ∧
      (∫⁻ u, ENNReal.ofReal (Real.exp (A u)) ∂(μ L hL).tilted F) < ⊤ ∧
      0 < ∫ u, Real.exp (A u) ∂(μ L hL).tilted F ∧
      Real.log (∫ u, Real.exp (A u) ∂(μ L hL).tilted F) ≤ C * L := by
  let k := max m (Finset.univ.sup J) + 1
  have hmk : m < k := Nat.lt_succ_of_le (le_max_left _ _)
  have hJ : ∀ i, J i < k := fun i => Nat.lt_succ_of_le
    ((Finset.le_sup (f := J) (Finset.mem_univ i)).trans (le_max_right _ _))
  let ε := η * factorialWeight p b k / 4
  have hε : 0 < ε := div_pos (mul_pos hη (factorialWeight_pos hb k)) (by norm_num)
  obtain ⟨C₁, hC₁, hbound⟩ :=
    compact_physical_log_moments_of_reserve m r J K hK k hmk hJ ε hε
  let E₁ := E * ((k : ℝ) + 1) ^ (p / 2 - 1)
  have hE₁ : 0 ≤ E₁ := mul_nonneg hE (Real.rpow_nonneg (by positivity) _)
  refine ⟨2 * (C₁ + E₁), mul_nonneg zero_le_two (add_nonneg hC₁ hE₁),
    fun L hL hL1 a ha ht => ?_⟩
  let := hμ L hL
  obtain ⟨hres, hlog⟩ := hreserve k L hL hL1
  have hlog' : Real.log (∫ u : SmoothPeriodic L,
      Real.exp (ε * periodCharge k L u.val.toFun) ∂μ L hL) ≤ E₁ * L := by
    dsimp only [ε, E₁]
    convert hlog using 1
    ring
  obtain ⟨hiF, hprob, hiA, hpos, hlogA⟩ :=
    hbound L hL (μ L hL) hres E₁ hlog' a ha ht
  refine ⟨hiF, hprob, hiA, ?_, hpos, ?_⟩
  · rw [← ofReal_integral_eq_lintegral_ofReal hiA
      (Eventually.of_forall (fun _ => Real.exp_nonneg _))]
    exact ENNReal.ofReal_lt_top
  · simpa only [mul_assoc] using hlogA

/-- The preceding bound on a specified physical family with the exact
MO-13 normalized-density tilt relation. The finite polynomial is the literal
sum of single coefficients used in the frozen MO-13 interface. No canonical
identification, reserve, or MO-13 root is asserted by this implication. -/
theorem period_uniform_compact_charge_moments_of_normalized_family
    {p b η E : ℝ} (hb : 0 < b) (hη : 0 < η) (hE : 0 ≤ E)
    (μ : ∀ L : ℝ, 0 < L → (ℕ →₀ ℝ) → Measure (SmoothPeriodic L))
    (hμ : ∀ (L : ℝ) (hL : 0 < L), IsProbabilityMeasure (μ L hL 0))
    (hreserve : ∀ (j : ℕ) (L : ℝ) (hL : 0 < L), 1 ≤ L →
      Integrable (fun u : SmoothPeriodic L =>
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun)) (μ L hL 0) ∧
      Real.log (∫ u : SmoothPeriodic L,
        Real.exp (η * factorialWeight p b j / 4 * periodCharge j L u.val.toFun) ∂μ L hL 0) ≤
        E * L * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (htilt : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
      let F := fun u : SmoothPeriodic L => -FiniteTiltsFP05.polyCharge P L u
      μ L hL P = (ENNReal.ofReal (∫ u, Real.exp (F u) ∂μ L hL 0))⁻¹ •
        (μ L hL 0).withDensity (fun u => ENNReal.ofReal (Real.exp (F u))))
    (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
      let P := ∑ i : Fin (m + 1), Finsupp.single i.val (a.1 i)
      let A := fun u : SmoothPeriodic L =>
        ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
      IsProbabilityMeasure (μ L hL P) ∧
      Integrable (fun u => Real.exp (A u)) (μ L hL P) ∧
      (∫⁻ u, ENNReal.ofReal (Real.exp (A u)) ∂μ L hL P) < ⊤ ∧
      0 < ∫ u, Real.exp (A u) ∂μ L hL P ∧
      Real.log (∫ u, Real.exp (A u) ∂μ L hL P) ≤ C * L := by
  obtain ⟨C, hC, hbound⟩ := period_uniform_compact_charge_moments_of_all_index_reserves
    hb hη hE (fun L hL => μ L hL 0) hμ hreserve m r J K hK
  refine ⟨C, hC, fun L hL hL1 a ha ht => ?_⟩
  intro P A
  let := hμ L hL
  obtain ⟨hiF, hprob, hiA, hfin, hpos, hlog⟩ := hbound L hL hL1 a ha ht
  let F := fun u : SmoothPeriodic L =>
    -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
  have hF : (fun u : SmoothPeriodic L => -FiniteTiltsFP05.polyCharge P L u) = F := by
    funext u
    exact congrArg Neg.neg (FiniteTilts.polyCharge_fin_coefficients m a.1 L u)
  have heq : μ L hL P = (μ L hL 0).tilted F := by
    have h := htilt L hL P
    dsimp only at h
    have hFu (u : SmoothPeriodic L) : -FiniteTiltsFP05.polyCharge P L u = F u :=
      congrFun hF u
    simp_rw [hFu] at h
    exact h.trans (FiniteTilts.tilted_eq_normalized (μ L hL 0) F hiF).symm
  rw [heq]
  exact ⟨hprob, hiA, hfin, hpos, hlog⟩

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
