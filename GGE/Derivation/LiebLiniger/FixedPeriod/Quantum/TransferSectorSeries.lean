import LiebLiniger.FixedPeriod.Quantum.TransferCoefficientTheorem
import LiebLiniger.FixedPeriod.Quantum.WickSectorMap
import LiebLiniger.FixedPeriod.Quantum.FactorialSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! Actual finite-sector quantum transfer sums and their mass-uniform tails.
All positive-degree coefficients are the SAME physical operators. No estimate
on the unrestricted Fock direct sum is asserted. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped BigOperators Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- One source transfer coefficient as an endomorphism of the n-particle sector.
Degree zero is the source scalar 2cos(ζL/2); positive degrees use actual Wick. -/
def transferSectorCoefficient (ε : ℝ) (ζ : ℂ) (n r : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n :=
  if r = 0 then transferVacuumScalar L ζ • ContinuousLinearMap.id ℂ _ else
    wickNumberMap (volume : Measure (AddCircle L)) ε
      (transferCoefficientOperator L ζ r) n

@[simp] theorem transferSectorCoefficient_zero (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    transferSectorCoefficient L ε ζ n 0 =
      transferVacuumScalar L ζ • ContinuousLinearMap.id ℂ _ := by
  simp only [transferSectorCoefficient, ite_true]

theorem transferSectorCoefficient_pos (ε : ℝ) (ζ : ℂ) (n : ℕ) {r : ℕ} (hr : r ≠ 0) :
    transferSectorCoefficient L ε ζ n r =
      wickNumberMap (volume : Measure (AddCircle L)) ε
        (transferCoefficientOperator L ζ r) n := by
  simp only [transferSectorCoefficient, if_neg hr]

@[simp] theorem transferSectorCoefficient_of_lt (ε : ℝ) (ζ : ℂ) {n r : ℕ} (hn : n < r) :
    transferSectorCoefficient L ε ζ n r = 0 := by
  have hr : r ≠ 0 := by omega
  rw [transferSectorCoefficient_pos L ε ζ n hr]
  exact wickNumberMap_of_lt _ ε _ hn

/-- The source finite transfer sum on one actual particle sector. -/
def quantumTransferSector (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n :=
  ∑ r ∈ Finset.range (n + 1), transferSectorCoefficient L ε ζ n r

/-- Restriction to degrees at most R; terms above n are genuinely zero. -/
def quantumTransferSectorTruncation (ε : ℝ) (ζ : ℂ) (n R : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n :=
  ∑ r ∈ Finset.range (R + 1), transferSectorCoefficient L ε ζ n r

/-- Exact scalar envelope, uniform on |Im ζ|≤Z and εn≤M. -/
def transferSectorMajorant (Z M : ℝ) (r : ℕ) : ℝ :=
  (2 * Real.exp (L * Z / 2)) * factorialTransferBound 0 (L * M) r

lemma transferSectorMajorant_nonneg (Z : ℝ) {M : ℝ} (hM : 0 ≤ M) (r : ℕ) :
    0 ≤ transferSectorMajorant L Z M r := by
  unfold transferSectorMajorant
  exact mul_nonneg (by positivity)
    (factorialTransferBound_nonneg 0 (mul_nonneg (Fact.out : 0 < L).le hM) r)

lemma summable_transferSectorMajorant (Z : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Summable (transferSectorMajorant L Z M) :=
  (summable_factorial_transfer_bound (L * M)
    (mul_nonneg (Fact.out : 0 < L).le hM) 0).mul_left _

/-- The source Q1-011 bound and Q1-004 estimate, with no r≤n assumption. -/
theorem norm_transferSectorCoefficient_le (ε : ℝ) (he : 0 < ε) (ζ : ℂ)
    (n r : ℕ) {M Z : ℝ} (hM : 0 ≤ M) (hm : ε * (n : ℝ) ≤ M)
    (hζ : |ζ.im| ≤ Z) :
    ‖transferSectorCoefficient L ε ζ n r‖ ≤ transferSectorMajorant L Z M r := by
  have hL : 0 ≤ L := (Fact.out : 0 < L).le
  have hexp : Real.exp (L * |ζ.im| / 2) ≤ Real.exp (L * Z / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hζ hL) (by norm_num))
  by_cases hr : r = 0
  · subst r
    have hscalar : ‖transferVacuumScalar L ζ‖ ≤ 2 * Real.exp (L * Z / 2) :=
      (transferVacuumScalar_norm_le hL ζ).trans
        (mul_le_mul_of_nonneg_left hexp (by norm_num : (0 : ℝ) ≤ 2))
    have hzero : transferSectorMajorant L Z M 0 = 2 * Real.exp (L * Z / 2) := by
      simp [transferSectorMajorant, factorialTransferBound]
    rw [transferSectorCoefficient_zero, hzero]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    change ‖transferVacuumScalar L ζ • v‖ ≤ (2 * Real.exp (L * Z / 2)) * ‖v‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hscalar (norm_nonneg v)
  · rw [transferSectorCoefficient_pos L ε ζ n hr]
    have hw := wickNumber_norm_le (volume : Measure (AddCircle L)) ε
      (transferCoefficientOperator L ζ r) (n := n) he
    have hA : ‖transferCoefficientOperator L ζ r‖ ≤
        2 * Real.exp (L * Z / 2) * L ^ r / Real.sqrt ((2 * r).factorial : ℝ) := by
      calc
        _ ≤ 2 * Real.exp (L * |ζ.im| / 2) * L ^ r /
            Real.sqrt ((2 * r).factorial : ℝ) :=
          (norm_transferCoefficientOperator_le_kernel L ζ r).trans
            (norm_transferCoefficientKernelL2_le_factorial hL ζ r)
        _ ≤ _ := by gcongr
    calc
      _ ≤ (ε * (n : ℝ)) ^ r * ‖transferCoefficientOperator L ζ r‖ := hw.1.trans hw.2
      _ ≤ M ^ r * ‖transferCoefficientOperator L ζ r‖ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (mul_nonneg he.le (Nat.cast_nonneg n)) hm r)
          (ContinuousLinearMap.opNorm_nonneg _)
      _ ≤ M ^ r * (2 * Real.exp (L * Z / 2) * L ^ r /
          Real.sqrt ((2 * r).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hA (pow_nonneg hM r)
      _ = _ := by simp only [transferSectorMajorant, factorialTransferBound, pow_zero,
        one_mul, mul_pow]; ring

/-- Coefficient series are summable because all degrees above n vanish. -/
lemma summable_transferSectorCoefficient (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    Summable (transferSectorCoefficient L ε ζ n) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro r hr
  apply transferSectorCoefficient_of_lt L ε ζ
  simp only [Finset.mem_range, not_lt] at hr
  omega

/-- The convergent auxiliary infinite series is exactly the defined finite sum. -/
lemma tsum_transferSectorCoefficient (ε : ℝ) (ζ : ℂ) (n : ℕ) :
    (∑' r : ℕ, transferSectorCoefficient L ε ζ n r) = quantumTransferSector L ε ζ n := by
  apply tsum_eq_sum
  intro r hr
  apply transferSectorCoefficient_of_lt L ε ζ
  simp only [Finset.mem_range, not_lt] at hr
  omega

/-- Pure finite-support algebra, with no operator-space topology conversion. -/
private theorem finite_support_sub_prefix_eq_sum_shift {E : Type*} [AddCommGroup E]
    (f : ℕ → E) (N K : ℕ) (hf : ∀ r, N ≤ r → f r = 0) :
    (∑ r ∈ Finset.range N, f r) - (∑ r ∈ Finset.range K, f r) =
      ∑ r ∈ Finset.range N, f (r + K) := by
  have hc : (∑ r ∈ Finset.range (K + N), f r) = ∑ r ∈ Finset.range N, f r :=
    Finset.eventually_constant_sum hf (by omega)
  have hs : (∑ r ∈ Finset.range K, f r) + (∑ r ∈ Finset.range N, f (r + K)) =
      ∑ r ∈ Finset.range N, f r := by
    have hsplit := (Finset.sum_range_add f K N).symm
    have hshift : (∑ r ∈ Finset.range N, f (K + r)) =
        ∑ r ∈ Finset.range N, f (r + K) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [Nat.add_comm K r]
    rw [hshift] at hsplit
    exact hsplit.trans hc
  exact (eq_sub_iff_add_eq.mpr ((add_comm _ _).trans hs)).symm

private theorem quantumTransferSector_sub_truncation_eq_finiteTail
    (ε : ℝ) (ζ : ℂ) (n R : ℕ) :
    quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R =
      ∑ r ∈ Finset.range (n + 1), transferSectorCoefficient L ε ζ n (r + (R + 1)) := by
  apply finite_support_sub_prefix_eq_sum_shift (transferSectorCoefficient L ε ζ n)
    (n + 1) (R + 1)
  intro r hr
  exact transferSectorCoefficient_of_lt L ε ζ (by omega)

/-- Actual operator difference equals its actual coefficient tail. -/
lemma quantumTransferSector_sub_truncation (ε : ℝ) (ζ : ℂ) (n R : ℕ) :
    quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R =
      ∑' r : ℕ, transferSectorCoefficient L ε ζ n (r + (R + 1)) := by
  have ht : (∑' r : ℕ, transferSectorCoefficient L ε ζ n (r + (R + 1))) =
      ∑ r ∈ Finset.range (n + 1), transferSectorCoefficient L ε ζ n (r + (R + 1)) := by
    apply tsum_eq_sum
    intro r hr
    apply transferSectorCoefficient_of_lt L ε ζ
    simp only [Finset.mem_range, not_lt] at hr
    omega
  exact (quantumTransferSector_sub_truncation_eq_finiteTail L ε ζ n R).trans ht.symm

/-- Finite operator triangle inequality in the direct CLM frame.
The pointwise norm inequality is proved in the abstract target vector space,
so no direct/derived operator-space topology is compared. -/
private theorem finiteOpNorm_sum_le {ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) (A : ι → E →L[ℂ] F) :
    ‖∑ i ∈ s, A i‖ ≤ ∑ i ∈ s, ‖A i‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg (fun i hi => ContinuousLinearMap.opNorm_nonneg (A i)))
  intro x
  rw [ContinuousLinearMap.sum_apply]
  calc
    ‖∑ i ∈ s, A i x‖ ≤ ∑ i ∈ s, ‖A i x‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ s, ‖A i‖ * ‖x‖ := Finset.sum_le_sum (fun i hi => (A i).le_opNorm x)
    _ = (∑ i ∈ s, ‖A i‖) * ‖x‖ := by rw [Finset.sum_mul]

/-- Uniform norm bound on every mass-bounded sector. -/
theorem norm_quantumTransferSector_le (ε : ℝ) (he : 0 < ε) (ζ : ℂ)
    (n : ℕ) {M Z : ℝ} (hM : 0 ≤ M) (hm : ε * (n : ℝ) ≤ M) (hζ : |ζ.im| ≤ Z) :
    ‖quantumTransferSector L ε ζ n‖ ≤ ∑' r : ℕ, transferSectorMajorant L Z M r := by
  calc
    ‖quantumTransferSector L ε ζ n‖ ≤
        ∑ r ∈ Finset.range (n + 1), ‖transferSectorCoefficient L ε ζ n r‖ :=
      finiteOpNorm_sum_le
        (E := SymmetricSector (volume : Measure (AddCircle L)) n)
        (F := SymmetricSector (volume : Measure (AddCircle L)) n)
        (Finset.range (n + 1)) (transferSectorCoefficient L ε ζ n)
    _ ≤ ∑ r ∈ Finset.range (n + 1), transferSectorMajorant L Z M r :=
      Finset.sum_le_sum (fun r hr => norm_transferSectorCoefficient_le L ε he ζ n r hM hm hζ)
    _ ≤ ∑' r : ℕ, transferSectorMajorant L Z M r :=
      Summable.sum_le_tsum (Finset.range (n + 1))
        (fun r hr => transferSectorMajorant_nonneg L Z hM r)
        (summable_transferSectorMajorant L Z hM)

/-- Exact factorial tail bound, with the omitted range r>R. -/
theorem norm_quantumTransferSector_tail_le (ε : ℝ) (he : 0 < ε) (ζ : ℂ)
    (n R : ℕ) {M Z : ℝ} (hM : 0 ≤ M) (hm : ε * (n : ℝ) ≤ M) (hζ : |ζ.im| ≤ Z) :
    ‖quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R‖ ≤
      (2 * Real.exp (L * Z / 2)) * factorialTransferTail 0 (L * M) (R + 1) := by
  have hmaj : Summable (fun r => transferSectorMajorant L Z M (r + (R + 1))) :=
    (summable_nat_add_iff (R + 1)).2 (summable_transferSectorMajorant L Z hM)
  have hs : (∑' r : ℕ, transferSectorMajorant L Z M (r + (R + 1))) =
      (2 * Real.exp (L * Z / 2)) * factorialTransferTail 0 (L * M) (R + 1) := by
    simp only [transferSectorMajorant, factorialTransferTail, tsum_mul_left]
  have hv := congrArg
    (fun A : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n => ‖A‖)
    (quantumTransferSector_sub_truncation_eq_finiteTail L ε ζ n R)
  calc
    _ = ‖∑ r ∈ Finset.range (n + 1),
        transferSectorCoefficient L ε ζ n (r + (R + 1))‖ := hv
    _ ≤ ∑ r ∈ Finset.range (n + 1),
        ‖transferSectorCoefficient L ε ζ n (r + (R + 1))‖ :=
      finiteOpNorm_sum_le
        (E := SymmetricSector (volume : Measure (AddCircle L)) n)
        (F := SymmetricSector (volume : Measure (AddCircle L)) n)
        (Finset.range (n + 1))
        (fun r => transferSectorCoefficient L ε ζ n (r + (R + 1)))
    _ ≤ ∑ r ∈ Finset.range (n + 1), transferSectorMajorant L Z M (r + (R + 1)) :=
      Finset.sum_le_sum (fun r hr => norm_transferSectorCoefficient_le L ε he ζ n _ hM hm hζ)
    _ ≤ ∑' r : ℕ, transferSectorMajorant L Z M (r + (R + 1)) :=
      Summable.sum_le_tsum (Finset.range (n + 1))
        (fun r hr => transferSectorMajorant_nonneg L Z hM (r + (R + 1))) hmaj
    _ = _ := hs

/-- The scalar tail bound tends to zero independently of ε and n. -/
theorem tendsto_transferSector_tail_bound (Z : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    Tendsto (fun R : ℕ => (2 * Real.exp (L * Z / 2)) *
      factorialTransferTail 0 (L * M) (R + 1)) atTop (𝓝 0) := by
  have h := (tendsto_factorialTransferTail (L * M)
    (mul_nonneg (Fact.out : 0 < L).le hM) 0).comp (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def, mul_zero] using tendsto_const_nhds.mul h

/-- Uniform source tail assertion on mass-bounded sectors and a fixed spectral strip.
Only scalar norms share a carrier as n varies; no whole-Fock operator is asserted. -/
theorem quantumTransfer_uniform_tail {M : ℝ} (hM : 0 ≤ M) (Z : ℝ) :
    ∀ δ > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ε * (n : ℝ) ≤ M → ∀ ζ : ℂ, |ζ.im| ≤ Z →
      ‖quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R‖ < δ := by
  intro δ hδ
  have h := (tendsto_order.1 (tendsto_transferSector_tail_bound L Z hM)).2 δ hδ
  obtain ⟨R₀, hR₀⟩ := Filter.eventually_atTop.1 h
  refine ⟨R₀, fun R hR ε he n hm ζ hζ => ?_⟩
  exact (norm_quantumTransferSector_tail_le L ε he ζ n R hM hm hζ).trans_lt (hR₀ R hR)

/-- Fixed-spectrum uniform boundedness in exactly the source mass constraint. -/
theorem quantumTransfer_uniform_bound (ζ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ε * (n : ℝ) ≤ M → ‖quantumTransferSector L ε ζ n‖ ≤ B := by
  refine ⟨∑' r : ℕ, transferSectorMajorant L |ζ.im| M r,
    tsum_nonneg (transferSectorMajorant_nonneg L |ζ.im| hM), ?_⟩
  intro ε he n hm
  exact norm_quantumTransferSector_le L ε he ζ n hM hm le_rfl

/-- Compact spectral sets admit a single spectral-strip envelope, including
empty sets, without asserting compactness of any infinite-dimensional ball. -/
theorem quantumTransfer_uniform_tail_on_compact {M : ℝ} (hM : 0 ≤ M)
    (K : Set ℂ) (hK : IsCompact K) :
    ∀ δ > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ε * (n : ℝ) ≤ M → ∀ ζ ∈ K,
      ‖quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R‖ < δ := by
  have hf : ContinuousOn (fun ζ : ℂ => |ζ.im|) K := Complex.continuous_im.abs.continuousOn
  obtain ⟨Z, hZ⟩ := bddAbove_def.mp (hK.bddAbove_image hf)
  intro δ hδ
  obtain ⟨R₀, hR₀⟩ := quantumTransfer_uniform_tail L hM Z δ hδ
  refine ⟨R₀, fun R hR ε he n hm ζ hζ => ?_⟩
  exact hR₀ R hR ε he n hm ζ (hZ _ (Set.mem_image_of_mem _ hζ))

/-- The operator norm also stays uniformly bounded on a compact spectral set. -/
theorem quantumTransfer_uniform_bound_on_compact {M : ℝ} (hM : 0 ≤ M)
    (K : Set ℂ) (hK : IsCompact K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ε * (n : ℝ) ≤ M → ∀ ζ ∈ K, ‖quantumTransferSector L ε ζ n‖ ≤ B := by
  have hf : ContinuousOn (fun ζ : ℂ => |ζ.im|) K := Complex.continuous_im.abs.continuousOn
  obtain ⟨Z, hZ⟩ := bddAbove_def.mp (hK.bddAbove_image hf)
  refine ⟨∑' r : ℕ, transferSectorMajorant L Z M r,
    tsum_nonneg (transferSectorMajorant_nonneg L Z hM), ?_⟩
  intro ε he n hm ζ hζ
  exact norm_quantumTransferSector_le L ε he ζ n hM hm (hZ _ (Set.mem_image_of_mem _ hζ))

/-- The exact displayed source tail at a fixed spectral parameter. -/
theorem norm_quantumTransferSector_tail_le_fixed (ε : ℝ) (he : 0 < ε) (ζ : ℂ)
    (n R : ℕ) {M : ℝ} (hM : 0 ≤ M) (hm : ε * (n : ℝ) ≤ M) :
    ‖quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R‖ ≤
      (2 * Real.exp (L * |ζ.im| / 2)) * factorialTransferTail 0 (L * M) (R + 1) :=
  norm_quantumTransferSector_tail_le L ε he ζ n R hM hm le_rfl

/-- Q1-012 at a fixed spectral parameter: one cutoff controls all ε,n with εn≤M. -/
theorem quantumTransfer_uniform_tail_fixed (ζ : ℂ) {M : ℝ} (hM : 0 ≤ M) :
    ∀ δ > 0, ∃ R₀ : ℕ, ∀ R ≥ R₀, ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      ε * (n : ℝ) ≤ M →
      ‖quantumTransferSector L ε ζ n - quantumTransferSectorTruncation L ε ζ n R‖ < δ := by
  intro δ hδ
  obtain ⟨R₀, hR₀⟩ := quantumTransfer_uniform_tail L hM |ζ.im| δ hδ
  exact ⟨R₀, fun R hR ε he n hm => hR₀ R hR ε he n hm ζ le_rfl⟩

end LiebLiniger.FixedPeriod.Quantum
