/-
Batch005 E5 (completeness) statement skeleton, Part 4 of 16 (support-only, not rooted, no node credit).
Pieces: 0013-312, 0013-313, 0013-315, 0013-326, 0013-327, 0013-358.
`E5Statements.lean` (monolithic reference) is NOT imported: it declares the same `LLFPB4_B5_*` names as the parts.
Auxiliary lemmas must be named `LLFPB5_aux_E5P4_*` and wrapped in `-- AUX-BEGIN <name>` / `-- AUX-END` markers.
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationLabels
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.FockSpace
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part09
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamN
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_014OpEigenbasis

noncomputable section
open scoped BigOperators ComplexConjugate InnerProductSpace Topology NNReal
open MeasureTheory Filter
open LiebLiniger.FixedPeriod.EXT.HamN
universe u
namespace LiebLiniger.FixedPeriod.Quantum

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

-- B4-0013-312
-- AUX-BEGIN LLFPB4_B5_positive_compact_eigenbasis
theorem LLFPB5_aux_E5P4_repr_apply {ι : Type*} (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (μ : ι → ℝ) (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (v : H) (j : ι) :
    b.repr (R v) j = (μ j : ℂ) * b.repr v j := by
  classical
  have h2 : HasSum (fun i => b.repr v i • R (b i)) (R v) := by
    simpa only [map_smul] using (b.hasSum_repr v).mapL R
  have h3 : HasSum (fun i => inner ℂ (b j) (b.repr v i • R (b i))) (inner ℂ (b j) (R v)) :=
    h2.mapL (innerSL ℂ (b j))
  have h4 : ∀ i, inner ℂ (b j) (b.repr v i • R (b i)) =
      if i = j then (μ j : ℂ) * b.repr v j else 0 := by
    intro i
    rw [he i, inner_smul_right, inner_smul_right, (orthonormal_iff_ite.1 b.orthonormal) j i]
    by_cases hij : i = j
    · subst hij; simp [mul_comm]
    · simp [hij, Ne.symm hij]
  rw [HilbertBasis.repr_apply_apply]
  have h5 : HasSum (fun i => inner ℂ (b j) (b.repr v i • R (b i))) ((μ j : ℂ) * b.repr v j) := by
    simp only [h4]
    exact hasSum_ite_eq j _
  exact h3.unique h5
-- AUX-END
theorem LLFPB4_B5_positive_compact_eigenbasis
    (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (hs : R.IsSymmetric)
    (hp : ∀ x : H, 0 ≤ (inner ℂ x (R x)).re)
    (hi : Function.Injective R) :
    ∃ (ι : Type u) (b : HilbertBasis ι ℂ H) (μ : ι → ℝ),
      (∀ i, 0 < μ i) ∧ (∀ i, R (b i) = (μ i : ℂ) • b i) := by
  obtain ⟨ι, b, p, hp'⟩ := LLFP_A_014RelEntropy.exists_hilbertEigenbasis_of_compact R hc hs
  have hnorm : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  have hinner : ∀ i, inner ℂ (b i) (R (b i)) = p i := by
    intro i
    rw [hp', inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hreal : ∀ i, p i = ((p i).re : ℂ) := by
    intro i
    have h1 : inner ℂ (R (b i)) (b i) = inner ℂ (b i) (R (b i)) := hs (b i) (b i) |>.symm ▸ rfl
    have h2 : inner ℂ (R (b i)) (b i) = (starRingEnd ℂ) (p i) := by
      rw [hp', inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    have : (starRingEnd ℂ) (p i) = p i := by rw [← h2, h1, hinner]
    exact (Complex.conj_eq_iff_re.1 this).symm
  have hpos : ∀ i, 0 < (p i).re := by
    intro i
    have h0 : 0 ≤ (p i).re := by
      have := hp (b i)
      rwa [hinner] at this
    rcases h0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : p i = 0 := by rw [hreal i, ← h]; simp
      have hR0 : R (b i) = 0 := by rw [hp', this, zero_smul]
      have : b i = 0 := hi (by rw [hR0, map_zero])
      have := hnorm i
      rw [‹b i = 0›, norm_zero] at this
      exact zero_ne_one this
  exact ⟨ι, b, fun i => (p i).re, hpos, fun i => by rw [hp' i, ← hreal i]⟩

-- B4-0013-313
theorem LLFPB4_B5_finite_above_positive_threshold
    {ι : Type*} (R : H →L[ℂ] H) (hc : IsCompactOperator R)
    (v : ι → H) (hv : Orthonormal ℂ v) (μ : ι → ℝ)
    (he : ∀ i, R (v i) = (μ i : ℂ) • v i)
    (δ : ℝ) (hδ : 0 < δ) :
    Set.Finite {i : ι | δ ≤ μ i} := by
  classical
  obtain ⟨K, hK, hKn⟩ := hc
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hKn
  set S := {i : ι | δ ≤ μ i} with hS
  set η : ℝ := ρ * δ / 2 with hη
  have hη0 : 0 < η := by positivity
  set c : ℂ := ((ρ / 2 : ℝ) : ℂ) with hc
  -- the points R (c • v i), i ∈ S, lie in K and are η-separated
  have hmem : ∀ i ∈ S, R (c • v i) ∈ K := by
    intro i _
    apply hball
    rw [mem_ball_zero_iff, norm_smul, hv.1 i, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hf : ∀ i, R (c • v i) = ((ρ / 2 * μ i : ℝ) : ℂ) • v i := by
    intro i
    rw [map_smul, he, smul_smul, hc]
    push_cast
    rfl
  have hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → η ≤ dist (R (c • v i)) (R (c • v j)) := by
    intro i hi j hj hij
    rw [dist_eq_norm, hf, hf]
    have hnsq : ‖((ρ / 2 * μ i : ℝ) : ℂ) • v i - ((ρ / 2 * μ j : ℝ) : ℂ) • v j‖ ^ 2 =
        (ρ / 2 * μ i) ^ 2 + (ρ / 2 * μ j) ^ 2 := by
      have horth : inner ℂ (v i) (v j) = 0 := hv.2 hij
      rw [@norm_sub_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right, horth]
      simp [hv.1 i, hv.1 j, mul_pow, div_pow, sq_abs]
    have hρ2 : 0 ≤ ρ / 2 := by positivity
    have hi' : δ ≤ μ i := hi
    have hlow : η ^ 2 ≤ (ρ / 2 * μ i) ^ 2 + (ρ / 2 * μ j) ^ 2 := by
      have : ρ / 2 * δ ≤ ρ / 2 * μ i := mul_le_mul_of_nonneg_left hi' hρ2
      have h2 : η ≤ ρ / 2 * μ i := by rw [hη]; linarith
      nlinarith [sq_nonneg (ρ / 2 * μ j)]
    exact le_of_sq_le_sq (by rw [hnsq]; exact hlow) (norm_nonneg _)
  -- total boundedness of K gives finitely many η/2-balls covering it
  obtain ⟨t, htfin, hcover⟩ := Metric.totallyBounded_iff.1 hK.totallyBounded (η / 2) (by positivity)
  have hchoose : ∀ i : S, ∃ y ∈ t, R (c • v i) ∈ Metric.ball y (η / 2) := by
    intro i
    have := hcover (hmem i.1 i.2)
    simpa using this
  choose g hgt hgball using hchoose
  have hinj : Function.Injective (fun i : S => (⟨g i, hgt i⟩ : t)) := by
    intro i j hij
    by_contra hne
    have hne' : (i : ι) ≠ j := fun h => hne (Subtype.ext h)
    have hgij : g i = g j := congrArg Subtype.val hij
    have h1 := hgball i
    have h2 := hgball j
    rw [hgij] at h1
    have := dist_triangle_right (R (c • v i)) (R (c • v j)) (g j)
    have hs := hsep i i.2 j j.2 hne'
    rw [Metric.mem_ball] at h1 h2
    linarith
  have : Finite t := htfin.to_subtype
  have : Finite S := Finite.of_injective _ hinj
  exact Set.toFinite S

-- B4-0013-315
theorem LLFPB4_B5_subspace_meets_finite_orthogonal
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (r : ℕ) (v : Fin r → H) (hd : r < Module.finrank ℂ V) :
    ∃ x : H, x ∈ V ∧ x ≠ 0 ∧ ∀ i : Fin r, inner ℂ (v i) x = 0 := by
  classical
  let f : V →ₗ[ℂ] (Fin r → ℂ) :=
    LinearMap.pi (fun i => ((innerSL ℂ (v i)).toLinearMap).comp V.subtype)
  have hlt : Module.finrank ℂ (Fin r → ℂ) < Module.finrank ℂ V := by
    simpa using hd
  have hker : LinearMap.ker f ≠ ⊥ := f.ker_ne_bot_of_finrank_lt hlt
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  refine ⟨x, x.2, fun h => hx0 (Subtype.ext h), fun i => ?_⟩
  have := congrFun (LinearMap.mem_ker.1 hx) i
  simpa [f] using this

-- B4-0013-326
noncomputable def LLFPB4_B5_finiteProjection {ι : Type*} [Fintype ι]
    (u : ι → H) (x : H) : H :=
  ∑ i, (inner ℂ (u i) x) • u i

theorem LLFPB4_B5_finiteProjection_mem {ι : Type*} [Fintype ι]
    (u : ι → H) (x : H) :
    LLFPB4_B5_finiteProjection u x ∈ Submodule.span ℂ (Set.range u) := by
  unfold LLFPB4_B5_finiteProjection
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem LLFPB4_B5_finiteProjection_orthogonal {ι : Type*} [Fintype ι]
    (u : ι → H) (hu : Orthonormal ℂ u) (x : H) (i : ι) :
    inner ℂ (u i) (x - LLFPB4_B5_finiteProjection u x) = 0 := by
  classical
  unfold LLFPB4_B5_finiteProjection
  rw [inner_sub_right, hu.inner_right_fintype (fun j => inner ℂ (u j) x) i, sub_self]

theorem LLFPB4_B5_finiteProjection_eq_self {ι : Type*} [Fintype ι]
    (u : ι → H) (hu : Orthonormal ℂ u) (x : H)
    (hx : x ∈ Submodule.span ℂ (Set.range u)) :
    LLFPB4_B5_finiteProjection u x = x := by
  classical
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, hc⟩ := hx
  unfold LLFPB4_B5_finiteProjection
  have hco : ∀ j, inner ℂ (u j) x = c j := by
    intro j
    rw [← hc]
    exact hu.inner_right_fintype c j
  simp only [hco]
  exact hc

-- B4-0013-327
theorem LLFPB4_B5_orthonormal_count_le_finrank
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (r : ℕ) (u : Fin r → H) (hu : Orthonormal ℂ u)
    (hV : ∀ i, u i ∈ V) :
    r ≤ Module.finrank ℂ V := by
  classical
  have hli : LinearIndependent ℂ (fun i => (⟨u i, hV i⟩ : V)) :=
    LinearIndependent.of_comp V.subtype hu.linearIndependent
  simpa using hli.fintype_card_le_finrank

theorem LLFPB4_B5_missing_dimension
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (r : ℕ) (u : Fin r → H) (hu : Orthonormal ℂ u)
    (hV : ∀ i, u i ∈ V) :
    Module.finrank ℂ (V ⊓ (Submodule.span ℂ (Set.range u))ᗮ : Submodule ℂ H) =
      Module.finrank ℂ V - r := by
  classical
  set U := Submodule.span ℂ (Set.range u) with hU
  have hUV : U ≤ V := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hV i)
  have hfU : Module.finrank ℂ U = r := by
    simpa using finrank_span_eq_card hu.linearIndependent
  have h := Submodule.finrank_add_inf_finrank_orthogonal hUV
  rw [inf_comm V Uᗮ]
  omega

theorem LLFPB4_B5_missing_dimension_pos_iff
    (V : Submodule ℂ H) [FiniteDimensional ℂ V]
    (r : ℕ) (u : Fin r → H) (hu : Orthonormal ℂ u)
    (hV : ∀ i, u i ∈ V) :
    r < Module.finrank ℂ V ↔
      ∃ x : H, x ∈ V ∧ ‖x‖ = 1 ∧ ∀ i, inner ℂ (u i) x = 0 := by
  classical
  constructor
  · intro hr
    obtain ⟨x, hxV, hx0, hxo⟩ := LLFPB4_B5_subspace_meets_finite_orthogonal V r u hr
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
    refine ⟨((‖x‖ : ℝ) : ℂ)⁻¹ • x, V.smul_mem _ hxV, ?_, fun i => ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact inv_mul_cancel₀ hn
    · rw [inner_smul_right, hxo i, mul_zero]
  · rintro ⟨x, hxV, hx1, hxo⟩
    have hle := LLFPB4_B5_orthonormal_count_le_finrank V r u hu hV
    have hdim := LLFPB4_B5_missing_dimension V r u hu hV
    set U := Submodule.span ℂ (Set.range u) with hU
    have hxU : x ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro y hy
      rw [hU, Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, rfl⟩ := hy
      rw [sum_inner]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [inner_smul_left, hxo i, mul_zero]
    have : FiniteDimensional ℂ ↥(V ⊓ Uᗮ) := Submodule.finiteDimensional_of_le inf_le_left
    have hne : (V ⊓ Uᗮ) ≠ ⊥ := by
      intro hbot
      have hx : x ∈ V ⊓ Uᗮ := ⟨hxV, hxU⟩
      rw [hbot] at hx
      have : x = 0 := hx
      rw [this, norm_zero] at hx1
      exact zero_ne_one hx1
    have hpos : Module.finrank ℂ ↥(V ⊓ Uᗮ) ≠ 0 := fun h => hne (Submodule.finrank_eq_zero.1 h)
    omega

-- B4-0013-358
theorem LLFPB4_B5_diagonal_quadratic_expansion
    {ι : Type*} (R : H →L[ℂ] H) (b : HilbertBasis ι ℂ H)
    (μ : ι → ℝ) (he : ∀ i, R (b i) = (μ i : ℂ) • b i) (x : H) :
    Summable (fun i => |μ i| * ‖b.repr x i‖ ^ 2) ∧
      (inner ℂ x (R x)).re = ∑' i, μ i * ‖b.repr x i‖ ^ 2 := by
  classical
  have hbound : ∀ i, |μ i| ≤ ‖R‖ := by
    intro i
    have h1 : ‖R (b i)‖ ≤ ‖R‖ * ‖b i‖ := R.le_opNorm _
    rw [he i, norm_smul, b.orthonormal.1 i, Complex.norm_real, Real.norm_eq_abs] at h1
    simpa using h1
  have hx2 : HasSum (fun i => ‖b.repr x i‖ ^ 2) (‖x‖ ^ 2) := by
    have h := (b.hasSum_inner_mul_inner x x)
    have hre := Complex.hasSum_re h
    convert hre using 1
    · funext i
      rw [HilbertBasis.repr_apply_apply]
      have : inner ℂ x (b i) = (starRingEnd ℂ) (inner ℂ (b i) x) := (inner_conj_symm _ _).symm
      rw [this, Complex.conj_mul']
      simp [← Complex.ofReal_pow]
    · rw [inner_self_eq_norm_sq_to_K]
      simp [sq, Complex.mul_re]
  have hsum : Summable (fun i => |μ i| * ‖b.repr x i‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun i => by positivity)
      (fun i => mul_le_mul_of_nonneg_right (hbound i) (sq_nonneg _)) (hx2.summable.mul_left ‖R‖)
  refine ⟨hsum, ?_⟩
  have h := b.hasSum_inner_mul_inner x (R x)
  have hre := Complex.hasSum_re h
  have heq : (fun i => (inner ℂ x (b i) * inner ℂ (b i) (R x)).re) =
      fun i => μ i * ‖b.repr x i‖ ^ 2 := by
    funext i
    have h1 : inner ℂ (b i) (R x) = (μ i : ℂ) * b.repr x i := by
      rw [← HilbertBasis.repr_apply_apply]
      exact LLFPB5_aux_E5P4_repr_apply R b μ he x i
    have h2 : inner ℂ x (b i) = (starRingEnd ℂ) (b.repr x i) := by
      rw [HilbertBasis.repr_apply_apply]; exact (inner_conj_symm _ _).symm
    rw [h1, h2]
    have : (starRingEnd ℂ) (b.repr x i) * ((μ i : ℂ) * b.repr x i) =
        ((μ i * ‖b.repr x i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.conj_mul' ]
      ring
    rw [this, Complex.ofReal_re]
  rw [heq] at hre
  exact hre.tsum_eq.symm

end LiebLiniger.FixedPeriod.Quantum
