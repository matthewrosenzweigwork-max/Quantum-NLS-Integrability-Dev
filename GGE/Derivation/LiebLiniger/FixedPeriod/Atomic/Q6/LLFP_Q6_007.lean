import LiebLiniger.FixedPeriod.Atomic.Q6.LLFP_Q6_007Reduction

/-! LLFP-Q6-007, frozen source lines 1193-1199 (`fld:eq:traces`): the factorial
`k`-body reduced density and its Wick duality.

`kBodyReducedDensity μ k N ψ` is `(N)_k` times the partial trace over the last
`N-k` particles of `|ψ><ψ|` (source line 136-140: kernel
`<Ψ, a†(y₁)…a†(y_k) a(x_k)…a(x₁) Ψ>`, whose trace is `(N)_k`), and is the zero
operator when `N < k` (then `a(x_k)…a(x₁)ψ = 0`). The partial trace is the
nuclear synthesis of the right partial bras of the spatial Hilbert tensor
realization of `ψ`; it is shown independent of the environment basis. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped BigOperators InnerProductSpace TensorProduct ENNReal ComplexOrder
namespace LiebLiniger.FixedPeriod.Q6007
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.TraceCompression

universe u

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- A fixed Hilbert basis of the environment `L²(X^m)` (only used to name the reduced
operator; independence of the choice is `reducedOperator_basis_independent`). -/
def environmentSet (m : ℕ) : Set (ProductL2 μ (Fin m)) :=
  (exists_hilbertBasis ℂ (ProductL2 μ (Fin m))).choose

def environmentBasis (m : ℕ) :
    HilbertBasis (environmentSet μ m) ℂ (ProductL2 μ (Fin m)) :=
  (exists_hilbertBasis ℂ (ProductL2 μ (Fin m))).choose_spec.choose

/-- Unnormalized `k`-body partial trace of `|ψ><ψ|` over the last `m` particles. -/
def partialTraceOperator (k m : ℕ) (ψ : SymmetricSector μ (k + m)) :
    SymmetricSector μ k →L[ℂ] SymmetricSector μ k :=
  reducedOperator μ k m (environmentBasis μ m) ψ

/-- The `k`-body reduced density of an `N`-particle vector with factorial
normalization: `(N)_k · Tr_{N-k} |ψ><ψ|`, and `0` for `N < k`. -/
def kBodyReducedDensity (k N : ℕ) (ψ : SymmetricSector μ N) :
    SymmetricSector μ k →L[ℂ] SymmetricSector μ k :=
  if h : k ≤ N then
    ((N.descFactorial k : ℝ) : ℂ) •
      partialTraceOperator μ k (N - k) (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ)
  else 0

theorem kBodyReducedDensity_of_lt (k N : ℕ) (ψ : SymmetricSector μ N) (h : N < k) :
    kBodyReducedDensity μ k N ψ = 0 := by
  simp only [kBodyReducedDensity, dif_neg (Nat.not_le.mpr h)]

theorem kBodyReducedDensity_of_le (k N : ℕ) (ψ : SymmetricSector μ N) (h : k ≤ N) :
    kBodyReducedDensity μ k N ψ = ((N.descFactorial k : ℝ) : ℂ) •
      partialTraceOperator μ k (N - k) (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ) := by
  simp only [kBodyReducedDensity, dif_pos h]

/-- Diagonal trace test of a rank-one observable gives the matrix element of a positive
operator, on any Hilbert basis. -/
theorem hasSum_rankOne_pair {ι : Type*} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ι ℂ H)
    (ρ : H →L[ℂ] H) (hρ : ρ.IsPositive) (x y : H) :
    HasSum (fun a => inner ℂ (b a) (InnerProductSpace.rankOne ℂ x y (ρ (b a))))
      (inner ℂ y (ρ x)) := by
  have h := b.hasSum_inner_mul_inner (ρ y) x
  convert h using 1
  · funext a
    rw [InnerProductSpace.rankOne_apply, inner_smul_right,
      ← hρ.inner_left_eq_inner_right y (b a)]
  · rw [hρ.inner_left_eq_inner_right]

/-- The reduced operator does not depend on the environment basis: bounded-observable
duality against all rank-one tests determines it. -/
theorem reducedOperator_basis_independent {κ κ' : Type*} (k m : ℕ)
    (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m))) (c' : HilbertBasis κ' ℂ (ProductL2 μ (Fin m)))
    (ψ : SymmetricSector μ (k + m)) :
    reducedOperator μ k m c ψ = reducedOperator μ k m c' ψ := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (SymmetricSector μ k)
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  have h1 := (reducedOperator_trace_duality μ k m c ψ b (InnerProductSpace.rankOne ℂ x y))
  have h2 := (reducedOperator_trace_duality μ k m c' ψ b (InnerProductSpace.rankOne ℂ x y))
  have e1 := hasSum_rankOne_pair b _ (reducedOperator_isPositive μ k m c ψ) x y
  have e2 := hasSum_rankOne_pair b _ (reducedOperator_isPositive μ k m c' ψ) x y
  have := (e1.unique h1).trans (h2.unique e2)
  exact this

/-- Trace of the unnormalized reduced operator: a convergent diagonal series with sum `‖ψ‖²`. -/
theorem reducedOperator_trace_hasSum {ι κ : Type*} (k m : ℕ)
    (c : HilbertBasis κ ℂ (ProductL2 μ (Fin m))) (ψ : SymmetricSector μ (k + m))
    (b : HilbertBasis ι ℂ (SymmetricSector μ k)) :
    HasSum (fun a => inner ℂ (b a) (reducedOperator μ k m c ψ (b a))) ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h := nuclearSynthesis_tracePair_hasSum b (reducedColumn μ k m c ψ)
    (reducedColumn_energy μ k m c ψ).summable (ContinuousLinearMap.id ℂ _)
  have hv : (∑' g, inner ℂ (reducedColumn μ k m c ψ g)
      ((ContinuousLinearMap.id ℂ (SymmetricSector μ k)) (reducedColumn μ k m c ψ g))) =
      ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hc : HasSum (fun g => ((‖reducedColumn μ k m c ψ g‖ ^ 2 : ℝ) : ℂ))
        ((‖ψ‖ ^ 2 : ℝ) : ℂ) := Complex.hasSum_ofReal.mpr (reducedColumn_energy μ k m c ψ)
    rw [← hc.tsum_eq]
    apply tsum_congr
    intro g
    rw [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K]
    simp [Complex.ofReal_pow]
  rw [hv] at h
  exact h

section Casts

theorem symmetricSectorCast_rfl (n : ℕ) (x : SymmetricSector μ n) :
    symmetricSectorCast μ (rfl : n = n) x = x := rfl

theorem symmetricSectorCast_trans {a b c : ℕ} (h₁ : a = b) (h₂ : b = c)
    (x : SymmetricSector μ a) :
    symmetricSectorCast μ h₂ (symmetricSectorCast μ h₁ x) =
      symmetricSectorCast μ (h₁.trans h₂) x := by
  subst h₁
  subst h₂
  rfl

end Casts

/-- Wick quadratic form on the `(k+m)`-sector in terms of the Q1-010 unscaled block. -/
theorem inner_unscaledWickAdded_eq (k m : ℕ)
    (A : SymmetricSector μ k →L[ℂ] SymmetricSector μ k) (ψ : SymmetricSector μ (k + m)) :
    inner ℂ ψ (unscaledWickAdded μ A m ψ) =
      inner ℂ (ψ : ProductL2 μ (Fin (k + m)))
        (fullTensorLift μ (fullSectorExtension μ A) m (ψ : ProductL2 μ (Fin (k + m)))) := by
  change inner ℂ ψ (symmetricSectorProjection μ (k + m)
    (fullTensorLift μ (fullSectorExtension μ A) m (ψ : ProductL2 μ (Fin (k + m))))) = _
  exact inner_symmetricSectorProjection_eq μ (k + m) ψ _

/-- Wick duality at the level of a `(k+m)`-particle vector, with the Q1-010 factorial
coefficient. -/
theorem wickNumberMap_inner (ε : ℝ) (k N : ℕ) (h : k ≤ N)
    (A : SymmetricSector μ k →L[ℂ] SymmetricSector μ k) (ψ : SymmetricSector μ N) :
    inner ℂ ψ (wickNumberMap μ ε A N ψ) =
      ((ε ^ k * (N.descFactorial k : ℝ) : ℝ) : ℂ) *
        inner ℂ (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ : SymmetricSector μ (k + (N - k)))
          (unscaledWickAdded μ A (N - k)
            (symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ)) := by
  have hc : LLFPSectorCandidate.wickCoefficient ε k k (k + (N - k)) =
      ε ^ k * (N.descFactorial k : ℝ) := by
    rw [Nat.add_sub_of_le h]
    exact LLFPSectorCandidate.wickCoefficient_number ε k N h
  set ψ' := symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ with hψ'
  set e₂ := symmetricSectorCast μ (show k + (N - k) = N + k - k by omega)
  set e₃ := symmetricSectorCast μ (Nat.add_sub_cancel N k)
  have hψ : ψ = e₃ (e₂ ψ') := by
    simp only [hψ', e₂, e₃, symmetricSectorCast_trans]
    rfl
  have key : ∀ y, inner ℂ ψ (e₃ (e₂ y)) = inner ℂ ψ' y := by
    intro y
    rw [hψ, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map]
  simp only [wickNumberMap, wickSectorMap, dif_pos h, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, wickSectorAdded, hc]
  rw [key]
  exact inner_smul_right (𝕜 := ℂ) ψ' _ _

theorem inner_sector_smul {n : ℕ} (c : ℂ) (x y : SymmetricSector μ n) :
    inner ℂ x (c • y) = c * inner ℂ x y := inner_smul_right x y c

/-- Real part of a convergent complex diagonal with real sum. -/
theorem hasSum_re_of_ofReal {ι : Type*} {f : ι → ℂ} {x : ℝ} (h : HasSum f (x : ℂ)) :
    HasSum (fun a => (f a).re) x := by
  have := h.mapL Complex.reCLM
  simpa using this

/-- Positivity, trace-class membership and the exact diagonal trace of the factorial
reduced density, for an arbitrary (not nec. normalized) `N`-particle vector. -/
theorem kBodyReducedDensity_trace (k N : ℕ) (ψ : SymmetricSector μ N)
    {ι : Type u} (b : HilbertBasis ι ℂ (SymmetricSector μ k)) :
    (kBodyReducedDensity μ k N ψ).IsPositive ∧
      HasSum (fun a => inner ℂ (b a) (kBodyReducedDensity μ k N ψ (b a)))
        (((N.descFactorial k : ℝ) * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
  by_cases h : k ≤ N
  · rw [kBodyReducedDensity_of_le μ k N ψ h]
    set ψ' := symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ with hψ'
    have hnorm : ‖ψ'‖ = ‖ψ‖ := LinearIsometryEquiv.norm_map _ _
    refine ⟨(reducedOperator_isPositive μ k (N - k) (environmentBasis μ (N - k)) ψ').smul_of_nonneg
      (Complex.zero_le_real.mpr (Nat.cast_nonneg _)), ?_⟩
    have h0 := (reducedOperator_trace_hasSum μ k (N - k) (environmentBasis μ (N - k)) ψ' b).mul_left
      ((N.descFactorial k : ℝ) : ℂ)
    rw [hnorm] at h0
    convert h0 using 1
    · funext a
      simp only [ContinuousLinearMap.smul_apply]
      exact inner_sector_smul μ _ _ _
    · push_cast
      ring
  · have hlt : N < k := Nat.lt_of_not_ge h
    rw [kBodyReducedDensity_of_lt μ k N ψ hlt]
    refine ⟨ContinuousLinearMap.isPositive_zero, ?_⟩
    rw [Nat.descFactorial_of_lt hlt]
    simp only [ContinuousLinearMap.zero_apply, inner_zero_right, Nat.cast_zero, zero_mul,
      Complex.ofReal_zero]
    exact hasSum_zero

/-- Wick duality for arbitrary bounded sector observables, with the source's `ε^k`. -/
theorem kBodyReducedDensity_wick_duality (ε : ℝ) (k N : ℕ) (ψ : SymmetricSector μ N)
    (A : SymmetricSector μ k →L[ℂ] SymmetricSector μ k)
    {ι : Type u} (b : HilbertBasis ι ℂ (SymmetricSector μ k)) :
    HasSum (fun a => inner ℂ (b a)
        ((A ∘L (((ε ^ k : ℝ) : ℂ) • kBodyReducedDensity μ k N ψ)) (b a)))
      (inner ℂ ψ (wickNumberMap μ ε A N ψ)) := by
  by_cases h : k ≤ N
  · rw [kBodyReducedDensity_of_le μ k N ψ h, wickNumberMap_inner μ ε k N h A ψ]
    set ψ' := symmetricSectorCast μ (Nat.add_sub_of_le h).symm ψ with hψ'
    have hd := reducedOperator_trace_duality μ k (N - k) (environmentBasis μ (N - k)) ψ' b A
    rw [← inner_unscaledWickAdded_eq] at hd
    have h0 := hd.mul_left (((ε ^ k : ℝ) : ℂ) * ((N.descFactorial k : ℝ) : ℂ))
    convert h0 using 1
    · funext a
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]
      change inner ℂ (b a) (((ε ^ k : ℝ) : ℂ) • ((N.descFactorial k : ℝ) : ℂ) •
        A (reducedOperator μ k (N - k) (environmentBasis μ (N - k)) ψ' (b a))) = _
      rw [inner_sector_smul, inner_sector_smul, mul_assoc]
    · push_cast
      ring
  · have hlt : N < k := Nat.lt_of_not_ge h
    rw [kBodyReducedDensity_of_lt μ k N ψ hlt, wickNumberMap_of_lt μ ε A hlt]
    simpa using (hasSum_zero : HasSum (fun _ : ι => (0 : ℂ)) 0)

/-- **LLFP-Q6-007** (`fld:eq:traces`, source lines 1193-1199). For a normalized
`N`-particle vector `ψ`, the `k`-body reduced density `γ = (N)_k Tr_{N-k}|ψ><ψ|`
is positive trace class on `Sym^k` with `Tr γ = (N)_k = N(N-1)…(N-k+1)` (zero when
`N < k`), and for every bounded `A` on `Sym^k` and every Hilbert basis of `Sym^k`,
`Tr(A ε^k γ) = <ψ, Wick_ε(A) ψ>`. -/
theorem llfp_Q6_007 (k N : ℕ) (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    (kBodyReducedDensity μ k N ψ).IsPositive ∧
    (∀ {ι : Type u} (b : HilbertBasis ι ℂ (SymmetricSector μ k)),
      IsTraceClass b (kBodyReducedDensity μ k N ψ) ∧
      diagonalTrace b (kBodyReducedDensity μ k N ψ) = ((N.descFactorial k : ℝ) : ℂ)) ∧
    (N < k → kBodyReducedDensity μ k N ψ = 0) ∧
    (∀ (ε : ℝ) (A : SymmetricSector μ k →L[ℂ] SymmetricSector μ k)
      {ι : Type u} (b : HilbertBasis ι ℂ (SymmetricSector μ k)),
      HasSum (fun a => inner ℂ (b a)
          ((A ∘L (((ε ^ k : ℝ) : ℂ) • kBodyReducedDensity μ k N ψ)) (b a)))
        (inner ℂ ψ (wickNumberMap μ ε A N ψ))) := by
  refine ⟨?_, ?_, kBodyReducedDensity_of_lt μ k N ψ, ?_⟩
  · obtain ⟨s, b, -⟩ := exists_hilbertBasis ℂ (SymmetricSector μ k)
    exact (kBodyReducedDensity_trace μ k N ψ b).1
  · intro ι b
    obtain ⟨hpos, hsum⟩ := kBodyReducedDensity_trace μ k N ψ b
    rw [hψ, one_pow, mul_one] at hsum
    refine ⟨isTraceClass_of_positive_diagonal b _ hpos _ (hasSum_re_of_ofReal hsum), ?_⟩
    exact hsum.tsum_eq
  · intro ε A ι b
    exact kBodyReducedDensity_wick_duality μ ε k N ψ A b

end LiebLiniger.FixedPeriod.Q6007

end
