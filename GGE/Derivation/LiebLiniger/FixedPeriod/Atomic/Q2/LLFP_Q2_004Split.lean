import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Embed
import LiebLiniger.FixedPeriod.Quantum.FixedNPhysicalSynthesisBinomial
import LiebLiniger.FixedPeriod.Quantum.WickCreationBinomialFactorization
import LiebLiniger.FixedPeriod.Quantum.ModeComplementRangeCount

/-! LLFP-Q2-004, step 10: the mode/complement pieces of a physical sector and the splitting
of a pure power `E_N(p+q)`, `p ∈ K`, `q ∈ Kᗮ`, into its particle-count pieces. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]
variable (K : Submodule ℂ (Lp ℂ 2 μ))

/-- The physical sector vector joining an `m`-particle vector of `K` to a `k`-particle vector
of `Kᗮ` (binomial-normalized symmetric multiplication), placed in the sector `N = m + k`. -/
def q2004Piece (N m k : ℕ) (h : m + k = N) (x : symmetricSubspace μ K m)
    (y : symmetricSubspace μ Kᗮ k) : SymmetricSector μ N :=
  symmetricSectorCast μ h (modeComplementMultiplication μ K m k
    ((x ⊗ₜ[ℂ] y : symmetricSubspace μ K m ⊗[ℂ] symmetricSubspace μ Kᗮ k) :
      ModeComplementTensorSpace μ K m k))

theorem q2004Piece_inner (N m k : ℕ) (h : m + k = N) (x x' : symmetricSubspace μ K m)
    (y y' : symmetricSubspace μ Kᗮ k) :
    inner ℂ (q2004Piece μ K N m k h x y) (q2004Piece μ K N m k h x' y') =
      inner ℂ x x' * inner ℂ y y' := by
  unfold q2004Piece
  rw [LinearIsometryEquiv.inner_map_map, modeComplementMultiplication_inner,
    UniformSpace.Completion.inner_coe, TensorProduct.inner_tmul]

theorem q2004Piece_mem_count (N m k : ℕ) (h : m + k = N) (x : symmetricSubspace μ K m)
    (y : symmetricSubspace μ Kᗮ k) (hm : m < N + 1) :
    q2004Piece μ K N m k h x y ∈ modeCountSector μ K N m := by
  subst h
  exact modeComplementMultiplication_mem_count μ K m k _

theorem q2004Piece_orthogonal (N m k m' k' : ℕ) (h : m + k = N) (h' : m' + k' = N)
    (hne : m ≠ m') (x : symmetricSubspace μ K m) (y : symmetricSubspace μ Kᗮ k)
    (x' : symmetricSubspace μ K m') (y' : symmetricSubspace μ Kᗮ k') :
    inner ℂ (q2004Piece μ K N m k h x y) (q2004Piece μ K N m' k' h' x' y') = 0 := by
  have hm : m < N + 1 := by omega
  have hm' : m' < N + 1 := by omega
  have h1 := q2004Piece_mem_count μ K N m k h x y hm
  have h2 := q2004Piece_mem_count μ K N m' k' h' x' y' hm'
  have hfam := modeCountSector_orthogonal μ K N
  have hne' : (⟨m, hm⟩ : Fin (N + 1)) ≠ ⟨m', hm'⟩ := fun hh => hne (Fin.mk.inj hh)
  exact hfam hne' ⟨_, h1⟩ ⟨_, h2⟩

theorem q2004Piece_inner_pure (N m k : ℕ) (h : m + k = N) (v : Lp ℂ 2 μ)
    (x : symmetricSubspace μ K m) (y : symmetricSubspace μ Kᗮ k) :
    inner ℂ (pureSymmetricTensor μ N v) (q2004Piece μ K N m k h x y) =
      (Real.sqrt (((m + k).choose m : ℕ) : ℝ) : ℂ) *
        (inner ℂ (pureSymmetricTensor μ m v) (x : SymmetricSector μ m) *
          inner ℂ (pureSymmetricTensor μ k v) (y : SymmetricSector μ k)) := by
  subst h
  unfold q2004Piece
  have hc : symmetricSectorCast μ (rfl : m + k = m + k) = LinearIsometryEquiv.refl ℂ _ := rfl
  rw [hc]
  change inner ℂ (pureSymmetricTensor μ (m + k) v) (modeComplementMultiplication μ K m k _) = _
  rw [modeComplementMultiplication_tmul]
  exact binomialSymmetricSectorMultiplication_pure_left μ m k v _ _

/-- The `m`-th count piece of the pure power `E_N(p+q)`. -/
def q2004SplitTerm (N : ℕ) (p : K) (q : Kᗮ) (m : ℕ) : SymmetricSector μ N :=
  if h : m ≤ N then
    q2004Piece μ K N m (N - m) (Nat.add_sub_of_le h)
      (exponentialInSymmetricSubspace μ K m p) (exponentialInSymmetricSubspace μ Kᗮ (N - m) q)
  else 0

/-- Real weight of the `m`-th piece: `‖p‖^{2m}/m! * ‖q‖^{2(N-m)}/(N-m)!`. -/
def q2004SplitWeight (N : ℕ) (p : K) (q : Kᗮ) (m : ℕ) : ℝ :=
  (‖(p : Lp ℂ 2 μ)‖ ^ 2) ^ m / (m.factorial : ℝ) *
    ((‖(q : Lp ℂ 2 μ)‖ ^ 2) ^ (N - m) / ((N - m).factorial : ℝ))

theorem q2004SplitTerm_inner_self (N : ℕ) (p : K) (q : Kᗮ) (m : ℕ) (hm : m ≤ N) :
    inner ℂ (q2004SplitTerm μ K N p q m) (q2004SplitTerm μ K N p q m) =
      (q2004SplitWeight μ K N p q m : ℂ) := by
  unfold q2004SplitTerm q2004SplitWeight
  rw [dif_pos hm, q2004Piece_inner]
  have h1 : inner ℂ (exponentialInSymmetricSubspace μ K m p)
      (exponentialInSymmetricSubspace μ K m p) =
      (((‖(p : Lp ℂ 2 μ)‖ ^ 2) ^ m / (m.factorial : ℝ) : ℝ) : ℂ) := by
    change inner ℂ (exponentialSector μ m (p : Lp ℂ 2 μ)) (exponentialSector μ m (p : Lp ℂ 2 μ)) = _
    rw [inner_exponentialSector, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have h2 : inner ℂ (exponentialInSymmetricSubspace μ Kᗮ (N - m) q)
      (exponentialInSymmetricSubspace μ Kᗮ (N - m) q) =
      (((‖(q : Lp ℂ 2 μ)‖ ^ 2) ^ (N - m) / ((N - m).factorial : ℝ) : ℝ) : ℂ) := by
    change inner ℂ (exponentialSector μ (N - m) (q : Lp ℂ 2 μ))
      (exponentialSector μ (N - m) (q : Lp ℂ 2 μ)) = _
    rw [inner_exponentialSector, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h1, h2]
  push_cast
  ring

theorem q2004SplitTerm_orthogonal (N : ℕ) (p : K) (q : Kᗮ) (m m' : ℕ) (hm : m ≤ N) (hm' : m' ≤ N)
    (hne : m ≠ m') :
    inner ℂ (q2004SplitTerm μ K N p q m) (q2004SplitTerm μ K N p q m') = 0 := by
  unfold q2004SplitTerm
  rw [dif_pos hm, dif_pos hm']
  exact q2004Piece_orthogonal μ K N m (N - m) m' (N - m') _ _ hne _ _ _ _

theorem q2004_fwN_mul (N m k : ℕ) (h : m + k = N) :
    factorialWeight N * Real.sqrt ((N.choose m : ℕ) : ℝ) = factorialWeight m * factorialWeight k := by
  subst h
  unfold factorialWeight
  have hnat := Nat.add_choose_mul_factorial_mul_factorial k m
  rw [Nat.add_comm k m] at hnat
  have hmpos : (0 : ℝ) < Real.sqrt (m.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast m.factorial_pos)
  have hkpos : (0 : ℝ) < Real.sqrt (k.factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast k.factorial_pos)
  have hNpos : (0 : ℝ) < Real.sqrt ((m + k).factorial : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (m + k).factorial_pos)
  have hreal : (((m + k).choose m : ℕ) : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by
    have h' : (((m + k).choose m * k.factorial * m.factorial : ℕ) : ℝ) = (((m + k).factorial : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    push_cast at h'
    linarith
  have hsq : Real.sqrt (((m + k).choose m : ℕ) : ℝ) * Real.sqrt (m.factorial : ℝ) *
      Real.sqrt (k.factorial : ℝ) = Real.sqrt ((m + k).factorial : ℝ) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity), hreal]
  field_simp
  rw [← hsq]

theorem q2004SplitTerm_pairing (N : ℕ) (p : K) (q : Kᗮ) (m : ℕ) (hm : m ≤ N) :
    inner ℂ (exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))
      (q2004SplitTerm μ K N p q m) = (q2004SplitWeight μ K N p q m : ℂ) := by
  have hpq : inner ℂ (q : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) = 0 :=
    K.inner_left_of_mem_orthogonal p.property q.property
  have hqp : inner ℂ (p : Lp ℂ 2 μ) (q : Lp ℂ 2 μ) = 0 :=
    K.inner_right_of_mem_orthogonal p.property q.property
  have hup : inner ℂ ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) (p : Lp ℂ 2 μ) =
      ((‖(p : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, hpq, add_zero, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have huq : inner ℂ ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) (q : Lp ℂ 2 μ) =
      ((‖(q : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, hqp, zero_add, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hmk : m + (N - m) = N := Nat.add_sub_of_le hm
  unfold q2004SplitTerm q2004SplitWeight
  rw [dif_pos hm]
  have hL : inner ℂ (exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))
      (q2004Piece μ K N m (N - m) hmk (exponentialInSymmetricSubspace μ K m p)
        (exponentialInSymmetricSubspace μ Kᗮ (N - m) q)) =
      (factorialWeight N : ℂ) * inner ℂ (pureSymmetricTensor μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))
        (q2004Piece μ K N m (N - m) hmk (exponentialInSymmetricSubspace μ K m p)
          (exponentialInSymmetricSubspace μ Kᗮ (N - m) q)) := by
    calc _ = (starRingEnd ℂ) (inner ℂ (q2004Piece μ K N m (N - m) hmk (exponentialInSymmetricSubspace μ K m p)
          (exponentialInSymmetricSubspace μ Kᗮ (N - m) q))
          (exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))) := (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) ((factorialWeight N : ℂ) * inner ℂ (q2004Piece μ K N m (N - m) hmk
          (exponentialInSymmetricSubspace μ K m p) (exponentialInSymmetricSubspace μ Kᗮ (N - m) q))
          (pureSymmetricTensor μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))) := by
        rw [inner_exponentialSector_right]
      _ = _ := by rw [map_mul, Complex.conj_ofReal, inner_conj_symm]
  have hc : (factorialWeight N : ℂ) * (Real.sqrt (((m + (N - m)).choose m : ℕ) : ℝ) : ℂ) =
      (factorialWeight m : ℂ) * (factorialWeight (N - m) : ℂ) := by
    have := q2004_fwN_mul N m (N - m) hmk
    rw [hmk]
    exact_mod_cast this
  have hpm : inner ℂ (pureSymmetricTensor μ m ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))
      ((exponentialInSymmetricSubspace μ K m p : symmetricSubspace μ K m) : SymmetricSector μ m) =
      (factorialWeight m : ℂ) * ((‖(p : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ m := by
    change inner ℂ _ (exponentialSector μ m (p : Lp ℂ 2 μ)) = _
    rw [inner_exponentialSector_right, inner_pureSymmetricTensor, hup]
  have hqm : inner ℂ (pureSymmetricTensor μ (N - m) ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)))
      ((exponentialInSymmetricSubspace μ Kᗮ (N - m) q : symmetricSubspace μ Kᗮ (N - m)) :
        SymmetricSector μ (N - m)) =
      (factorialWeight (N - m) : ℂ) * ((‖(q : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ (N - m) := by
    change inner ℂ _ (exponentialSector μ (N - m) (q : Lp ℂ 2 μ)) = _
    rw [inner_exponentialSector_right, inner_pureSymmetricTensor, huq]
  rw [hL, q2004Piece_inner_pure, hpm, hqm]
  have hm2 : (factorialWeight m : ℂ) * (factorialWeight m : ℂ) = ((m.factorial : ℂ))⁻¹ := by
    have hr : factorialWeight m * factorialWeight m = (m.factorial : ℝ)⁻¹ := by
      rw [← factorialWeight_sq, sq]
    have := congrArg (fun r : ℝ => (r : ℂ)) hr
    push_cast at this
    exact this
  have hk2 : (factorialWeight (N - m) : ℂ) * (factorialWeight (N - m) : ℂ) =
      (((N - m).factorial : ℂ))⁻¹ := by
    have hr : factorialWeight (N - m) * factorialWeight (N - m) = ((N - m).factorial : ℝ)⁻¹ := by
      rw [← factorialWeight_sq, sq]
    have := congrArg (fun r : ℝ => (r : ℂ)) hr
    push_cast at this
    exact this
  calc _ = ((factorialWeight N : ℂ) * (Real.sqrt (((m + (N - m)).choose m : ℕ) : ℝ) : ℂ)) *
        (((factorialWeight m : ℂ) * ((‖(p : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ m) *
          ((factorialWeight (N - m) : ℂ) * ((‖(q : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ (N - m))) := by ring
    _ = ((factorialWeight m : ℂ) * (factorialWeight m : ℂ)) *
        ((factorialWeight (N - m) : ℂ) * (factorialWeight (N - m) : ℂ)) *
        (((‖(p : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ m * ((‖(q : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) ^ (N - m)) := by
        rw [hc]; ring
    _ = _ := by
        rw [hm2, hk2]
        push_cast
        ring

theorem q2004_binomial_weights (a b : ℝ) (N : ℕ) :
    (a + b) ^ N / (N.factorial : ℝ) =
      ∑ m ∈ Finset.range (N + 1), a ^ m / (m.factorial : ℝ) * (b ^ (N - m) / ((N - m).factorial : ℝ)) := by
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hnat := Nat.choose_mul_factorial_mul_factorial hmN
  have hC : ((N.choose m : ℕ) : ℝ) = (N.factorial : ℝ) / ((m.factorial : ℝ) * ((N - m).factorial : ℝ)) := by
    rw [eq_div_iff (by positivity)]
    exact_mod_cast (by rw [← hnat]; ring : N.choose m * (m.factorial * (N - m).factorial) = N.factorial)
  rw [hC]
  field_simp

theorem q2004_split (N : ℕ) (p : K) (q : Kᗮ) :
    exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) =
      ∑ m ∈ Finset.range (N + 1), q2004SplitTerm μ K N p q m := by
  set E := exponentialSector μ N ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) with hE
  set T := ∑ m ∈ Finset.range (N + 1), q2004SplitTerm μ K N p q m with hT
  have hpq : inner ℂ (q : Lp ℂ 2 μ) (p : Lp ℂ 2 μ) = 0 :=
    K.inner_left_of_mem_orthogonal p.property q.property
  have hqp : inner ℂ (p : Lp ℂ 2 μ) (q : Lp ℂ 2 μ) = 0 :=
    K.inner_right_of_mem_orthogonal p.property q.property
  have hEE : inner ℂ E E = ((∑ m ∈ Finset.range (N + 1), q2004SplitWeight μ K N p q m : ℝ) : ℂ) := by
    have hu : inner ℂ ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) ((p : Lp ℂ 2 μ) + (q : Lp ℂ 2 μ)) =
        ((‖(p : Lp ℂ 2 μ)‖ ^ 2 + ‖(q : Lp ℂ 2 μ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_add_left, inner_add_right, inner_add_right, hpq, hqp,
        inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      simp only [RCLike.ofReal_eq_complex_ofReal]
      push_cast
      ring
    have hw := q2004_binomial_weights (‖(p : Lp ℂ 2 μ)‖ ^ 2) (‖(q : Lp ℂ 2 μ)‖ ^ 2) N
    have hsum : (∑ m ∈ Finset.range (N + 1), q2004SplitWeight μ K N p q m) =
        (‖(p : Lp ℂ 2 μ)‖ ^ 2 + ‖(q : Lp ℂ 2 μ)‖ ^ 2) ^ N / (N.factorial : ℝ) := by
      rw [hw]
      rfl
    rw [hE, inner_exponentialSector, hu, hsum, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  have hET : inner ℂ E T = ((∑ m ∈ Finset.range (N + 1), q2004SplitWeight μ K N p q m : ℝ) : ℂ) := by
    rw [hT, inner_sum]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    exact q2004SplitTerm_pairing μ K N p q m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  have hTE : inner ℂ T E = ((∑ m ∈ Finset.range (N + 1), q2004SplitWeight μ K N p q m : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hET, Complex.conj_ofReal]
  have hTT : inner ℂ T T = ((∑ m ∈ Finset.range (N + 1), q2004SplitWeight μ K N p q m : ℝ) : ℂ) := by
    rw [hT, sum_inner]
    push_cast
    apply Finset.sum_congr rfl
    intro m hm
    have hmN : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [inner_sum, Finset.sum_eq_single m]
    · exact q2004SplitTerm_inner_self μ K N p q m hmN
    · intro m' hm' hne
      exact q2004SplitTerm_orthogonal μ K N p q m m' hmN
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm')) (Ne.symm hne)
    · intro hnot
      exact absurd hm hnot
  have h0 : inner ℂ (E - T) (E - T) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hEE, hET, hTE, hTT]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)


end LiebLiniger.FixedPeriod.Quantum
end
