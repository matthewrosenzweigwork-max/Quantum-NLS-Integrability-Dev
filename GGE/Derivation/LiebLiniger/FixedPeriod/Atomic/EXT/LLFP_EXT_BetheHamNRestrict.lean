import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_BetheHamNTrace

/-! LLFP-EXT-BETHE (support F1), faithfulness of the Fourier diagonal trace: for trigonometric
polynomials (finite Fourier support) the L² norm of the restriction to the diagonal `x_a = x_b`
equals the Fourier trace norm.

With the normalized characters `E_n(y) = L^{-1/2} e^{2πi n y/L}` and `charN m (x) = ∏_i E_{m_i}(x_i)`
(a continuous representative of the Fourier vector `fourierVecN m`), restriction to the diagonal
`x_b := x_a` sends the character of `m` to the character of the *merged* mode
`mergeMode a b m` (`m_a + m_b` in slot `a`, `0` in slot `b`), pointwise. Consequently, for every
trigonometric polynomial `T = Σ_{m∈S} c_m charN m`,
`∫_{𝕋_L^N} |T(x_b := x_a)|² dx = Σ_r |Σ_{m∈S, merge m = r} c_m|² = Σ_r |tr_{ab}(c)(r)|²`
(`diag_integral_trigPoly`); the integrand does not depend on `x_b`, so the left side is
`L · ∫_{𝕋_L^{N-1}} |T|_{x_a = x_b}|²`, which is exactly the trace term `(2ε/L) Σ_r |tr|²` of
`formQN` (see `diag_integral_diagTraceN`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory AddCircle
open scoped InnerProductSpace ComplexConjugate BigOperators

namespace LiebLiniger.FixedPeriod.EXT.HamN
open LiebLiniger.FixedPeriod.Quantum

variable (L : ℝ) [Fact (0 < L)] (N : ℕ)

/-- The normalized character `E_n(y) = L^{-1/2} e^{2πi n y / L}` (a continuous representative of
the physical Fourier mode). -/
def charE (n : ℤ) (y : AddCircle L) : ℂ := (Real.sqrt L : ℂ)⁻¹ * fourier (T := L) n y

theorem charE_zero (y : AddCircle L) : charE L 0 y = (Real.sqrt L : ℂ)⁻¹ := by
  simp [charE, fourier_zero]

theorem charE_mul (k l : ℤ) (y : AddCircle L) :
    charE L k y * charE L l y = (Real.sqrt L : ℂ)⁻¹ * charE L (k + l) y := by
  unfold charE
  rw [fourier_add]
  ring

/-- The `N`-fold character `∏_i E_{m_i}(x_i)`. -/
def charN (m : Fin N → ℤ) (x : Fin N → AddCircle L) : ℂ := ∏ i, charE L (m i) (x i)

variable {L N}

/-- Restriction of a configuration to the diagonal `x_a = x_b`: replace `x_b` by `x_a`. -/
def diagSubst (a b : Fin N) (x : Fin N → AddCircle L) : Fin N → AddCircle L :=
  Function.update x b (x a)

/-- Merge the modes of the pair: `m_a + m_b` in slot `a`, `0` in slot `b`. -/
def mergeMode (a b : Fin N) (m : Fin N → ℤ) : Fin N → ℤ :=
  Function.update (Function.update m a (m a + m b)) b 0

theorem mergeMode_b (a b : Fin N) (m : Fin N → ℤ) : mergeMode a b m b = 0 := by
  simp [mergeMode]

theorem pairSplit_symm_fst (a b : Fin N) (hab : a ≠ b) (m : Fin N → ℤ) :
    ((pairSplit a b hab).symm m).1.1 = mergeMode a b m := rfl

theorem pairSplit_symm_snd (a b : Fin N) (hab : a ≠ b) (m : Fin N → ℤ) :
    ((pairSplit a b hab).symm m).2 = m b := rfl

/-- **Restriction to the diagonal maps characters to characters.** -/
theorem charN_diagSubst (a b : Fin N) (hab : a ≠ b) (m : Fin N → ℤ) (x : Fin N → AddCircle L) :
    charN L N m (diagSubst a b x) = charN L N (mergeMode a b m) x := by
  unfold charN
  have key : ∀ g : Fin N → ℂ,
      ∏ i, g i = g a * g b * ∏ i ∈ (Finset.univ.erase a).erase b, g i := fun g => by
    rw [mul_assoc, Finset.mul_prod_erase (Finset.univ.erase a) g
      (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩), Finset.mul_prod_erase _ g
      (Finset.mem_univ a)]
  rw [key (fun i => charE L (m i) (diagSubst a b x i)),
    key (fun i => charE L (mergeMode a b m i) (x i))]
  have hrest : ∏ i ∈ (Finset.univ.erase a).erase b, charE L (m i) (diagSubst a b x i) =
      ∏ i ∈ (Finset.univ.erase a).erase b, charE L (mergeMode a b m i) (x i) :=
    Finset.prod_congr rfl fun i hi => by
      have hib : i ≠ b := (Finset.mem_erase.1 hi).1
      have hia : i ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      simp [diagSubst, mergeMode, hia, hib]
  have h1 : diagSubst a b x a = x a := by simp [diagSubst, hab]
  have h2 : diagSubst a b x b = x a := by simp [diagSubst]
  have h3 : mergeMode a b m a = m a + m b := by simp [mergeMode, hab]
  rw [hrest]
  simp only [h1, h2, h3, mergeMode_b, charE_zero]
  rw [charE_mul]
  ring

/-- A trigonometric polynomial. -/
def trigPoly (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) (x : Fin N → AddCircle L) : ℂ :=
  ∑ m ∈ S, c m * charN L N m x

/-- The corresponding vector of `L²((𝕋_L)^N)`. -/
def trigVec (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    ProductL2 (volume : Measure (AddCircle L)) (Fin N) :=
  ∑ m ∈ S, c m • fourierVecN L N m

theorem fourierVecN_ae (m : Fin N → ℤ) :
    (fourierVecN L N m : (Fin N → AddCircle L) → ℂ) =ᵐ[Measure.pi fun _ : Fin N =>
      (volume : Measure (AddCircle L))] charN L N m := by
  have h3 := coeFn_mixedTensorL2 (volume : Measure (AddCircle L))
    (fun i : Fin N => physicalFourierMode L (m i))
  have h4 : ∀ i : Fin N, ∀ᵐ x ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))),
      physicalFourierMode L (m i) (x i) = charE L (m i) (x i) := fun i =>
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (volume : Measure (AddCircle L))) i).ae
      (physicalFourierMode_coeFn L _)
  filter_upwards [h3, ae_all_iff.2 h4] with x hx1 hx2
  unfold fourierVecN
  rw [hx1]
  exact Finset.prod_congr rfl fun i _ => hx2 i

theorem trigVec_ae (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    (trigVec S c : (Fin N → AddCircle L) → ℂ) =ᵐ[Measure.pi fun _ : Fin N =>
      (volume : Measure (AddCircle L))] trigPoly S c := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [trigVec, trigPoly, Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert a S ha ih =>
    have e1 : trigVec (insert a S) c = c a • fourierVecN L N a + trigVec S c := by
      simp [trigVec, Finset.sum_insert ha]
    have e2 : trigPoly (insert a S) c = fun x => c a * charN L N a x + trigPoly S c x := by
      funext x; simp [trigPoly, Finset.sum_insert ha]
    rw [e1, e2]
    filter_upwards [Lp.coeFn_add (c a • fourierVecN L N a) (trigVec S c),
      Lp.coeFn_smul (c a) (fourierVecN L N a), fourierVecN_ae (L := L) a, ih] with x h1 h2 h3 h4
    rw [h1]
    simp only [Pi.add_apply]
    rw [h2, h4]
    simp [h3]

/-- **Parseval for trigonometric polynomials.** -/
theorem integral_norm_sq_trigPoly (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) :
    ∫ x, ‖trigPoly S c x‖ ^ 2 ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∑ m ∈ S, ‖c m‖ ^ 2 := by
  have hae := trigVec_ae (L := L) S c
  have h1 : ∫ x, ‖trigPoly S c x‖ ^ 2 ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∫ x, ‖(trigVec S c : (Fin N → AddCircle L) → ℂ) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) :=
    integral_congr_ae (hae.mono fun x hx => by
      show ‖trigPoly S c x‖ ^ 2 = ‖(trigVec S c : (Fin N → AddCircle L) → ℂ) x‖ ^ 2
      rw [hx])
  rw [h1]
  apply Complex.ofReal_injective
  have h2 : ⟪trigVec (L := L) S c, trigVec (L := L) S c⟫_ℂ =
      ((∫ x, ‖(trigVec S c : (Fin N → AddCircle L) → ℂ) x‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [← h2]
  unfold trigVec
  rw [(fourierVecN_orthonormal L N).inner_sum]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Complex.conj_mul']

/-- The fibre sum `Σ_{m ∈ S, merge m = r} c_m`. -/
def fibreSum (a b : Fin N) (S : Finset (Fin N → ℤ)) (c : (Fin N → ℤ) → ℂ) (r : Fin N → ℤ) : ℂ :=
  ∑ m ∈ S with mergeMode a b m = r, c m

theorem trigPoly_diagSubst (a b : Fin N) (hab : a ≠ b) (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (x : Fin N → AddCircle L) :
    trigPoly S c (diagSubst a b x) =
      trigPoly (S.image (mergeMode a b)) (fibreSum a b S c) x := by
  classical
  unfold trigPoly
  simp only [charN_diagSubst a b hab]
  unfold fibreSum
  simp only [Finset.sum_mul]
  symm
  calc ∑ r ∈ S.image (mergeMode a b), ∑ i ∈ S with mergeMode a b i = r, c i * charN L N r x
      = ∑ r ∈ S.image (mergeMode a b), ∑ i ∈ S with mergeMode a b i = r,
          c i * charN L N (mergeMode a b i) x :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i hi => by
          rw [(Finset.mem_filter.1 hi).2]
    _ = ∑ i ∈ S, c i * charN L N (mergeMode a b i) x :=
        Finset.sum_fiberwise_of_maps_to (s := S) (t := S.image (mergeMode a b))
          (g := mergeMode a b) (fun m hm => Finset.mem_image_of_mem _ hm)
          (fun m => c m * charN L N (mergeMode a b m) x)

/-- **Diagonal restriction of a trigonometric polynomial, finite form.** -/
theorem diag_integral_trigPoly_finite (a b : Fin N) (hab : a ≠ b) (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) :
    ∫ x, ‖trigPoly S c (diagSubst a b x)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∑ r ∈ S.image (mergeMode a b), ‖fibreSum a b S c r‖ ^ 2 := by
  simp only [trigPoly_diagSubst a b hab]
  exact integral_norm_sq_trigPoly _ _

/-- The tail `n ↦ c(pairSplit (r,n))` summed over the fibre equals the fibre sum. -/
theorem tsum_pairSplit_eq_fibreSum (a b : Fin N) (hab : a ≠ b) (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) (r : PairLat N b) :
    ∑' n : ℤ, (if pairSplit a b hab (r, n) ∈ S then c (pairSplit a b hab (r, n)) else 0) =
      fibreSum a b S c r.1 := by
  classical
  have hsupp : ∀ n ∉ S.image (fun m : Fin N → ℤ => m b),
      (if pairSplit a b hab (r, n) ∈ S then c (pairSplit a b hab (r, n)) else 0) = 0 := by
    intro n hn
    have : pairSplit a b hab (r, n) ∉ S := fun h => hn (by
      rw [Finset.mem_image]
      exact ⟨_, h, pairSplit_apply_b a b hab r n⟩)
    simp [this]
  rw [tsum_eq_sum hsupp, ← Finset.sum_filter]
  unfold fibreSum
  refine Finset.sum_nbij' (fun n => pairSplit a b hab (r, n)) (fun m => m b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    refine ⟨hn.2, ?_⟩
    have := (pairSplit a b hab).symm_apply_apply (r, n)
    rw [← pairSplit_symm_fst a b hab, this]
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hr : (r, m b) = (pairSplit a b hab).symm m := Prod.ext (Subtype.ext hm.2.symm) rfl
    have : pairSplit a b hab (r, m b) = m := by
      rw [hr]; exact (pairSplit a b hab).apply_symm_apply m
    exact ⟨Finset.mem_image_of_mem _ hm.1, by rw [this]; exact hm.1⟩
  · intro n hn
    exact pairSplit_apply_b a b hab r n
  · intro m hm
    rw [Finset.mem_filter] at hm
    have hr : (r, m b) = (pairSplit a b hab).symm m := Prod.ext (Subtype.ext hm.2.symm) rfl
    rw [hr]; exact (pairSplit a b hab).apply_symm_apply m
  · intro n hn
    rfl

/-- **Diagonal restriction of a trigonometric polynomial.** The `L²` norm of the restriction to the
diagonal `x_a = x_b` (integrated over the `N`-torus, the variable `x_b` being a dummy that
contributes the factor `L`) equals the Fourier trace norm `Σ_r |Σ_n ĉ(pairSplit (r,n))|²` used by
`formQN`. -/
theorem diag_integral_trigPoly (a b : Fin N) (hab : a ≠ b) (S : Finset (Fin N → ℤ))
    (c : (Fin N → ℤ) → ℂ) :
    ∫ x, ‖trigPoly S c (diagSubst a b x)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => (volume : Measure (AddCircle L))) =
      ∑' r : PairLat N b,
        ‖∑' n : ℤ, (if pairSplit a b hab (r, n) ∈ S then c (pairSplit a b hab (r, n)) else 0)‖ ^ 2 := by
  classical
  rw [diag_integral_trigPoly_finite a b hab]
  simp only [tsum_pairSplit_eq_fibreSum a b hab]
  have hzero : ∀ r : {r : Fin N → ℤ // r b = 0},
      r ∉ (S.image (mergeMode a b)).subtype (fun r : Fin N → ℤ => r b = 0) →
      ‖fibreSum a b S c r.1‖ ^ 2 = 0 := by
    intro r hr
    have : r.1 ∉ S.image (mergeMode a b) := fun h => hr (by
      rw [Finset.mem_subtype]; exact h)
    have : fibreSum a b S c r.1 = 0 := by
      unfold fibreSum
      have : (S.filter fun m => mergeMode a b m = r.1) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        rw [Finset.mem_filter] at hm
        exact this (by rw [Finset.mem_image]; exact ⟨m, hm.1, hm.2⟩)
      rw [this, Finset.sum_empty]
    rw [this]; simp
  have h : ∑' r : {r : Fin N → ℤ // r b = 0}, ‖fibreSum a b S c r.1‖ ^ 2 =
      ∑ r ∈ (S.image (mergeMode a b)).subtype (fun r : Fin N → ℤ => r b = 0),
        ‖fibreSum a b S c r.1‖ ^ 2 := tsum_eq_sum hzero
  have h2 := Finset.sum_subtype_of_mem (s := S.image (mergeMode a b))
    (p := fun r : Fin N → ℤ => r b = 0) (fun r => ‖fibreSum a b S c r‖ ^ 2)
    (fun r hr => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hr
      exact mergeMode_b a b m)
  exact h2.symm.trans h.symm

end LiebLiniger.FixedPeriod.EXT.HamN
