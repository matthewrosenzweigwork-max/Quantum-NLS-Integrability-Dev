import NlsGge.InfiniteVolume.PositiveEnergy.RemainderBound

/-!
# MO-15 (W6c, part 1): the derivative of a word term along an affine coefficient family

Proof-internal helper of `thm:MO-15`, conjunct (3).  For a certified triple `(p, lab, v)` the word term
of the coefficient family `e_t = γ + t η` is the multi-affine expression
`L (e_t n0 d_b ∏_r coefR e_t r) m(v) ∑_n [cond] conj (e_t n)`.  Its `t`-derivative at `0` is bounded by the
sum over the `2k+2` coefficient slots `i₀` of the same expression in which slot `i₀` carries `‖η‖`
and every other slot carries `‖γ‖` (product rule).
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι κ : Type*}

/-- coefficient factor of the path step `r` -/
def coefR (e : ι → ℂ) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (r : Fin (2 * k)) : ℂ :=
  if upAt p r.1 then e (lab r) else conj (e (lab r))

theorem prod_coefOf_eq (e : ι → ℂ) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) :
    ((List.ofFn v).map (coefOf e p lab)).prod = ∏ r : Fin (2 * k), coefR e p lab r := by
  have hv' : (List.ofFn v).filterMap id = List.finRange (2 * k) := (Finset.mem_filter.mp hv).2
  rw [prod_map_filterMap _ rfl, hv', ← Fin.prod_univ_def]
  rfl

/-- the word term of a certified triple, as a function of the coefficient family `e` -/
def tripleTerm' [Fintype ι] (L : ℝ) (e : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (b : κ) (n0 : ι)
    {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))) : ℂ :=
  (L : ℂ) * (e n0 * d b * ∏ r : Fin (2 * k), coefR e p lab r) *
    (midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v : ℝ) *
    ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (e n) else 0)

theorem wordTerm_eq_tripleTerm' [Fintype ι] (L : ℝ) (e : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (b : κ) (n0 : ι) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k)
    (x : (Fin j → Letter ι) × (Fin j → Letter ι))
    (e1 : ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1)
    (e2 : ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2) :
    wordTerm L e ξ d qφ j n0 b x = tripleTerm' L e ξ d qφ b n0 p lab v := by
  unfold wordTerm
  rw [← e1, ← e2, term_eq_triple L e ξ d qφ b n0 p lab v hv, prod_coefOf_eq e p lab v hv]
  rfl

/-- affine family of coefficients -/
def aff (γ η : ι → ℂ) (t : ℝ) : ι → ℂ := fun n => γ n + (t : ℂ) * η n

theorem aff_zero (γ η : ι → ℂ) : aff γ η 0 = γ := by
  funext n; simp [aff]

theorem hasDerivAt_aff (a z : ℂ) : HasDerivAt (fun t : ℝ => a + (t : ℂ) * z) z 0 := by
  have h := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const z).const_add a
  simpa using h

theorem hasDerivAt_aff_conj (a z : ℂ) : HasDerivAt (fun t : ℝ => conj (a + (t : ℂ) * z)) (conj z) 0 := by
  have h := hasDerivAt_aff (conj a) (conj z)
  convert h using 2 with t
  simp [map_add, map_mul, Complex.conj_ofReal]

theorem hasDerivAt_coefR (γ η : ι → ℂ) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (r : Fin (2 * k)) :
    HasDerivAt (fun t : ℝ => coefR (aff γ η t) p lab r) (coefR η p lab r) 0 := by
  unfold coefR aff
  split_ifs
  · exact hasDerivAt_aff _ _
  · exact hasDerivAt_aff_conj _ _

/-- slot-polarized magnitude family: slot `i₀` carries `hm`, all other slots carry `cm` -/
def alphaPol {N : ℕ} (cm hm : ι → ℝ) (i₀ : Fin N) : Fin N → ι → ℝ := fun i => if i = i₀ then hm else cm

/-- the slot expression of a triple, with slot magnitudes `α` -/
def slotG [Fintype ι] (ξ : ι → ℝ) (qb : ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (α : Fin (2 * k + 2) → ι → ℝ) : ℝ :=
  α 0 n0 * (∏ r : Fin (2 * k), α (Fin.castSucc (Fin.succ r)) (lab r)) *
    ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then α (Fin.last _) n else 0)

theorem sum_slotG_pol [Fintype ι] (ξ : ι → ℝ) (qb : ℝ) (n0 : ι) {k : ℕ} (p : Paths k)
    (lab : Fin (2 * k) → ι) (cm hm : ι → ℝ) :
    ∑ i₀ : Fin (2 * k + 2), slotG ξ qb n0 p lab (alphaPol cm hm i₀) =
      hm n0 * (∏ r : Fin (2 * k), cm (lab r)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then cm n else 0) +
        cm n0 * (∑ r : Fin (2 * k), hm (lab r) * ∏ l ∈ Finset.univ.erase r, cm (lab l)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then cm n else 0) +
        cm n0 * (∏ r : Fin (2 * k), cm (lab r)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then hm n else 0) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hr : ∀ r : Fin (2 * k), ∀ i : Fin (2 * k),
      (Fin.castSucc (Fin.succ i) = Fin.castSucc (Fin.succ r)) ↔ i = r := by
    intro r i; simp [Fin.castSucc_inj, Fin.succ_inj]
  -- the three groups
  have h0 : slotG ξ qb n0 p lab (alphaPol cm hm (Fin.castSucc (0 : Fin (2 * k + 1)))) =
      hm n0 * (∏ r : Fin (2 * k), cm (lab r)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then cm n else 0) := by
    unfold slotG alphaPol
    have a1 : ∀ r : Fin (2 * k), Fin.castSucc (Fin.succ r) ≠ Fin.castSucc (0 : Fin (2 * k + 1)) := by
      intro r h; exact Fin.succ_ne_zero r (Fin.castSucc_injective _ h)
    have a2 : (Fin.last (2 * k + 1)) ≠ Fin.castSucc (0 : Fin (2 * k + 1)) := by
      intro h; exact Fin.castSucc_ne_last 0 h.symm
    simp [a1, a2]
  have hr' : ∀ r0 : Fin (2 * k), slotG ξ qb n0 p lab (alphaPol cm hm (Fin.castSucc (Fin.succ r0))) =
      cm n0 * (hm (lab r0) * ∏ l ∈ Finset.univ.erase r0, cm (lab l)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then cm n else 0) := by
    intro r0
    unfold slotG alphaPol
    have a1 : (0 : Fin (2 * k + 2)) ≠ Fin.castSucc (Fin.succ r0) := by
      intro h
      have : Fin.castSucc (0 : Fin (2 * k + 1)) = Fin.castSucc (Fin.succ r0) := h
      exact Fin.succ_ne_zero r0 (Fin.castSucc_injective _ this).symm
    have a2 : (Fin.last (2 * k + 1)) ≠ Fin.castSucc (Fin.succ r0) := fun h =>
      Fin.castSucc_ne_last _ h.symm
    simp only [a1, a2, if_false, hr, if_true]
    have hp : ∏ x : Fin (2 * k), (if x = r0 then hm else cm) (lab x) =
        hm (lab r0) * ∏ l ∈ Finset.univ.erase r0, cm (lab l) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ r0)]
      simp only [if_true]
      congr 1
      exact Finset.prod_congr rfl (fun l hl => by simp [Finset.ne_of_mem_erase hl])
    rw [hp]
  have hl : slotG ξ qb n0 p lab (alphaPol cm hm (Fin.last (2 * k + 1))) =
      cm n0 * (∏ r : Fin (2 * k), cm (lab r)) *
          (∑ n, if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qb = ξ n then hm n else 0) := by
    unfold slotG alphaPol
    have a1 : ∀ r : Fin (2 * k), Fin.castSucc (Fin.succ r) ≠ Fin.last (2 * k + 1) :=
      fun r => Fin.castSucc_ne_last _
    have a2 : (0 : Fin (2 * k + 2)) ≠ Fin.last (2 * k + 1) := by
      intro h
      have : Fin.castSucc (0 : Fin (2 * k + 1)) = Fin.last (2 * k + 1) := h
      exact Fin.castSucc_ne_last _ this
    simp [a1, a2]
  rw [h0, hl, Finset.sum_congr rfl (fun r _ => hr' r), ← Finset.sum_mul, ← Finset.mul_sum]

theorem norm_coefR (e : ι → ℂ) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (r : Fin (2 * k)) :
    ‖coefR e p lab r‖ = ‖e (lab r)‖ := by
  unfold coefR; split_ifs <;> simp

theorem tripleTerm'_hasDerivAt [Fintype ι] {L : ℝ} (hL : 0 ≤ L) (γ η : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) (b : κ) (n0 : ι) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) :
    ∃ D : ℂ, HasDerivAt (fun t : ℝ => tripleTerm' L (aff γ η t) ξ d qφ b n0 p lab v) D 0 ∧
      ‖D‖ ≤ L * ‖d b‖ * |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| *
        ∑ i₀ : Fin (2 * k + 2), slotG ξ (qφ b) n0 p lab
          (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) := by
  set m : ℝ := midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v with hm
  set P0 : ℂ := ∏ r : Fin (2 * k), coefR γ p lab r with hP0
  set Pd : ℂ := ∑ r : Fin (2 * k), (∏ l ∈ Finset.univ.erase r, coefR γ p lab l) • coefR η p lab r
    with hPd
  set E0 : ℂ := ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (γ n) else 0)
    with hE0
  set Ed : ℂ := ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (η n) else 0)
    with hEd
  have h0 : HasDerivAt (fun t : ℝ => aff γ η t n0) (η n0) 0 := hasDerivAt_aff _ _
  have hP : HasDerivAt (fun t : ℝ => ∏ r : Fin (2 * k), coefR (aff γ η t) p lab r) Pd 0 := by
    have := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (Fin (2 * k))))
      (f := fun r (t : ℝ) => coefR (aff γ η t) p lab r) (f' := fun r => coefR η p lab r)
      (x := (0 : ℝ)) (fun r _ => hasDerivAt_coefR γ η p lab r)
    simpa [aff_zero, hPd] using this
  have hE : HasDerivAt (fun t : ℝ => ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n
      then conj (aff γ η t n) else 0)) Ed 0 := by
    refine HasDerivAt.fun_sum (fun n _ => ?_)
    split_ifs
    · exact hasDerivAt_aff_conj _ _
    · exact hasDerivAt_const _ _
  have hΘ := ((((hasDerivAt_const (0 : ℝ) (L : ℂ)).mul ((h0.mul_const (d b)).mul hP)).mul_const
    (m : ℂ)).mul hE)
  have hD0 : HasDerivAt (fun t : ℝ => tripleTerm' L (aff γ η t) ξ d qφ b n0 p lab v)
      ((L : ℂ) * d b * (m : ℂ) * (η n0 * P0 * E0 + γ n0 * Pd * E0 + γ n0 * P0 * Ed)) 0 := by
    refine HasDerivAt.congr_deriv hΘ ?_
    simp only [Pi.mul_apply, aff_zero, zero_mul, zero_add, hP0, hE0, hEd, aff, Complex.ofReal_zero,
      add_zero]
    ring
  refine ⟨_, hD0, ?_⟩
  -- norm bounds of the building blocks
  have nP0 : ‖P0‖ = ∏ r : Fin (2 * k), ‖γ (lab r)‖ := by
    rw [hP0, norm_prod]; exact Finset.prod_congr rfl fun r _ => norm_coefR γ p lab r
  have nPd : ‖Pd‖ ≤ ∑ r : Fin (2 * k), ‖η (lab r)‖ * ∏ l ∈ Finset.univ.erase r, ‖γ (lab l)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_smul, norm_prod, norm_coefR, mul_comm]
    exact le_of_eq (by congr 1; exact Finset.prod_congr rfl fun l _ => norm_coefR γ p lab l)
  have nE0 : ‖E0‖ ≤ ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then ‖γ n‖ else 0) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    split_ifs <;> simp
  have nEd : ‖Ed‖ ≤ ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then ‖η n‖ else 0) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    split_ifs <;> simp
  rw [sum_slotG_pol]
  have e1 : ‖(L : ℂ) * d b * (m : ℂ) * (η n0 * P0 * E0 + γ n0 * Pd * E0 + γ n0 * P0 * Ed)‖ =
      L * ‖d b‖ * |m| * ‖η n0 * P0 * E0 + γ n0 * Pd * E0 + γ n0 * P0 * Ed‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hL]
  rw [e1]
  have hLd : 0 ≤ L * ‖d b‖ * |m| := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hLd
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, norm_mul, nP0]
    gcongr
  · rw [norm_mul, norm_mul]
    gcongr
  · rw [norm_mul, norm_mul, nP0]
    gcongr

end

end FourierWords
end NlsGge.Hierarchy.Positive
