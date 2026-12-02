import LiebLiniger.FixedPeriod.Quantum.WeylUnitary

/-! LLFP-Q2-004, step 9: the diagonal sector block of the accepted physical Weyl operator on
pure powers.

For `u', u, f` in `L²` and `ε ≥ 0`, with `E_N(w) = w^{⊗N}/√N!`,

  <E_N(u'), (B_ε(f))_{NN} E_N(u)>
    = e^{-ε‖f‖²/2} Σ_{j ≤ N} C(N,j)/N! <u',u>^j (i√ε<u',f>)^{N-j} (i√ε<f,u>)^{N-j}/(N-j)!,

obtained from the coherent action `B Exp(w) = c(w) Exp(w + i√ε f)` by uniqueness of the power
series in the scale of `w = b u`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Uniqueness of the coefficients of an everywhere convergent power series. -/
theorem q2004_coeff_unique (c : ℕ → ℂ) (h : ∀ z : ℂ, HasSum (fun n : ℕ => z ^ n * c n) 0) :
    c = 0 := by
  have ha : HasFPowerSeriesAt (fun _ : ℂ => (0 : ℂ)) (FormalMultilinearSeries.ofScalars ℂ c) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    exact Filter.Eventually.of_forall fun z => by
      simpa only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] using h z
  exact (FormalMultilinearSeries.ofScalars_series_eq_zero (E := ℂ)).mp ha.eq_zero

theorem q2004_coeff_eq_of_hasSum (c d : ℕ → ℂ) (F : ℂ → ℂ)
    (hc : ∀ z : ℂ, HasSum (fun n : ℕ => z ^ n * c n) (F z))
    (hd : ∀ z : ℂ, HasSum (fun n : ℕ => z ^ n * d n) (F z)) : c = d := by
  have h := q2004_coeff_unique (fun n => c n - d n) (fun z => by
    have := (hc z).sub (hd z)
    simpa only [mul_sub, sub_self] using this)
  funext n
  exact sub_eq_zero.mp (congrFun h n)

/-- `b^j e^{κ b}` as a power series in `b`. -/
theorem q2004_hasSum_shift_exp (κ b : ℂ) (j : ℕ) :
    HasSum (fun M : ℕ => b ^ M * (if j ≤ M then κ ^ (M - j) / ((M - j).factorial : ℂ) else 0))
      (b ^ j * Complex.exp (κ * b)) := by
  have hexp : HasSum (fun n : ℕ => (κ * b) ^ n / (n.factorial : ℂ)) (Complex.exp (κ * b)) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h1 := hexp.mul_left (b ^ j)
  rw [← hasSum_nat_add_iff' j]
  have hz : ∑ i ∈ Finset.range j, b ^ i * (if j ≤ i then κ ^ (i - j) / ((i - j).factorial : ℂ) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have : ¬ j ≤ i := by simpa using hi
    simp [this]
  rw [hz, sub_zero]
  convert h1 using 1
  funext n
  simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
  rw [mul_pow, pow_add]
  ring

/-- The coefficient list of the closed form. -/
def q2004DiagCoeff (c0 κ γ η : ℂ) (N M : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (N + 1), c0 * ((N.choose j : ℂ) * γ ^ j * η ^ (N - j) / (N.factorial : ℂ)) *
    (if j ≤ M then κ ^ (M - j) / ((M - j).factorial : ℂ) else 0)

theorem q2004_hasSum_closed_form (c0 κ γ η b : ℂ) (N : ℕ) :
    HasSum (fun M : ℕ => b ^ M * q2004DiagCoeff c0 κ γ η N M)
      (c0 * Complex.exp (κ * b) * (b * γ + η) ^ N / (N.factorial : ℂ)) := by
  have hsum : HasSum (fun M : ℕ => ∑ j ∈ Finset.range (N + 1),
      (c0 * ((N.choose j : ℂ) * γ ^ j * η ^ (N - j) / (N.factorial : ℂ))) *
        (b ^ M * (if j ≤ M then κ ^ (M - j) / ((M - j).factorial : ℂ) else 0)))
      (∑ j ∈ Finset.range (N + 1),
        (c0 * ((N.choose j : ℂ) * γ ^ j * η ^ (N - j) / (N.factorial : ℂ))) *
          (b ^ j * Complex.exp (κ * b))) :=
    hasSum_sum fun j _ => (q2004_hasSum_shift_exp κ b j).mul_left _
  have hrhs : (∑ j ∈ Finset.range (N + 1),
        (c0 * ((N.choose j : ℂ) * γ ^ j * η ^ (N - j) / (N.factorial : ℂ))) *
          (b ^ j * Complex.exp (κ * b))) =
      c0 * Complex.exp (κ * b) * (b * γ + η) ^ N / (N.factorial : ℂ) := by
    rw [add_pow, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]
    ring
  rw [← hrhs]
  convert hsum using 1
  funext M
  unfold q2004DiagCoeff
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The sector series of the physical coherent action: pairing `single_N E_N(u')` with `B Exp(b u)`. -/
theorem q2004_hasSum_block_series (ε : ℝ) (f u' u : Lp ℂ 2 μ) (N : ℕ) (b : ℂ) :
    HasSum (fun M : ℕ => b ^ M * inner ℂ
        (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 M (exponentialSector μ M u))))
      (inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f (exponentialVector μ (b • u)))) := by
  have h := lp.hasSum_single (E := fun n : ℕ => SymmetricSector μ n) (p := 2) (by norm_num)
    (exponentialVector μ (b • u))
  let L : FockSpace μ →L[ℂ] ℂ :=
    (innerSL ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N
      (exponentialSector μ N u'))).comp (exponentialWeyl μ ε f)
  have h2 := L.hasSum h
  have hterm : ∀ M : ℕ, L (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 M
      (exponentialVector μ (b • u) M)) = b ^ M * inner ℂ
        (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 M (exponentialSector μ M u))) := by
    intro M
    have hM : exponentialVector μ (b • u) M = b ^ M • exponentialSector μ M u := by
      rw [exponentialVector_apply, exponentialSector_smul]
    rw [hM, lp.single_smul, map_smul]
    simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul, inner_smul_right]
    rfl
  simp_rw [hterm] at h2
  exact h2

theorem q2004_blockDiag (ε : ℝ) (hε : 0 ≤ ε) (f u' u : Lp ℂ 2 μ) (N : ℕ) :
    inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u))) =
      q2004DiagCoeff (Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ) ^ 2 / 2))
        (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ f u) (inner ℂ u' u)
        (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ u' f) N N := by
  -- closed form of the generating function
  have hclosed : ∀ b : ℂ,
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f (exponentialVector μ (b • u))) =
      Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ) ^ 2 / 2) *
        Complex.exp ((Complex.I * (Real.sqrt ε : ℂ) * inner ℂ f u) * b) *
        (b * inner ℂ u' u + Complex.I * (Real.sqrt ε : ℂ) * inner ℂ u' f) ^ N /
          (N.factorial : ℂ) := by
    intro b
    rw [exponentialWeyl_exponentialVector μ ε hε, inner_smul_right, lp.inner_single_left]
    have hN : (exponentialVector μ (b • u + (Complex.I * (Real.sqrt ε : ℂ)) • f)) N =
        exponentialSector μ N (b • u + (Complex.I * (Real.sqrt ε : ℂ)) • f) := rfl
    rw [hN, inner_exponentialSector]
    simp only [inner_add_right, inner_smul_right]
    rw [Complex.exp_add]
    ring_nf
  have hc := fun b : ℂ => q2004_hasSum_block_series μ ε f u' u N b
  have hd := fun b : ℂ => q2004_hasSum_closed_form
    (Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ) ^ 2 / 2))
    (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ f u) (inner ℂ u' u)
    (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ u' f) b N
  have hext := q2004_coeff_eq_of_hasSum
    (fun M => inner ℂ
        (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 M (exponentialSector μ M u))))
    (q2004DiagCoeff (Complex.exp (-(ε : ℂ) * (‖f‖ : ℂ) ^ 2 / 2))
      (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ f u) (inner ℂ u' u)
      (Complex.I * (Real.sqrt ε : ℂ) * inner ℂ u' f) N)
    (fun b => inner ℂ
        (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N (exponentialSector μ N u'))
        (exponentialWeyl μ ε f (exponentialVector μ (b • u))))
    hc (fun b => by rw [hclosed b]; exact hd b)
  exact congrFun hext N

end LiebLiniger.FixedPeriod.Quantum
end
