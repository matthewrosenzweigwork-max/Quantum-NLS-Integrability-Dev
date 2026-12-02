import LiebLiniger.FixedPeriod.Quantum.WeylUnitary

/-! # LLFP-Q2-021, part 1: the gauge unitary `e^{iθ𝒩}` and Weyl covariance

On the Fock space `F = ⨁ₙ Sym^n(ℋ)` (the Hilbert `ℓ²`-direct sum of the complete symmetric
sectors) the gauge operator `G_θ = e^{iθ𝒩}` acts on the `n`-th sector by the scalar `e^{inθ}`.
We build it as a linear isometry of `F` and prove

* `G_θ Exp(g) = Exp(e^{iθ} g)` on coherent vectors;
* the covariance `G_θ B_t(f) = B_t(e^{iθ} f) G_θ` of the Weyl operators (checked on the dense
  coherent vectors with the accepted coherent action
  `B_t(f) Exp(g) = e^{-t²‖f‖²/2 + it<f,g>} Exp(g + itf)`);
* hence `<Ψ, B_ε(e^{iθ}f) Ψ> = <Ψ, B_ε(f) Ψ>` for every fixed-number vector `Ψ = ψ ∈ Sym^N`
  (`G_θ Ψ = e^{iNθ}Ψ` is a unimodular scalar multiple of `Ψ`). -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ2021

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The unit complex number `e^{iθ}`. -/
def gaugeUnit (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

theorem norm_gaugeUnit (θ : ℝ) : ‖gaugeUnit θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem gaugeUnit_mul_conj (θ : ℝ) : (starRingEnd ℂ) (gaugeUnit θ) * gaugeUnit θ = 1 := by
  rw [Complex.conj_mul', norm_gaugeUnit]; simp

theorem memℓp_gauge (θ : ℝ) (Ψ : FockSpace μ) :
    Memℓp (fun n : ℕ => gaugeUnit θ ^ n • (Ψ n)) 2 := by
  have h := (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp Ψ)
  refine memℓp_gen ?_
  simpa only [norm_smul, norm_pow, norm_gaugeUnit, one_pow, one_mul] using h

/-- The gauge map `e^{iθ𝒩}`: multiply the `n`-particle component by `e^{inθ}`. -/
def gaugeFun (θ : ℝ) (Ψ : FockSpace μ) : FockSpace μ :=
  ⟨fun n : ℕ => gaugeUnit θ ^ n • (Ψ n), memℓp_gauge μ θ Ψ⟩

@[simp] theorem gaugeFun_apply (θ : ℝ) (Ψ : FockSpace μ) (n : ℕ) :
    gaugeFun μ θ Ψ n = gaugeUnit θ ^ n • (Ψ n) := rfl

/-- The gauge unitary `e^{iθ𝒩}` as a linear isometry of the Fock space. -/
def gaugeIsometry (θ : ℝ) : FockSpace μ →ₗᵢ[ℂ] FockSpace μ where
  toFun := gaugeFun μ θ
  map_add' Ψ Φ := by
    apply lp.ext; funext n; simp [smul_add]
  map_smul' c Ψ := by
    apply lp.ext; funext n
    exact smul_comm (gaugeUnit θ ^ n) c (Ψ n)
  norm_map' Ψ := by
    have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    have hn : ∀ n : ℕ, ‖gaugeFun μ θ Ψ n‖ = ‖Ψ n‖ := fun n => by
      rw [gaugeFun_apply, norm_smul, norm_pow, norm_gaugeUnit, one_pow, one_mul]
    change ‖gaugeFun μ θ Ψ‖ = ‖Ψ‖
    rw [lp.norm_eq_tsum_rpow hp (gaugeFun μ θ Ψ), lp.norm_eq_tsum_rpow hp Ψ]
    simp only [hn]

@[simp] theorem gaugeIsometry_apply (θ : ℝ) (Ψ : FockSpace μ) :
    gaugeIsometry μ θ Ψ = gaugeFun μ θ Ψ := rfl

/-- The gauge isometry as a bounded operator. -/
def gaugeOperator (θ : ℝ) : FockSpace μ →L[ℂ] FockSpace μ :=
  (gaugeIsometry μ θ).toContinuousLinearMap

@[simp] theorem gaugeOperator_apply (θ : ℝ) (Ψ : FockSpace μ) :
    gaugeOperator μ θ Ψ = gaugeFun μ θ Ψ := rfl

/-- The gauge operator maps a coherent vector `Exp g` to `Exp(e^{iθ} g)`. -/
theorem gaugeOperator_exponentialVector (θ : ℝ) (g : Lp ℂ 2 μ) :
    gaugeOperator μ θ (exponentialVector μ g) = exponentialVector μ (gaugeUnit θ • g) := by
  apply lp.ext; funext n
  simp [exponentialSector_smul]

/-- On the `N`-particle sector the gauge operator is the scalar `e^{iNθ}`. -/
theorem gaugeOperator_single (θ : ℝ) (N : ℕ) (ψ : SymmetricSector μ N) :
    gaugeOperator μ θ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ) =
      gaugeUnit θ ^ N • lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ := by
  apply lp.ext; funext n
  by_cases h : n = N
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

theorem norm_gaugeUnit_smul (θ : ℝ) (f : Lp ℂ 2 μ) : ‖gaugeUnit θ • f‖ = ‖f‖ := by
  rw [norm_smul, norm_gaugeUnit, one_mul]

theorem inner_gaugeUnit_smul (θ : ℝ) (f g : Lp ℂ 2 μ) :
    inner ℂ (gaugeUnit θ • f) (gaugeUnit θ • g) = inner ℂ f g := by
  rw [inner_smul_left, inner_smul_right, ← mul_assoc, gaugeUnit_mul_conj, one_mul]

/-- **Weyl covariance of the gauge unitary:** `G_θ B_t(f) = B_t(e^{iθ} f) G_θ`. -/
theorem gaugeOperator_comp_weylOperator (θ t : ℝ) (f : Lp ℂ 2 μ) :
    (gaugeOperator μ θ).comp (weylOperator μ t f) =
      (weylOperator μ t (gaugeUnit θ • f)).comp (gaugeOperator μ θ) := by
  apply fockOperator_ext_exponentialVector μ
  intro g
  simp only [ContinuousLinearMap.comp_apply, weylOperator_exponentialVector,
    gaugeOperator_exponentialVector, weylImage, map_smul]
  simp only [LLFPWeylCandidate.exponent, LLFPWeylCandidate.shift, norm_gaugeUnit_smul,
    inner_gaugeUnit_smul, smul_add, smul_comm (gaugeUnit θ) (Complex.I * (t : ℂ)) f]

/-- Gauge covariance for the scaled Weyl observable `B_ε`. -/
theorem gaugeOperator_comp_exponentialWeyl (θ ε : ℝ) (f : Lp ℂ 2 μ) :
    (gaugeOperator μ θ).comp (exponentialWeyl μ ε f) =
      (exponentialWeyl μ ε (gaugeUnit θ • f)).comp (gaugeOperator μ θ) :=
  gaugeOperator_comp_weylOperator μ θ _ f

/-- **Gauge invariance of the Weyl expectation in a state with `G_θ Ψ = c Ψ`, `‖c‖ = 1`.** -/
theorem inner_exponentialWeyl_gauge_of_eigen (θ ε : ℝ) (f : Lp ℂ 2 μ) (Ψ : FockSpace μ) (c : ℂ)
    (hc : ‖c‖ = 1) (hΨ : gaugeOperator μ θ Ψ = c • Ψ) :
    inner ℂ Ψ (exponentialWeyl μ ε (gaugeUnit θ • f) Ψ) = inner ℂ Ψ (exponentialWeyl μ ε f Ψ) := by
  have h1 : inner ℂ (gaugeOperator μ θ Ψ) (gaugeOperator μ θ (exponentialWeyl μ ε f Ψ)) =
      inner ℂ Ψ (exponentialWeyl μ ε f Ψ) :=
    (gaugeIsometry μ θ).inner_map_map Ψ _
  have h2 : gaugeOperator μ θ (exponentialWeyl μ ε f Ψ) =
      exponentialWeyl μ ε (gaugeUnit θ • f) (gaugeOperator μ θ Ψ) :=
    congrArg (fun T : FockSpace μ →L[ℂ] FockSpace μ => T Ψ)
      (gaugeOperator_comp_exponentialWeyl μ θ ε f)
  rw [h2, hΨ, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc] at h1
  have hcc : (starRingEnd ℂ) c * c = 1 := by
    rw [Complex.conj_mul', hc]; simp
  rwa [hcc, one_mul] at h1

/-- **Gauge invariance for fixed-number states:** for `ψ ∈ Sym^N`, `θ ∈ ℝ`, `ε`, `f ∈ ℋ`,
`<ψ, B_ε(e^{iθ} f) ψ> = <ψ, B_ε(f) ψ>`. -/
theorem inner_exponentialWeyl_gauge_single (θ ε : ℝ) (f : Lp ℂ 2 μ) (N : ℕ)
    (ψ : SymmetricSector μ N) :
    inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε (gaugeUnit θ • f)
          (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)) =
      inner ℂ (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)
        (exponentialWeyl μ ε f (lp.single (E := fun n : ℕ => SymmetricSector μ n) 2 N ψ)) :=
  inner_exponentialWeyl_gauge_of_eigen μ θ ε f _ (gaugeUnit θ ^ N)
    (by rw [norm_pow, norm_gaugeUnit, one_pow]) (gaugeOperator_single μ θ N ψ)

end LLFPQ2021

end LiebLiniger.FixedPeriod.Quantum
end
