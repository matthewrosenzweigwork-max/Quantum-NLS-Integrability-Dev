import LiebLiniger.FixedPeriod.Atomic.S5.S5Charge13Limit

/-! Support-only LLFP-S5-013: convergence of the exact-state expectation of polynomials in
the commuting scaled even charges.  The operator `P(ε Q̂)` is the diagonal operator of the
ORIGINAL Bethe eigenbasis with symbol `P(jointChargeEigenvalues)`; the real and imaginary
parts of the symbol give the self-adjoint `LLFPExtDiag` operators, exactly as for the original
charge operators `LLFPExtChargeFockOp`.
No source theorem or node acceptance is claimed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped BoundedContinuousFunction Topology ENNReal InnerProductSpace
namespace LiebLiniger.FixedPeriod.S5Charge
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004 Conditional.Nls004Node S5Density
open PhysicalQuantiles Conditional.F0007Chain Quantum.PeriodSpectralRescaling NlsGge.Pilot EXT

attribute [local instance] physicalMeasurable physicalBorel

section Operator
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)

theorem jointChargeDiagOp_basis (φ : (F → ℝ) → ℝ) (i : FockIdx) :
    (jointChargeDiagOp L ε hε F φ)
        ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_jointChargeDiagOp_domain L ε hε F φ i⟩ =
      (φ (jointChargeEigenvalues L ε hε F i) : ℂ) • LLFPExtChargeFockBasis L ε hε i :=
  (LLFPExtDiag_eigen (LLFPExtChargeFockBasis L ε hε)
    (fun i => φ (jointChargeEigenvalues L ε hε F i)) i).2

/-- Bridge to the sealed calculus: on bounded continuous tests the diagonal operator acts as
`jointChargeFunctionalCalculus` on its domain. -/
theorem jointChargeDiagOp_eq_functionalCalculus (f : (F → ℝ) →ᵇ ℝ)
    (u : (jointChargeDiagOp L ε hε F f).domain) :
    (jointChargeDiagOp L ε hε F f) u = jointChargeFunctionalCalculus L ε hε F f u := by
  apply basis_ext' (LLFPExtChargeFockBasis L ε hε)
  intro i
  rw [jointChargeFunctionalCalculus_coeff]
  exact LLFPExtDiag_coeff (LLFPExtChargeFockBasis L ε hε)
    (fun i => f (jointChargeEigenvalues L ε hε F i)) u i

/-- The domain of a bounded test operator is the whole Fock space. -/
theorem jointChargeDiagOp_domain_bounded (f : (F → ℝ) →ᵇ ℝ)
    (u : FockSpace (volume : Measure (AddCircle L))) :
    u ∈ (jointChargeDiagOp L ε hε F f).domain := by
  rw [mem_jointChargeDiagOp_domain_iff]
  have hs : Summable (fun i : FockIdx => ‖⟪LLFPExtChargeFockBasis L ε hε i, u⟫_ℂ‖ ^ 2) := by
    have h := (lp.memℓp ((LLFPExtChargeFockBasis L ε hε).repr u)).summable
      (p := 2) (by norm_num)
    simpa [HilbertBasis.repr_apply_apply] using h
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hs.mul_left (‖f‖ ^ 2))
  have h1 := f.norm_coe_le_norm (jointChargeEigenvalues L ε hε F i)
  rw [Real.norm_eq_abs] at h1
  have h2 : f (jointChargeEigenvalues L ε hε F i) ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  exact mul_le_mul_of_nonneg_right h2 (by positivity)

/-- The expectation of a bounded continuous test is the sealed diagonal trace. -/
theorem jointChargeExpectation_bounded {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)
    (f : (F → ℝ) →ᵇ ℝ) :
    jointChargeExpectation L ε hε F hc f =
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
        (gge L ε hε c hc * jointChargeFunctionalCalculus L ε hε F f) := by
  unfold jointChargeExpectation TraceCompression.diagonalTrace
  refine tsum_congr fun i => ?_
  rw [jointChargeTerm_eq L ε hε F hc, ContinuousLinearMap.mul_apply,
    jointChargeFunctionalCalculus_basis, map_smul, inner_smul_right,
    gge_diagonal L ε hε hc]
  push_cast
  ring

/-- The generator `ε Q̂_{2j}` is the case `φ = x ↦ x j`: same domain condition and action as
the original charge operator, with the scalar `ε`. -/
theorem jointChargeDiagOp_generator_action (j : F)
    (u : (jointChargeDiagOp L ε hε F (fun x => x j)).domain) (i : FockIdx) :
    ⟪LLFPExtChargeFockBasis L ε hε i, (jointChargeDiagOp L ε hε F (fun x => x j)) u⟫_ℂ =
      (ε : ℂ) * ((LLFPExtChargeEigenvalue L ε hε j.val i.2 : ℝ) : ℂ) *
        ⟪LLFPExtChargeFockBasis L ε hε i, (u : FockSpace (volume : Measure (AddCircle L)))⟫_ℂ := by
  have h := LLFPExtDiag_coeff (LLFPExtChargeFockBasis L ε hε)
    (fun i => jointChargeEigenvalues L ε hε F i j) u i
  rw [show (jointChargeDiagOp L ε hε F (fun x => x j)) u = LLFPExtDiag (LLFPExtChargeFockBasis L ε hε)
    (fun i => jointChargeEigenvalues L ε hε F i j) u from rfl, h]
  simp only [jointChargeEigenvalues, Complex.ofReal_mul]

theorem jointChargeDiagOp_generator_domain_iff (j : F)
    (u : FockSpace (volume : Measure (AddCircle L))) :
    u ∈ (jointChargeDiagOp L ε hε F (fun x => x j)).domain ↔
      u ∈ (LLFPExtChargeFockOp L ε hε j.val).domain := by
  rw [mem_jointChargeDiagOp_domain_iff]
  unfold LLFPExtChargeFockOp
  rw [LLFPExtDiag_mem_domain_iff]
  have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  have key : ∀ i : FockIdx, (jointChargeEigenvalues L ε hε F i j) ^ 2 *
      ‖⟪LLFPExtChargeFockBasis L ε hε i, u⟫_ℂ‖ ^ 2 =
      ε ^ 2 * (LLFPExtChargeEigenvalue L ε hε j.val i.2 ^ 2 *
        ‖⟪LLFPExtChargeFockBasis L ε hε i, u⟫_ℂ‖ ^ 2) := fun i => by
    simp only [jointChargeEigenvalues]; ring
  simp_rw [key]
  exact summable_mul_left_iff hε2

end Operator

section Polynomial
variable (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (F : Finset ℕ)

/-- `P(ε Q̂)` for a complex polynomial `P` in the commuting scaled charges: the operator sum
`Re P(εQ̂) + i Im P(εQ̂)` of the two self-adjoint diagonal operators of the symbols
`Re P(λ)` and `Im P(λ)`; its natural domain is the intersection of their domains. -/
def polyChargeOp (P : MvPolynomial F ℂ) :
    FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
      FockSpace (volume : Measure (AddCircle L)) :=
  jointChargeDiagOp L ε hε F (fun x => (polyEval P x).re) +
    (Complex.I) • jointChargeDiagOp L ε hε F (fun x => (polyEval P x).im)

theorem basis_mem_polyChargeOp_domain (P : MvPolynomial F ℂ) (i : FockIdx) :
    LLFPExtChargeFockBasis L ε hε i ∈ (polyChargeOp L ε hε F P).domain := by
  unfold polyChargeOp
  rw [LinearPMap.add_domain, LinearPMap.smul_domain]
  exact Submodule.mem_inf.mpr ⟨basis_mem_jointChargeDiagOp_domain L ε hε F _ i,
    basis_mem_jointChargeDiagOp_domain L ε hε F _ i⟩

theorem polyChargeOp_basis (P : MvPolynomial F ℂ) (i : FockIdx) :
    (polyChargeOp L ε hε F P) ⟨LLFPExtChargeFockBasis L ε hε i,
        basis_mem_polyChargeOp_domain L ε hε F P i⟩ =
      polyEval P (jointChargeEigenvalues L ε hε F i) • LLFPExtChargeFockBasis L ε hε i := by
  have h1 := jointChargeDiagOp_basis L ε hε F (fun x => (polyEval P x).re) i
  have h2 := jointChargeDiagOp_basis L ε hε F (fun x => (polyEval P x).im) i
  have hx : (polyChargeOp L ε hε F P) ⟨LLFPExtChargeFockBasis L ε hε i,
        basis_mem_polyChargeOp_domain L ε hε F P i⟩ =
      (jointChargeDiagOp L ε hε F (fun x => (polyEval P x).re))
        ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_jointChargeDiagOp_domain L ε hε F _ i⟩ +
      Complex.I • (jointChargeDiagOp L ε hε F (fun x => (polyEval P x).im))
        ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_jointChargeDiagOp_domain L ε hε F _ i⟩ := rfl
  rw [hx, h1, h2, smul_smul, ← add_smul]
  congr 1
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

variable {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c)

/-- The exact-state expectation `Tr Γ P(εQ̂)`: the diagonal sum over the Bethe basis. -/
def polyChargeExpectation (P : MvPolynomial F ℂ) : ℂ :=
  ∑' i : FockIdx, ⟪LLFPExtChargeFockBasis L ε hε i,
    gge L ε hε c hc ((polyChargeOp L ε hε F P)
      ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_polyChargeOp_domain L ε hε F P i⟩)⟫_ℂ

theorem polyChargeTerm_eq (P : MvPolynomial F ℂ) (i : FockIdx) :
    ⟪LLFPExtChargeFockBasis L ε hε i,
      gge L ε hε c hc ((polyChargeOp L ε hε F P)
        ⟨LLFPExtChargeFockBasis L ε hε i, basis_mem_polyChargeOp_domain L ε hε F P i⟩)⟫_ℂ =
      (ggeSymbol L ε hε c i : ℂ) * polyEval P (jointChargeEigenvalues L ε hε F i) := by
  rw [polyChargeOp_basis, map_smul, inner_smul_right, gge_diagonal L ε hε hc, mul_comm]

theorem polyEval_re_le (P : MvPolynomial F ℂ) (x : F → ℝ) {B : ℝ}
    (h : ‖polyEval P x‖ ≤ B) : |(polyEval P x).re| ≤ B :=
  (Complex.abs_re_le_norm _).trans h

theorem polyEval_im_le (P : MvPolynomial F ℂ) (x : F → ℝ) {B : ℝ}
    (h : ‖polyEval P x‖ ≤ B) : |(polyEval P x).im| ≤ B :=
  (Complex.abs_im_le_norm _).trans h

end Polynomial

section Main
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (P : MvPolynomial F ℂ)

/-- Absolute summability first; then the value of the diagonal trace, for EVERY `ε > 0`. -/
theorem polyChargeExpectation_summable (ε : ℝ) (hε : 0 < ε) :
    Summable (fun i : FockIdx => ‖(ggeSymbol L ε hε c i : ℂ) *
      polyEval P (jointChargeEigenvalues L ε hε F i)‖) ∧
    HasSum (fun i : FockIdx => (ggeSymbol L ε hε c i : ℂ) *
      polyEval P (jointChargeEigenvalues L ε hε F i))
      (((∫ E, quantumDensity L hc ε E * (polyEval P (labelChargeVector L hc F ε E)).re
          ∂fullWeightActionLaw hc L : ℝ) : ℂ) +
        Complex.I * ((∫ E, quantumDensity L hc ε E * (polyEval P (labelChargeVector L hc F ε E)).im
          ∂fullWeightActionLaw hc L : ℝ) : ℂ)) := by
  obtain ⟨G, hG0, hGi, hGb⟩ := envelope_package L hc F P
  have hbre : ∀ᵐ E ∂fullWeightActionLaw hc L,
      |(polyEval P (labelChargeVector L hc F ε E)).re| ≤ G E := by
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    exact polyEval_re_le F P _ ((hGb E hE).1 ε hε)
  have hbim : ∀ᵐ E ∂fullWeightActionLaw hc L,
      |(polyEval P (labelChargeVector L hc F ε E)).im| ≤ G E := by
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    exact polyEval_im_le F P _ ((hGb E hE).1 ε hε)
  have hcre : Continuous (fun x : F → ℝ => (polyEval P x).re) :=
    Complex.continuous_re.comp (polyEval_continuous P)
  have hcim : Continuous (fun x : F → ℝ => (polyEval P x).im) :=
    Complex.continuous_im.comp (polyEval_continuous P)
  have hIre := lifted_integrable L hc F ε hε _ hcre G hG0 hGi hbre
  have hIim := lifted_integrable L hc F ε hε _ hcim G hG0 hGi hbim
  have hSre := hasSum_jointCharge_terms L ε hε F hc _ hcre hIre
  have hSim := hasSum_jointCharge_terms L ε hε F hc _ hcim hIim
  have hnc : Continuous (fun x : F → ℝ => ‖polyEval P x‖) :=
    continuous_norm.comp (polyEval_continuous P)
  have hbn : ∀ᵐ E ∂fullWeightActionLaw hc L,
      |‖polyEval P (labelChargeVector L hc F ε E)‖| ≤ G E := by
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    rw [abs_norm]
    exact (hGb E hE).1 ε hε
  have hIn := lifted_integrable L hc F ε hε _ hnc G hG0 hGi hbn
  have hSn := hasSum_jointCharge_terms L ε hε F hc _ hnc hIn
  refine ⟨hSn.summable.congr fun i => ?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ggeSymbol_nonneg L ε hε i)]
  · have hsum := (Complex.hasSum_ofReal.mpr hSre).add
      ((Complex.hasSum_ofReal.mpr hSim).mul_left Complex.I)
    have hterm : ∀ i : FockIdx, (ggeSymbol L ε hε c i : ℂ) *
        polyEval P (jointChargeEigenvalues L ε hε F i) =
        ((ggeSymbol L ε hε c i *
          (polyEval P (jointChargeEigenvalues L ε hε F i)).re : ℝ) : ℂ) +
        Complex.I * ((ggeSymbol L ε hε c i *
          (polyEval P (jointChargeEigenvalues L ε hε F i)).im : ℝ) : ℂ) := by
      intro i
      apply Complex.ext <;> simp
    rw [funext hterm]
    exact hsum

/-- The exact-state expectation equals the lifted real/imaginary integrals, for every `ε > 0`. -/
theorem polyChargeExpectation_eq (ε : ℝ) (hε : 0 < ε) :
    polyChargeExpectation L ε hε F hc P =
      ((∫ E, quantumDensity L hc ε E * (polyEval P (labelChargeVector L hc F ε E)).re
          ∂fullWeightActionLaw hc L : ℝ) : ℂ) +
        Complex.I * ((∫ E, quantumDensity L hc ε E * (polyEval P (labelChargeVector L hc F ε E)).im
          ∂fullWeightActionLaw hc L : ℝ) : ℂ) := by
  unfold polyChargeExpectation
  simp_rw [polyChargeTerm_eq L ε hε F hc P]
  exact (polyChargeExpectation_summable L hc F P ε hε).2.tsum_eq

/-- **LLFP-S5-013 (support).**  For every finite family `F` of even-charge indices and every
polynomial `P` in the corresponding coordinates, `P(Q)` is integrable under the original
physical Gibbs law, and the exact-state expectation `Tr Γ_ε P(ε Q̂)` (diagonal trace of the
diagonal operator of the original Bethe eigenbasis; absolutely summable for every `ε > 0`)
converges to `∫ P(Q_{2j}(u)) dμ_{W,L}(u)` as `ε ↓ 0`. -/
theorem exact_charge_polynomial_expectation_tendsto :
    Integrable (fun u => MvPolynomial.eval
      (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P) (g30TargetLaw L c) ∧
    Tendsto (fun ε : ℝ => if hε : 0 < ε then polyChargeExpectation L ε hε F hc P else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u, MvPolynomial.eval
        (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P ∂g30TargetLaw L c)) := by
  obtain ⟨G, hG0, hGi, hGb⟩ := envelope_package L hc F P
  have hphys : ∀ u : LLFPPeriodPhysicalL2 L, MvPolynomial.eval
      (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P =
      polyEval P (classicalChargeVector L F u) := by
    intro u
    rw [classicalChargeVector_eq_physical]
    rfl
  simp_rw [hphys]
  have hcre : Continuous (fun x : F → ℝ => (polyEval P x).re) :=
    Complex.continuous_re.comp (polyEval_continuous P)
  have hcim : Continuous (fun x : F → ℝ => (polyEval P x).im) :=
    Complex.continuous_im.comp (polyEval_continuous P)
  have hbre : ∀ᵐ E ∂fullWeightActionLaw hc L,
      (∀ (ε : ℝ), 0 < ε → |(polyEval P (labelChargeVector L hc F ε E)).re| ≤ G E) ∧
        |(polyEval P (actionChargeVector L F E)).re| ≤ G E := by
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    exact ⟨fun ε hε => polyEval_re_le F P _ ((hGb E hE).1 ε hε),
      polyEval_re_le F P _ (hGb E hE).2⟩
  have hbim : ∀ᵐ E ∂fullWeightActionLaw hc L,
      (∀ (ε : ℝ), 0 < ε → |(polyEval P (labelChargeVector L hc F ε E)).im| ≤ G E) ∧
        |(polyEval P (actionChargeVector L F E)).im| ≤ G E := by
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    exact ⟨fun ε hε => polyEval_im_le F P _ ((hGb E hE).1 ε hε),
      polyEval_im_le F P _ (hGb E hE).2⟩
  have hTre := lifted_tendsto L hc F _ hcre G hGi hbre
  have hTim := lifted_tendsto L hc F _ hcim G hGi hbim
  obtain ⟨hIre, hEre⟩ := classical_charge_fun L hc F _ hcre G hGi (hbre.mono fun E h => h.2)
  obtain ⟨hIim, hEim⟩ := classical_charge_fun L hc F _ hcim G hGi (hbim.mono fun E h => h.2)
  have hfun : (fun u : LLFPPeriodPhysicalL2 L => polyEval P (classicalChargeVector L F u)) =
      fun u => (((polyEval P (classicalChargeVector L F u)).re : ℝ) : ℂ) +
        Complex.I * (((polyEval P (classicalChargeVector L F u)).im : ℝ) : ℂ) := by
    funext u
    apply Complex.ext <;> simp
  have hint : Integrable (fun u : LLFPPeriodPhysicalL2 L =>
      polyEval P (classicalChargeVector L F u)) (g30TargetLaw L c) := by
    rw [hfun]
    exact hIre.ofReal.add (hIim.ofReal.const_mul Complex.I)
  refine ⟨hint, ?_⟩
  have hT : ∫ u, polyEval P (classicalChargeVector L F u) ∂g30TargetLaw L c =
      ((∫ E, classicalDensity L (c := c) E * (polyEval P (actionChargeVector L F E)).re
          ∂fullWeightActionLaw hc L : ℝ) : ℂ) +
        Complex.I * ((∫ E, classicalDensity L (c := c) E *
          (polyEval P (actionChargeVector L F E)).im ∂fullWeightActionLaw hc L : ℝ) : ℂ) := by
    have h1 := integral_add hIre.ofReal (hIim.ofReal.const_mul Complex.I)
    rw [hfun]
    refine h1.trans ?_
    rw [integral_const_mul, integral_ofReal, integral_ofReal, hEre, hEim]
    rfl
  rw [hT]
  have hlim := ((Complex.continuous_ofReal.tendsto _).comp hTre).add
    (((Complex.continuous_ofReal.tendsto _).comp hTim).const_mul Complex.I)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  simp only [Function.comp_apply, dif_pos hε']
  exact (polyChargeExpectation_eq L hc F P ε hε').symm

end Main

end LiebLiniger.FixedPeriod.S5Charge
