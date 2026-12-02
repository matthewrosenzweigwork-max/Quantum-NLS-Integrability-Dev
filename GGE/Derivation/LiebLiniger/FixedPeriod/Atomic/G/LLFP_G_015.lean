import LiebLiniger.FixedPeriod.Atomic.G.G015Classical

/-! LLFP-G-015 (support-only; no node acceptance claimed): dominated convergence for the mixed
charge-Weyl observables
`Tr Γ_ε P(ε Q̂) B_ε(f) → ∫ P((Q_{2j}(u))_{j∈F}) exp(2i Re⟨f,u⟩) dμ_{W,L}(u)`.
Quantum side: `diagonalTrace (LLFPExtChargeFockBasis L ε hε) (T_ε * exponentialWeyl ε f)` for a
bounded `T_ε` extending `gge ∘ P(ε Q̂)` from the maximal polynomial domain `G014bPolynomialOp`
(unique by G-014).  Classical side: the same polynomial convention as S5-013. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace LiebLiniger.FixedPeriod.G015
open Spectral Quantum S5003 S5005 Conditional Conditional.Nls004 Conditional.Nls004Node
open G001 S5Charge S5Density PhysicalQuantiles EXT NlsGge.Pilot
open Quantum.PeriodSpectralRescaling

attribute [local instance] S5Charge.physicalMeasurable S5Charge.physicalBorel

section Trace
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (P : MvPolynomial F ℂ) (f : Lp ℂ 2 (volume : Measure (AddCircle L)))
  (ε : ℝ) (hε : 0 < ε)

/-- The Weyl diagonal is bounded by one. -/
theorem norm_betheDiagonal_le_one (E : ℤ → ℝ) :
    ‖betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E‖ ≤ 1 := by
  unfold betheDiagonal
  have h1 : ‖betheEigenstate L ε hε hc E‖ = 1 :=
    (LLFPExtChargeFockBasis L ε hε).orthonormal.norm_eq_one _
  have h2 : ‖exponentialWeyl (volume : Measure (AddCircle L)) ε f (betheEigenstate L ε hε hc E)‖ =
      ‖betheEigenstate L ε hε hc E‖ := by simp
  calc _ ≤ ‖betheEigenstate L ε hε hc E‖ *
        ‖exponentialWeyl (volume : Measure (AddCircle L)) ε f (betheEigenstate L ε hε hc E)‖ :=
      norm_inner_le_norm _ _
    _ = 1 := by rw [h2, h1]; norm_num

/-- The mixed integrand of the quantum trace, in S5-013/Q6-003 variables. -/
def mixedIntegrand (E : ℤ → ℝ) : ℂ :=
  (quantumDensity L hc ε E : ℂ) * polyEval P (labelChargeVector L hc F ε E) *
    LLFPQ6_weylExpectation hc L ε E f

/-- G-014 integrand = mixed integrand, almost surely. -/
theorem g014_integrand_ae :
    (fun E => (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
      betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E) =ᵐ[
        fullWeightActionLaw hc L] mixedIntegrand L hc F P f ε := by
  filter_upwards [admissibleActionSet_ae hc L] with E hE
  unfold mixedIntegrand
  rw [actionPolynomial_eq_polyEval L hc F ε hε P E,
    betheDiagonal_eq_weylExpectation L hc ε hε E hE f,
    quantumDensity_eq_labelDensity L hc ε hε E]

/-- Any bounded extension of `gge ∘ P(εQ̂)` has the G-014 trace, an integral over actions. -/
theorem trace_eq_mixedIntegral
    (T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ] FockSpace (volume : Measure (AddCircle L)))
    (hT : ∀ u : (G014bPolynomialOp L ε hε F P).domain,
      T (u : FockSpace (volume : Measure (AddCircle L))) =
        gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) :
    Integrable (mixedIntegrand L hc F P f ε) (fullWeightActionLaw hc L) ∧
    TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
      (T * exponentialWeyl (volume : Measure (AddCircle L)) ε f) =
      ∫ E, mixedIntegrand L hc F P f ε E ∂fullWeightActionLaw hc L := by
  have hG := Discharged.LLFPG014_discharged L ε hε hc F P f (LLFPExtChargeFockBasis L ε hε)
  obtain ⟨T0, hT0, -⟩ := hG
  have hTe : T = T0 := by
    rw [G014bProduct_unique L ε hε hc F P T hT,
      G014bProduct_unique L ε hε hc F P T0 hT0.1]
  subst hTe
  refine ⟨(G014mixed_integrable L ε hε hc F P
    (exponentialWeyl (volume : Measure (AddCircle L)) ε f)).congr
      (g014_integrand_ae L hc F P f ε hε), ?_⟩
  rw [hT0.2.2.2.2]
  exact integral_congr_ae (g014_integrand_ae L hc F P f ε hε)

end Trace

section Limit
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (P : MvPolynomial F ℂ) (f : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- Dominated convergence of the mixed integrals (S5-008 densities, S3-032/S5-013 charges,
Q6-003 Weyl limit, S5-012 envelope). -/
theorem mixedIntegral_tendsto :
    Tendsto (fun ε : ℝ => ∫ E, mixedIntegrand L hc F P f ε E ∂fullWeightActionLaw hc L)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ E, (classicalDensity L (c := c) E : ℂ) * polyEval P (actionChargeVector L F E) *
        weylSlice L f E ∂fullWeightActionLaw hc L)) := by
  obtain ⟨G, hG0, hGi, hGb⟩ := envelope_package L hc F P
  apply tendsto_integral_filter_of_dominated_convergence
    (fun E => (2 / g30TargetNormalizer L c) * G E)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    exact (trace_eq_mixedIntegral L hc F P f ε hε'
      (LLFPB6_toOperator (G014mixedNuclear L ε hε' (c := c) F P 1))
      (fun u => G014bProduct_eq_gge_polynomial L ε hε' hc F P u)).1.aestronglyMeasurable
  · filter_upwards [quantumNormalizer_eventually_lower L hc, self_mem_nhdsWithin] with ε hε hpos
    have hpos' : 0 < ε := hpos
    filter_upwards [admissibleActionSet_ae hc L] with E hE
    have hbd := quantumDensity_bound_of_lower L hc ε hε E
    have hw : ‖LLFPQ6_weylExpectation hc L ε E f‖ ≤ 1 := by
      rw [← betheDiagonal_eq_weylExpectation L hc ε hpos' E hE f]
      exact norm_betheDiagonal_le_one L hc f ε hpos' E
    unfold mixedIntegrand
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hbd.1]
    calc _ ≤ (2 / g30TargetNormalizer L c) * G E * 1 :=
          mul_le_mul (mul_le_mul hbd.2 ((hGb E hE).1 ε hpos') (norm_nonneg _)
            (div_nonneg (by norm_num) (classicalNormalizer_pos L hc).le)) hw
            (norm_nonneg _) (by have := (hG0 E); have := classicalNormalizer_pos L hc; positivity)
      _ = _ := mul_one _
  · exact hGi.const_mul _
  · filter_upwards [(llfp_s5_008 L hc).2.1, charge_vector_limit_ae L hc F,
      admissibleActionSet_ae hc L] with E hD hQ hE
    have h1 := (Complex.continuous_ofReal.tendsto _).comp hD
    have h2 := ((polyEval_continuous P).tendsto _).comp (hQ (fun _ => 1))
    have h3 : Tendsto (fun ε : ℝ => LLFPQ6_weylExpectation hc L ε E f) (𝓝[>] (0 : ℝ))
        (𝓝 (weylSlice L f E)) := by
      rw [weylSlice_eq_angleLaw L hc E hE f]
      exact Discharged.LLFPQ6003_discharged (actionsOfAdmissible L hc E hE) f
    exact (h1.mul h2).mul h3

end Limit

section Main
variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (hc : NlsGge.CoefficientBounds c) (F : Finset ℕ)
  (P : MvPolynomial F ℂ) (f : Lp ℂ 2 (volume : Measure (AddCircle L)))

/-- **LLFP-G-015.**  For every family `T_ε` of bounded operators extending `gge ∘ P(ε Q̂)` from the
maximal polynomial domain `G014bPolynomialOp` (by G-014 such a `T_ε` exists, is unique and trace
class for every `ε > 0`), the classical mixed observable is `g30TargetLaw`-integrable and
`Tr (T_ε B_ε(f)) = diagonalTrace (Bethe basis) (T_ε * B_ε(f))` converges to its integral. -/
theorem mixed_charge_weyl_tendsto
    (T : ∀ ε : ℝ, 0 < ε → FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)))
    (hT : ∀ (ε : ℝ) (hε : 0 < ε), ∀ u : (G014bPolynomialOp L ε hε F P).domain,
      T ε hε (u : FockSpace (volume : Measure (AddCircle L))) =
        gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) :
    Integrable (fun u : LLFPPeriodPhysicalL2 L => MvPolynomial.eval
      (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
        Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))) (g30TargetLaw L c) ∧
    Tendsto (fun ε : ℝ => if hε : 0 < ε then
        TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
          (T ε hε * exponentialWeyl (volume : Measure (AddCircle L)) ε f) else 0)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ u : LLFPPeriodPhysicalL2 L, MvPolynomial.eval
        (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
          Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂g30TargetLaw L c)) := by
  have hphys : ∀ u : LLFPPeriodPhysicalL2 L, MvPolynomial.eval
      (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P =
      polyEval P (classicalChargeVector L F u) := by
    intro u
    rw [classicalChargeVector_eq_physical]
    rfl
  simp_rw [hphys]
  obtain ⟨hI, hEq⟩ := classical_mixed_integral L hc F P f
  refine ⟨hI, ?_⟩
  have hEq' : ∫ u : LLFPPeriodPhysicalL2 L, polyEval P (classicalChargeVector L F u) *
      Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂g30TargetLaw L c =
      ∫ E, (classicalDensity L (c := c) E : ℂ) * polyEval P (actionChargeVector L F E) *
        weylSlice L f E ∂fullWeightActionLaw hc L := hEq
  rw [hEq']
  apply (mixedIntegral_tendsto L hc F P f).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : 0 < ε := hε
  simp only [hε', ↓reduceDIte]
  exact (trace_eq_mixedIntegral L hc F P f ε hε' (T ε hε') (hT ε hε')).2.symm

/-- The G-014 package for the same family: for every `ε > 0` there is a unique bounded extension,
and it is trace class together with its right Weyl product, with trace the label integral;
so the hypothesis of `mixed_charge_weyl_tendsto` is satisfiable, and the limit statement holds
for that family. -/
theorem mixed_charge_weyl_tendsto_G014 :
    ∃ T : ∀ ε : ℝ, 0 < ε → FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
        FockSpace (volume : Measure (AddCircle L)),
      (∀ (ε : ℝ) (hε : 0 < ε),
        (∀ u : (G014bPolynomialOp L ε hε F P).domain,
          T ε hε (u : FockSpace (volume : Measure (AddCircle L))) =
            gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) ∧
        TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε) (T ε hε) ∧
        TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε)
          (T ε hε * exponentialWeyl (volume : Measure (AddCircle L)) ε f) ∧
        Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
          G014actionPolynomial L ε hε hc F P E *
          betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E)
          (fullWeightActionLaw hc L) ∧
        TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
          (T ε hε * exponentialWeyl (volume : Measure (AddCircle L)) ε f) =
          ∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
            betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E
            ∂fullWeightActionLaw hc L) ∧
      Integrable (fun u : LLFPPeriodPhysicalL2 L => MvPolynomial.eval
        (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
          Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ))) (g30TargetLaw L c) ∧
      Tendsto (fun ε : ℝ => if hε : 0 < ε then
          TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
            (T ε hε * exponentialWeyl (volume : Measure (AddCircle L)) ε f) else 0)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∫ u : LLFPPeriodPhysicalL2 L, MvPolynomial.eval
          (fun j : F => ((LLFPB4_physicalCharge L j.val u : ℝ) : ℂ)) P *
            Complex.exp (2 * Complex.I * (((inner ℂ f u).re : ℝ) : ℂ)) ∂g30TargetLaw L c)) := by
  have key : ∀ (ε : ℝ) (hε : 0 < ε), ∃ T : FockSpace (volume : Measure (AddCircle L)) →L[ℂ]
      FockSpace (volume : Measure (AddCircle L)),
      (∀ u : (G014bPolynomialOp L ε hε F P).domain,
        T (u : FockSpace (volume : Measure (AddCircle L))) =
          gge L ε hε c hc (G014bPolynomialOp L ε hε F P u)) ∧
      TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε) T ∧
      TraceCompression.IsTraceClass (LLFPExtChargeFockBasis L ε hε)
        (T * exponentialWeyl (volume : Measure (AddCircle L)) ε f) ∧
      Integrable (fun E => (labelDensity L ε hε hc E : ℂ) *
        G014actionPolynomial L ε hε hc F P E *
        betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E)
        (fullWeightActionLaw hc L) ∧
      TraceCompression.diagonalTrace (LLFPExtChargeFockBasis L ε hε)
        (T * exponentialWeyl (volume : Measure (AddCircle L)) ε f) =
        ∫ E, (labelDensity L ε hε hc E : ℂ) * G014actionPolynomial L ε hε hc F P E *
          betheDiagonal L ε hε hc (exponentialWeyl (volume : Measure (AddCircle L)) ε f) E
          ∂fullWeightActionLaw hc L :=
    fun ε hε => (Discharged.LLFPG014_discharged L ε hε hc F P f
      (LLFPExtChargeFockBasis L ε hε)).exists
  choose T hT using key
  exact ⟨T, hT, mixed_charge_weyl_tendsto L hc F P f T fun ε hε => (hT ε hε).1⟩

end Main

end LiebLiniger.FixedPeriod.G015
