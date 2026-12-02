import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Operator.Bilinear
import LiebLiniger.FixedPeriod.Quantum.SymmetricSubspacePureSpan
import LiebLiniger.FixedPeriod.Quantum.ModeComplementGram
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import LiebLiniger.FixedPeriod.Quantum.MixedTensor
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Tactic

/-! Source-only Q2-017 coalesced proposal. Original command blocks are copied
verbatim under separate section scopes; no compilation or acceptance claimed. -/

-- Original LiebLiniger.FixedPeriod.Quantum.PhysicalHaarL2; body SHA256 7b5df5e5f2b3cf9e137da3a26b86e9dbcff4d686840e0145274e59224a4af57a
section LLFPQ2017OriginalFile01

/-! The genuine physical-volume / probability-Haar L2 unitary on AddCircle L.
The two actual measure classes agree before any toLp is constructed. The
unitary is complex linear, with forward sqrt(L) and inverse 1/sqrt(L).
No Sobolev, Fourier completeness, Birkhoff or inverse premise is assumed.
SOURCE-ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

private theorem periodScale_pos : 0 < ENNReal.ofReal L :=
  ENNReal.ofReal_pos.mpr (Fact.out : 0 < L)

private theorem periodScale_finite : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The actual Haar measure has finite positive reciprocal physical scale. -/
private theorem haar_eq_inv_period_smul_volume :
    (AddCircle.haarAddCircle : Measure (AddCircle L)) =
      ENNReal.ofReal L⁻¹ • (volume : Measure (AddCircle L)) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle,smul_smul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Fact.out : 0 < L).le),
    inv_mul_cancel₀ (Fact.out : 0 < L).ne', ENNReal.ofReal_one,one_smul]

private theorem physical_ae_iff_haar (p : AddCircle L → Prop) :
    (∀ᵐ x ∂(volume : Measure (AddCircle L)), p x) ↔
      ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure (AddCircle L)), p x := by
  rw [AddCircle.volume_eq_smul_haarAddCircle,
    Measure.ae_ennreal_smul_measure_eq (periodScale_pos L).ne']

private theorem physical_memLp_haar (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    MemLp u 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
  rw [haar_eq_inv_period_smul_volume L]
  exact (Lp.memLp u).smul_measure ENNReal.ofReal_ne_top

private theorem haar_memLp_physical
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    MemLp v 2 (volume : Measure (AddCircle L)) := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  exact (Lp.memLp v).smul_measure (periodScale_finite L)

private def physicalToHaarRaw (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) :=
  (physical_memLp_haar L u).toLp u

private def haarToPhysicalRaw
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  (haar_memLp_physical L v).toLp v

private theorem physicalToHaarRaw_coe (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalToHaarRaw L u =ᵐ[AddCircle.haarAddCircle] u := MemLp.coeFn_toLp _

private theorem haarToPhysicalRaw_coe
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    haarToPhysicalRaw L v =ᵐ[(volume : Measure (AddCircle L))] v := MemLp.coeFn_toLp _

private theorem physicalToHaarRaw_add
    (u v : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalToHaarRaw L (u+v) = physicalToHaarRaw L u+physicalToHaarRaw L v := by
  apply Lp.ext
  have hsource := (physical_ae_iff_haar L _).mp (Lp.coeFn_add u v)
  filter_upwards [physicalToHaarRaw_coe L (u+v),physicalToHaarRaw_coe L u,
    physicalToHaarRaw_coe L v,Lp.coeFn_add (physicalToHaarRaw L u) (physicalToHaarRaw L v),
    hsource] with x hsum hu hv hout hin
  rw [hsum,hout]
  change (u+v) x = physicalToHaarRaw L u x+physicalToHaarRaw L v x
  rw [hin,hu,hv]
  rfl

private theorem physicalToHaarRaw_smul (c : ℂ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalToHaarRaw L (c • u) = c • physicalToHaarRaw L u := by
  apply Lp.ext
  have hsource := (physical_ae_iff_haar L _).mp (Lp.coeFn_smul c u)
  filter_upwards [physicalToHaarRaw_coe L (c • u),physicalToHaarRaw_coe L u,
    Lp.coeFn_smul c (physicalToHaarRaw L u),hsource] with x hcu hu hout hin
  rw [hcu,hout]
  change (c • u) x = c*physicalToHaarRaw L u x
  rw [hin,hu]
  rfl

private theorem haarToPhysicalRaw_smul (c : ℂ)
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    haarToPhysicalRaw L (c • v) = c • haarToPhysicalRaw L v := by
  apply Lp.ext
  have hsource := (physical_ae_iff_haar L _).mpr (Lp.coeFn_smul c v)
  filter_upwards [haarToPhysicalRaw_coe L (c • v),haarToPhysicalRaw_coe L v,
    Lp.coeFn_smul c (haarToPhysicalRaw L v),hsource] with x hcv hv hout hin
  rw [hcv,hout]
  change (c • v) x = c*haarToPhysicalRaw L v x
  rw [hin,hv]
  rfl

private theorem physicalHaarRaw_left_inverse
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    haarToPhysicalRaw L (physicalToHaarRaw L u) = u := by
  apply Lp.ext
  have hrep := (physical_ae_iff_haar L _).mpr (physicalToHaarRaw_coe L u)
  filter_upwards [haarToPhysicalRaw_coe L (physicalToHaarRaw L u),hrep] with x h1 h2
  exact h1.trans h2

private theorem physicalHaarRaw_right_inverse
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    physicalToHaarRaw L (haarToPhysicalRaw L v) = v := by
  apply Lp.ext
  have hrep := (physical_ae_iff_haar L _).mp (haarToPhysicalRaw_coe L v)
  filter_upwards [physicalToHaarRaw_coe L (haarToPhysicalRaw L v),hrep] with x h1 h2
  exact h1.trans h2

/-- True L2 norm-square integral, with integrability supplied by actual Lp2
membership before the later physical/Haar measure-scaling calculation. -/
private theorem integral_norm_sq_L2 {A : Type*} [MeasurableSpace A]
    (ν : Measure A) (u : Lp ℂ 2 ν) :
    Integrable (fun x => ‖u x‖^2) ν ∧ (∫ x, ‖u x‖^2 ∂ν) = ‖u‖^2 := by
  refine ⟨(Lp.memLp u).norm.integrable_sq, ?_⟩
  calc
    _ = ∫ x, Complex.re (inner ℂ (u x) (u x)) ∂ν := by
      exact integral_congr_ae (ae_of_all _ fun x => norm_sq_eq_re_inner (𝕜 := ℂ) (u x))
    _ = Complex.re (inner ℂ u u) := by
      rw [MeasureTheory.L2.inner_def]
      exact integral_re (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) u u)
    _ = ‖u‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm

private theorem physicalToHaarRaw_norm_sq
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖u‖^2 = L*‖physicalToHaarRaw L u‖^2 := by
  have hu := integral_norm_sq_L2 (volume : Measure (AddCircle L)) u
  have hv := integral_norm_sq_L2 (AddCircle.haarAddCircle : Measure (AddCircle L))
    (physicalToHaarRaw L u)
  have hrep := physicalToHaarRaw_coe L u
  have heq : (∫ x : AddCircle L, ‖u x‖^2 ∂AddCircle.haarAddCircle) =
      ∫ x : AddCircle L, ‖physicalToHaarRaw L u x‖^2 ∂AddCircle.haarAddCircle := by
    apply integral_congr_ae
    filter_upwards [hrep] with x hx
    rw [hx]
  calc
    _ = ∫ x : AddCircle L, ‖u x‖^2 := hu.2.symm
    _ = L*(∫ x : AddCircle L, ‖u x‖^2 ∂AddCircle.haarAddCircle) := by
      let f : AddCircle L → ℝ := fun x => ‖u x‖^2
      change (∫ x : AddCircle L, f x ∂(volume : Measure (AddCircle L))) =
        L*(∫ x : AddCircle L, f x ∂AddCircle.haarAddCircle)
      rw [AddCircle.volume_eq_smul_haarAddCircle,integral_smul_measure,
        ENNReal.toReal_ofReal (Fact.out : 0 < L).le,smul_eq_mul]
    _ = L*‖physicalToHaarRaw L u‖^2 := by rw [heq,hv.2]

/-- Actual complex unitary from physical length-L volume to normalized Haar.
Forward is sqrt(L) times the SAME representative; inverse is its reciprocal. -/
def physicalHaarL2Equiv :
    Lp ℂ 2 (volume : Measure (AddCircle L)) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) := by
  have hc : (Real.sqrt L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Fact.out : 0 < L)).ne'
  refine
    { toFun := fun u => (Real.sqrt L : ℂ) • physicalToHaarRaw L u
      invFun := fun v => (Real.sqrt L : ℂ)⁻¹ • haarToPhysicalRaw L v
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_
      map_smul' := ?_
      norm_map' := ?_ }
  · intro u v
    rw [physicalToHaarRaw_add,smul_add]
  · intro c u
    rw [physicalToHaarRaw_smul,smul_comm]
    rfl
  · intro u
    change (Real.sqrt L : ℂ)⁻¹ •
      haarToPhysicalRaw L ((Real.sqrt L : ℂ) • physicalToHaarRaw L u) = u
    rw [haarToPhysicalRaw_smul,physicalHaarRaw_left_inverse,smul_smul,
      inv_mul_cancel₀ hc,one_smul]
  · intro v
    change (Real.sqrt L : ℂ) •
      physicalToHaarRaw L ((Real.sqrt L : ℂ)⁻¹ • haarToPhysicalRaw L v) = v
    rw [physicalToHaarRaw_smul,physicalHaarRaw_right_inverse,smul_smul,
      mul_inv_cancel₀ hc,one_smul]
  · intro u
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg u)).mp
    calc
      _ = (Real.sqrt L)^2*‖physicalToHaarRaw L u‖^2 := by
        change ‖(Real.sqrt L : ℂ) • physicalToHaarRaw L u‖^2 =
          (Real.sqrt L)^2*‖physicalToHaarRaw L u‖^2
        rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg L),mul_pow]
      _ = L*‖physicalToHaarRaw L u‖^2 := by rw [Real.sq_sqrt (Fact.out : 0 < L).le]
      _ = ‖u‖^2 := (physicalToHaarRaw_norm_sq L u).symm

/-- Pointwise representative formula on normalized Haar; equivalently also
physical-volume AE because the measures have the same null sets. -/
theorem physicalHaarL2Equiv_coeFn
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalHaarL2Equiv L u =ᵐ[AddCircle.haarAddCircle]
      fun x => (Real.sqrt L : ℂ)*u x := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt L : ℂ) (physicalToHaarRaw L u),
    physicalToHaarRaw_coe L u] with x h1 h2
  change ((Real.sqrt L : ℂ) • physicalToHaarRaw L u) x = (Real.sqrt L : ℂ)*u x
  rw [h1]
  change (Real.sqrt L : ℂ)*physicalToHaarRaw L u x = _
  rw [h2]

theorem physicalHaarL2Equiv_symm_coeFn
    (v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    (physicalHaarL2Equiv L).symm v =ᵐ[(volume : Measure (AddCircle L))]
      fun x => (Real.sqrt L : ℂ)⁻¹*v x := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt L : ℂ)⁻¹ (haarToPhysicalRaw L v),
    haarToPhysicalRaw_coe L v] with x h1 h2
  change ((Real.sqrt L : ℂ)⁻¹ • haarToPhysicalRaw L v) x = (Real.sqrt L : ℂ)⁻¹*v x
  rw [h1]
  change (Real.sqrt L : ℂ)⁻¹*haarToPhysicalRaw L v x = _
  rw [h2]

end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile01

-- Original LiebLiniger.FixedPeriod.Quantum.FourierProjectionC1; body SHA256 be63ea9b39b2a58edb5fa591f1b93f27fda83a47112a92d17b6df9b12c3c41ac
section LLFPQ2017OriginalFile02

/-! Q4-009 generic analytic contract. P are genuine specified real CLMs;
contraction, self-adjointness and strong convergence are the packet's explicit
projection prerequisites, not a C1-convergence premise. The physical Fourier
producer is separate. Near-compact Heine--Cantor is the finite-cover content of
the source compact-envelope route: continuity is used uniformly for x in K and
y near x, even if y lies outside K. No operator-norm P_n -> Id is asserted.
UNCOMPILED author scratch. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology
namespace LiebLiniger.FixedPeriod.Quantum

/-- Strong convergence of specified contractions is uniform on every compact
set. The conclusion is earned by actual equicontinuity and compact Ascoli. -/
theorem contracting_strong_uniform_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℕ → E →L[ℝ] E) (hcontract : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hstrong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (K : Set E) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => P n x) (fun x => x) atTop K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : ℕ → K → E := fun n x => P n x
  have hLip : ∀ n, LipschitzWith 1 (F n) := by
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [F, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub,
      Subtype.dist_eq] using hcontract n ((x : E) - (y : E))
  have heq : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous F 1 hLip).equicontinuous
  have hp : Tendsto F atTop (𝓝 (fun x : K => (x : E))) :=
    tendsto_pi_nhds.mpr fun x => hstrong x
  have hu := (heq.tendsto_uniformFun_iff_pi atTop (fun x : K => (x : E))).mpr hp
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Function.comp_def, F, UniformFun.toFun_ofFun] using
    (UniformFun.tendsto_iff_tendstoUniformly.mp hu)

/-- Explicit near-compact continuity transport. All approximating points may
lie outside K: global continuity earns the required finite-cover estimate. -/
theorem uniform_compact_postcompose {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    (P : ℕ → E → E) (K : Set E) (hK : IsCompact K)
    (hP : TendstoUniformlyOn P (fun x => x) atTop K)
    (g : E → F) (hg : Continuous g) :
    TendstoUniformlyOn (fun n x => g (P n x)) g atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hP ⊢
  intro ε hε
  have hεu : {p : F × F | dist p.1 p.2 < ε} ∈ uniformity F :=
    Metric.uniformity_basis_dist.mem_iff.mpr ⟨ε, hε, Set.Subset.rfl⟩
  have hnear := hK.uniformContinuousAt_of_continuousAt g
    (fun x _ => hg.continuousAt) hεu
  obtain ⟨δ, hδ, hsub⟩ := Metric.uniformity_basis_dist.mem_iff.mp hnear
  filter_upwards [hP δ hδ] with n hn x hx
  exact @hsub (x, P n x) (hn x hx) hx

private def projectionRieszRe {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] ℂ) : H :=
  (InnerProductSpace.toDual ℝ H).symm (Complex.reCLM.comp A)

private def projectionRieszIm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] ℂ) : H :=
  (InnerProductSpace.toDual ℝ H).symm (Complex.imCLM.comp A)

private theorem projectionRieszRe_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] ℂ) (v : H) : inner ℝ (projectionRieszRe A) v = (A v).re := by
  exact congrArg (fun L : H →L[ℝ] ℝ => L v)
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply (Complex.reCLM.comp A))

private theorem projectionRieszIm_pairing {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (A : H →L[ℝ] ℂ) (v : H) : inner ℝ (projectionRieszIm A) v = (A v).im := by
  exact congrArg (fun L : H →L[ℝ] ℝ => L v)
    ((InnerProductSpace.toDual ℝ H).apply_symm_apply (Complex.imCLM.comp A))

/-- Finite-output Riesz contraction estimate. Its right side is strong
projection error on TWO actual vectors, never ||P-Id|| on the unit ball. -/
theorem selfadjoint_pullback_norm_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : H →L[ℝ] H) (hself : ∀ x y, inner ℝ (P x) y = inner ℝ x (P y))
    (A : H →L[ℝ] ℂ) :
    ‖A.comp P - A‖ ≤ ‖P (projectionRieszRe A) - projectionRieszRe A‖ +
      ‖P (projectionRieszIm A) - projectionRieszIm A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro v
  have hre : ((A.comp P - A) v).re =
      inner ℝ (P (projectionRieszRe A) - projectionRieszRe A) v := by
    rw [inner_sub_left, hself, projectionRieszRe_pairing, projectionRieszRe_pairing]
    rfl
  have him : ((A.comp P - A) v).im =
      inner ℝ (P (projectionRieszIm A) - projectionRieszIm A) v := by
    rw [inner_sub_left, hself, projectionRieszIm_pairing, projectionRieszIm_pairing]
    rfl
  calc
    ‖(A.comp P - A) v‖ ≤ |((A.comp P - A) v).re| + |((A.comp P - A) v).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ ≤ ‖P (projectionRieszRe A) - projectionRieszRe A‖ * ‖v‖ +
        ‖P (projectionRieszIm A) - projectionRieszIm A‖ * ‖v‖ := by
      rw [hre, him]
      exact add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = _ := by ring

/-- The whole generic Q4-009 packet contract. H is an actual complete real
Hilbert space (in particular the underlying real space of physical complex
L2). P_n are specified contracting self-adjoint CLMs converging strongly;
K is any compact set, including empty K. b is globally real C1. Values and
ACTUAL real Frechet derivatives of the SAME b o P_n converge uniformly on K
in complex norm and operator norm. No finite-dimensionality or derivative
convergence is hidden among the hypotheses. The physical Fourier family
will supply the projection prerequisites concretely. -/
theorem finiteProjection_C1_uniform {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : ℕ → H →L[ℝ] H) (hcontract : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hself : ∀ n x y, inner ℝ (P n x) y = inner ℝ x (P n y))
    (hstrong : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (K : Set H) (hK : IsCompact K) (b : H → ℂ) (hb : ContDiff ℝ 1 b) :
    TendstoUniformlyOn (fun n u => b (P n u)) b atTop K ∧
    TendstoUniformlyOn (fun n u => fderiv ℝ (fun v => b (P n v)) u)
      (fderiv ℝ b) atTop K := by
  have hPu := contracting_strong_uniform_compact P hcontract hstrong K hK
  have hDb : Continuous (fderiv ℝ b) := hb.continuous_fderiv (by norm_num)
  have hD := uniform_compact_postcompose (fun n x => P n x) K hK hPu (fderiv ℝ b) hDb
  let X : H → H := fun u => projectionRieszRe (fderiv ℝ b u)
  let Y : H → H := fun u => projectionRieszIm (fderiv ℝ b u)
  have hX : Continuous X :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ H ℂ ℝ) Complex.reCLM).continuous.comp hDb)
  have hY : Continuous Y :=
    (InnerProductSpace.toDual ℝ H).symm.continuous.comp
      (((ContinuousLinearMap.compL ℝ H ℂ ℝ) Complex.imCLM).continuous.comp hDb)
  have hPX := (contracting_strong_uniform_compact P hcontract hstrong (X '' K)
    (hK.image hX)).comp X
  have hPY := (contracting_strong_uniform_compact P hcontract hstrong (Y '' K)
    (hK.image hY)).comp Y
  have hPX' : TendstoUniformlyOn (fun n u => P n (X u)) X atTop K :=
    hPX.mono fun u hu => ⟨u, hu, rfl⟩
  have hPY' : TendstoUniformlyOn (fun n u => P n (Y u)) Y atTop K :=
    hPY.mono fun u hu => ⟨u, hu, rfl⟩
  refine ⟨uniform_compact_postcompose (fun n x => P n x) K hK hPu b hb.continuous, ?_⟩
  have hPn (n : ℕ) : ‖P n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    simpa only [one_mul] using hcontract n v
  rw [Metric.tendstoUniformlyOn_iff] at hD hPX' hPY' ⊢
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  filter_upwards [hD (ε / 3) hε3, hPX' (ε / 3) hε3, hPY' (ε / 3) hε3]
    with n hnD hnX hnY u hu
  have hchain := ((hb.differentiable (by norm_num) (P n u)).hasFDerivAt.comp u
    (P n).hasFDerivAt).fderiv
  change fderiv ℝ (fun v => b (P n v)) u = (fderiv ℝ b (P n u)).comp (P n) at hchain
  rw [hchain, dist_eq_norm, norm_sub_rev]
  have hsplit : (fderiv ℝ b (P n u)).comp (P n) - fderiv ℝ b u =
      (fderiv ℝ b (P n u) - fderiv ℝ b u).comp (P n) +
        ((fderiv ℝ b u).comp (P n) - fderiv ℝ b u) := by
    ext v
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply]
    abel
  rw [hsplit]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hfirst : ‖(fderiv ℝ b (P n u) - fderiv ℝ b u).comp (P n)‖ < ε / 3 := by
    apply lt_of_le_of_lt (ContinuousLinearMap.opNorm_comp_le _ _)
    apply lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hPn n))
    simpa only [dist_eq_norm, norm_sub_rev] using hnD u hu
  have hsecond : ‖(fderiv ℝ b u).comp (P n) - fderiv ℝ b u‖ < ε / 3 + ε / 3 := by
    apply lt_of_le_of_lt (selfadjoint_pullback_norm_le (P n) (hself n) (fderiv ℝ b u))
    apply add_lt_add
    · simpa only [X, dist_eq_norm, norm_sub_rev] using hnX u hu
    · simpa only [Y, dist_eq_norm, norm_sub_rev] using hnY u hu
  linarith
end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile02

-- Original LiebLiniger.FixedPeriod.Quantum.PhysicalFourierProjectionC1; body SHA256 247c3158316291a25fdf2e81f923d159fd852ff293568415ccbbdeea6a5737be
section LLFPQ2017OriginalFile03

/-! Actual full Fourier projections on physical length-L volume. The unitary
is the earned sqrt(L) physical/Haar change of measure, not an identification
of the two measures. All modes -N,...,N, including zero, are retained.
SOURCE-ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology BigOperators ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum
variable (L : ℝ) [Fact (0 < L)]

/-- The complete symmetric cutoff, with zero present even at N=0. -/
def fullFourierModes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)

theorem fullFourierModes_tendsto : Tendsto fullFourierModes atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro N M hNM k hk
    simp only [fullFourierModes, Finset.mem_Icc] at hk ⊢
    omega
  · intro k
    refine ⟨k.natAbs, ?_⟩
    simp only [fullFourierModes, Finset.mem_Icc]
    omega

/-- Literal finite Fourier sum bundled as an actual complex CLM. -/
def haarFullFourierProjection (N : ℕ) :
    Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) →L[ℂ]
      Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L)) :=
  ∑ m ∈ fullFourierModes N,
    (innerSL ℂ (fourierBasis (T := L) m)).smulRight (fourierBasis (T := L) m)

theorem haarFullFourierProjection_apply (N : ℕ)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    haarFullFourierProjection L N u = ∑ m ∈ fullFourierModes N,
      inner ℂ (fourierBasis (T := L) m) u • fourierBasis (T := L) m := by
  simp only [haarFullFourierProjection, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem haarFullFourierProjection_selfadjoint (N : ℕ)
    (u v : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    inner ℂ (haarFullFourierProjection L N u) v =
      inner ℂ u (haarFullFourierProjection L N v) := by
  rw [haarFullFourierProjection_apply, haarFullFourierProjection_apply]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_conj_symm]
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem haarFullFourierProjection_norm_le (N : ℕ)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    ‖haarFullFourierProjection L N u‖ ≤ ‖u‖ := by
  have hsq : ‖haarFullFourierProjection L N u‖ ^ 2 =
      ∑ m ∈ fullFourierModes N, ‖inner ℂ (fourierBasis (T := L) m) u‖ ^ 2 := by
    rw [@InnerProductSpace.norm_sq_eq_re_inner ℂ]
    rw [haarFullFourierProjection_apply, sum_inner]
    simp only [inner_smul_left, map_sum]
    apply Finset.sum_congr rfl
    intro m hm
    rw [(fourierBasis (T := L)).orthonormal.inner_right_sum
      (fun k => inner ℂ (fourierBasis (T := L) k) u) hm]
    simpa only [RCLike.inner_apply'] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)
        (inner ℂ (fourierBasis (T := L) m) u)).symm
  have hb := (fourierBasis (T := L)).orthonormal.sum_inner_products_le u
    (s := fullFourierModes N)
  rw [← hsq] at hb
  nlinarith [norm_nonneg (haarFullFourierProjection L N u), norm_nonneg u]

/-- Idempotence is earned for the literal finite sum. -/
theorem haarFullFourierProjection_idempotent (N : ℕ)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    haarFullFourierProjection L N (haarFullFourierProjection L N u) =
      haarFullFourierProjection L N u := by
  simp only [haarFullFourierProjection_apply]
  apply Finset.sum_congr rfl
  intro m hm
  rw [(fourierBasis (T := L)).orthonormal.inner_right_sum
    (fun k => inner ℂ (fourierBasis (T := L) k) u) hm]

/-- The exact nested full Fourier cutoff, with no omission of negative modes. -/
theorem haarFullFourierProjection_nested (N M : ℕ) (hNM : N ≤ M)
    (u : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    haarFullFourierProjection L N (haarFullFourierProjection L M u) =
      haarFullFourierProjection L N u := by
  simp only [haarFullFourierProjection_apply]
  apply Finset.sum_congr rfl
  intro m hm
  have hmM : m ∈ fullFourierModes M := by
    simp only [fullFourierModes, Finset.mem_Icc] at hm ⊢
    omega
  rw [(fourierBasis (T := L)).orthonormal.inner_right_sum
    (fun k => inner ℂ (fourierBasis (T := L) k) u) hmM]

theorem haarFullFourierProjection_tendsto
    (u : Lp ℂ 2 (AddCircle.haarAddCircle : Measure (AddCircle L))) :
    Tendsto (fun N => haarFullFourierProjection L N u) atTop (𝓝 u) := by
  have h := ((fourierBasis (T := L)).hasSum_repr u).comp fullFourierModes_tendsto
  simpa only [haarFullFourierProjection_apply, HilbertBasis.repr_apply_apply,
    Function.comp_def] using h

/-- SAME orthogonal Fourier projection on physical volume, conjugated by the
actual complex unitary. Its physical normalized modes are e_m/sqrt(L). -/
def physicalFullFourierProjection (N : ℕ) :
    Lp ℂ 2 (volume : Measure (AddCircle L)) →L[ℂ]
      Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  (physicalHaarL2Equiv L).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((haarFullFourierProjection L N).comp
      (physicalHaarL2Equiv L).toContinuousLinearEquiv.toContinuousLinearMap)

theorem physicalFullFourierProjection_apply (N : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalFullFourierProjection L N u = (physicalHaarL2Equiv L).symm
      (haarFullFourierProjection L N (physicalHaarL2Equiv L u)) := rfl

/-- The actual physical orthonormal mode, with norm one in length-L volume. -/
def physicalFourierMode (m : ℤ) : Lp ℂ 2 (volume : Measure (AddCircle L)) :=
  (physicalHaarL2Equiv L).symm (fourierBasis (T := L) m)

/-- Actual representatives bind the transported basis to source Fourier modes;
the normalization is exactly reciprocal sqrt(L), not reciprocal L. -/
theorem physicalFourierMode_coeFn (m : ℤ) :
    physicalFourierMode L m =ᵐ[(volume : Measure (AddCircle L))]
      (fun x => (Real.sqrt L : ℂ)⁻¹ * fourier (T := L) m x) := by
  have hfourier : (fourierBasis (T := L) m : AddCircle L → ℂ) =ᵐ[
      (volume : Measure (AddCircle L))] (fourier (T := L) m) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle,
      Measure.ae_ennreal_smul_measure_eq
        (ENNReal.ofReal_pos.mpr (Fact.out : 0 < L)).ne']
    simpa only [coe_fourierBasis] using coeFn_fourierLp (T := L) 2 m
  filter_upwards [physicalHaarL2Equiv_symm_coeFn L (fourierBasis (T := L) m), hfourier]
    with x hx hm
  exact hx.trans (congrArg (fun z : ℂ => (Real.sqrt L : ℂ)⁻¹ * z) hm)

/-- Literal source orthogonal Fourier sum in physical volume. -/
theorem physicalFullFourierProjection_sum (N : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalFullFourierProjection L N u = ∑ m ∈ fullFourierModes N,
      inner ℂ (physicalFourierMode L m) u • physicalFourierMode L m := by
  rw [physicalFullFourierProjection_apply, haarFullFourierProjection_apply, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_smul]
  congr 1
  simpa only [physicalFourierMode, (physicalHaarL2Equiv L).apply_symm_apply] using
    (physicalHaarL2Equiv L).inner_map_map (physicalFourierMode L m) u

/-- The actual physical cutoff is idempotent. -/
theorem physicalFullFourierProjection_idempotent (N : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    physicalFullFourierProjection L N (physicalFullFourierProjection L N u) =
      physicalFullFourierProjection L N u := by
  simp only [physicalFullFourierProjection_apply, (physicalHaarL2Equiv L).apply_symm_apply,
    haarFullFourierProjection_idempotent]

theorem physicalFullFourierProjection_norm_le (N : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    ‖physicalFullFourierProjection L N u‖ ≤ ‖u‖ := by
  rw [physicalFullFourierProjection_apply, (physicalHaarL2Equiv L).symm.norm_map]
  exact (haarFullFourierProjection_norm_le L N _).trans_eq
    ((physicalHaarL2Equiv L).norm_map u)

theorem physicalFullFourierProjection_selfadjoint (N : ℕ)
    (u v : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    inner ℂ (physicalFullFourierProjection L N u) v =
      inner ℂ u (physicalFullFourierProjection L N v) := by
  rw [← (physicalHaarL2Equiv L).inner_map_map, physicalFullFourierProjection_apply,
    (physicalHaarL2Equiv L).apply_symm_apply, haarFullFourierProjection_selfadjoint]
  rw [physicalFullFourierProjection_apply, ← (physicalHaarL2Equiv L).inner_map_map,
    (physicalHaarL2Equiv L).apply_symm_apply]

theorem physicalFullFourierProjection_tendsto
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    Tendsto (fun N => physicalFullFourierProjection L N u) atTop (𝓝 u) := by
  have h := (physicalHaarL2Equiv L).symm.continuous.tendsto
    (physicalHaarL2Equiv L u)
  simpa only [Function.comp_def, physicalFullFourierProjection_apply,
    (physicalHaarL2Equiv L).symm_apply_apply] using
      h.comp (haarFullFourierProjection_tendsto L (physicalHaarL2Equiv L u))

/-- The actual physical fixed-period Fourier family satisfies the whole
Q4-009 value/real-Frechet contract, for every compact K and globally real C1
complex test b. Physical volume, zero mode and SAME b o P_N are explicit. -/
theorem physicalFullFourierProjection_C1_uniform
    (K : Set (Lp ℂ 2 (volume : Measure (AddCircle L)))) (hK : IsCompact K)
    (b : Lp ℂ 2 (volume : Measure (AddCircle L)) → ℂ) (hb : ContDiff ℝ 1 b) :
    TendstoUniformlyOn (fun N u => b (physicalFullFourierProjection L N u)) b atTop K ∧
    TendstoUniformlyOn
      (fun N u => fderiv ℝ (fun v => b (physicalFullFourierProjection L N v)) u)
      (fderiv ℝ b) atTop K := by
  letI : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
    InnerProductSpace.complexToReal
  apply finiteProjection_C1_uniform
    (fun N => (physicalFullFourierProjection L N).restrictScalars ℝ)
    (physicalFullFourierProjection_norm_le L) _ (physicalFullFourierProjection_tendsto L) K hK b hb
  intro N u v
  exact congrArg Complex.re (physicalFullFourierProjection_selfadjoint L N u v)
end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile03

-- Original LiebLiniger.FixedPeriod.Quantum.SymmetricTensorProjection; body SHA256 7a05cf02339c4715bb92a2cd5dd1e6fff644556c4cbe263af11756ac9e1fba7b
section LLFPQ2017OriginalFile04

/-! Actual symmetric tensor powers of one-particle orthogonal projections.
The map is the orthogonal projection onto the existing spatial Sym^n(K).
Its action on EVERY mixed elementary symmetric tensor is proved from the
actual permutation Gram formula; no tensor-action or strong-limit premise.
SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- The actual symmetric tensor projection, on the original spatial sector. -/
def symmetricSubspaceProjection (K : Submodule ℂ (Lp ℂ 2 μ)) (n : ℕ) :
    SymmetricSector μ n →L[ℂ] SymmetricSector μ n :=
  (symmetricSubspace μ K n).starProjection

/-- Literal containment of actual spatial symmetric tensor subspaces. -/
theorem symmetricSubspace_mono {K J : Submodule ℂ (Lp ℂ 2 μ)}
    (hKJ : K ≤ J) (n : ℕ) : symmetricSubspace μ K n ≤ symmetricSubspace μ J n := by
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_le.mpr
  rintro ψ ⟨u, rfl⟩
  exact Submodule.subset_span ⟨(fun i => (⟨u i, hKJ (u i).property⟩ : J)), rfl⟩

/-- The operator on the original sector is genuinely the slotwise tensor power
of the original orthogonal projection, including the empty (vacuum) tensor. -/
theorem symmetricSubspaceProjection_mixed (K : Submodule ℂ (Lp ℂ 2 μ))
    [K.HasOrthogonalProjection] (n : ℕ) (u : Fin n → Lp ℂ 2 μ) :
    symmetricSubspaceProjection μ K n (symmetricTensorContinuousMultilinear μ n u) =
      symmetricTensorContinuousMultilinear μ n (fun i => K.starProjection (u i)) := by
  classical
  let v : Fin n → K := fun i => K.orthogonalProjectionOnto (u i)
  have hv : symmetricTensorContinuousMultilinear μ n (fun i => K.starProjection (u i)) ∈
      symmetricSubspace μ K n := by
    exact (Submodule.span ℂ _).le_topologicalClosure
      (Submodule.subset_span ⟨v, rfl⟩)
  apply (symmetricSubspace μ K n).eq_starProjection_of_mem_of_inner_eq_zero hv
  let r : SymmetricSector μ n := symmetricTensorContinuousMultilinear μ n u -
    symmetricTensorContinuousMultilinear μ n (fun i => K.starProjection (u i))
  have hgenerator (w : Fin n → K) :
      inner ℂ r (symmetricTensorContinuousMultilinear μ n
        (fun i => (w i : Lp ℂ 2 μ))) = 0 := by
    change inner ℂ (symmetricTensorContinuousMultilinear μ n u -
      symmetricTensorContinuousMultilinear μ n (fun i => K.starProjection (u i))) _ = 0
    rw [inner_sub_left, symmetricTensor_inner, symmetricTensor_inner]
    apply sub_eq_zero.mpr
    congr 1
    apply Finset.sum_congr rfl
    intro σ hσ
    apply Finset.prod_congr rfl
    intro i hi
    symm
    calc
      inner ℂ (K.starProjection (u i)) (w (σ.symm i) : Lp ℂ 2 μ) =
          inner ℂ (u i) (K.starProjection (w (σ.symm i) : Lp ℂ 2 μ)) :=
        K.inner_starProjection_left_eq_right _ _
      _ = _ := congrArg (fun z : Lp ℂ 2 μ => inner ℂ (u i) z)
        (K.starProjection_eq_self_iff.mpr (w (σ.symm i)).property)
  have hker : symmetricSubspace μ K n ≤ (innerSL ℂ r).ker := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro ψ ⟨w, rfl⟩
      exact hgenerator w
    · exact (innerSL ℂ r).isClosed_ker
  intro ψ hψ
  exact hker hψ

/-- The diagonal action is the literal projected one-particle pure power. -/
theorem symmetricSubspaceProjection_pure (K : Submodule ℂ (Lp ℂ 2 μ))
    [K.HasOrthogonalProjection] (n : ℕ) (u : Lp ℂ 2 μ) :
    symmetricSubspaceProjection μ K n (pureSymmetricTensor μ n u) =
      pureSymmetricTensor μ n (K.starProjection u) := by
  simpa only [symmetricTensorContinuousMultilinear_diagonal] using
    symmetricSubspaceProjection_mixed μ K n (fun _ => u)

theorem symmetricSubspaceProjection_norm_le (K : Submodule ℂ (Lp ℂ 2 μ))
    (n : ℕ) (ψ : SymmetricSector μ n) :
    ‖symmetricSubspaceProjection μ K n ψ‖ ≤ ‖ψ‖ :=
  (symmetricSubspace μ K n).norm_starProjection_apply_le ψ

theorem symmetricSubspaceProjection_selfadjoint (K : Submodule ℂ (Lp ℂ 2 μ))
    (n : ℕ) (ψ χ : SymmetricSector μ n) :
    inner ℂ (symmetricSubspaceProjection μ K n ψ) χ =
      inner ℂ ψ (symmetricSubspaceProjection μ K n χ) :=
  (symmetricSubspace μ K n).inner_starProjection_left_eq_right ψ χ

end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile04

-- Original LiebLiniger.FixedPeriod.Quantum.PhysicalFourierTensorProjection; body SHA256 def01a79382c9e9982ad477e053305d997597ac22cd39e48bd85bbfe885efd3a
section LLFPQ2017OriginalFile05

/-! Actual finite-dimensional Fourier tensor ranges and their strong limit.
SOURCE ONLY / UNCOMPILED: no tensor-limit or finite-rank hypothesis is supplied. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum

section GeneralSpatial
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- Actual finite one-particle dimension implies actual finite symmetric-sector
range dimension, by the existing spatial word-space theorem. -/
theorem symmetricSubspace_finiteDimensional (K : Submodule ℂ (Lp ℂ 2 μ))
    [FiniteDimensional ℂ K] (n : ℕ) : FiniteDimensional ℂ (symmetricSubspace μ K n) := by
  classical
  let e : Fin (Module.finrank ℂ K) → Lp ℂ 2 μ := fun j => (stdOrthonormalBasis ℂ K j : Lp ℂ 2 μ)
  have he : Orthonormal ℂ e :=
    (K.subtypeₗᵢ.orthonormal_comp_iff).mpr (stdOrthonormalBasis ℂ K).orthonormal
  have hspan : oneParticleModeSpace μ e = K := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨j, rfl⟩
      exact (stdOrthonormalBasis ℂ K j).property
    · intro x hx
      have hxsum : x = ∑ j : Fin (Module.finrank ℂ K),
          inner ℂ (stdOrthonormalBasis ℂ K j) (⟨x, hx⟩ : K) • e j := by
        have h := congrArg (fun y : K => (y : Lp ℂ 2 μ))
          ((stdOrthonormalBasis ℂ K).sum_repr' (⟨x, hx⟩ : K)).symm
        simpa only [Submodule.coe_sum, Submodule.coe_smul] using h
      rw [hxsum]
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))
  have heq : symmetricSubspace μ K n = finiteModeWordSpace μ e n :=
    (congrArg (fun P => symmetricSubspace μ P n) hspan).symm.trans
      (finiteModeSymmetricSpace_eq_wordSpace μ e he)
  rw [heq]
  infer_instance

variable [IsFiniteMeasure μ]

/-- No ambient sector is omitted: arbitrary spatial mixed products are total. -/
theorem symmetricSubspace_top_eq (n : ℕ) :
    symmetricSubspace μ (⊤ : Submodule ℂ (Lp ℂ 2 μ)) n = ⊤ := by
  rw [symmetricSubspace, Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro ψ hψ
  apply Subtype.ext
  apply mixedTensorL2_eq_zero_of_inner μ
  intro u
  have hu : symmetricTensorContinuousMultilinear μ n u ∈
      Submodule.span ℂ (Set.range (fun v : Fin n → (⊤ : Submodule ℂ (Lp ℂ 2 μ)) =>
        symmetricTensorContinuousMultilinear μ n (fun i => (v i : Lp ℂ 2 μ)))) :=
    Submodule.subset_span ⟨(fun i => ⟨u i, trivial⟩), rfl⟩
  have h := (Submodule.span ℂ (Set.range (fun v : Fin n → (⊤ : Submodule ℂ (Lp ℂ 2 μ)) =>
    symmetricTensorContinuousMultilinear μ n (fun i => (v i : Lp ℂ 2 μ))))).inner_left_of_mem_orthogonal hu hψ
  change inner ℂ (ψ : ProductL2 μ (Fin n)) (symmetrizeL2 μ (mixedTensorL2 μ u)) = 0 at h
  exact (inner_symmetricSector_symmetrize μ n ψ (mixedTensorL2 μ u)).symm.trans h

/-- Strong one-particle projections earn strong convergence of their ACTUAL
spatial symmetric tensor powers, by a monotone dense union of the ranges. -/
theorem symmetricSubspaceProjection_tendsto (K : ℕ → Submodule ℂ (Lp ℂ 2 μ))
    [∀ D, (K D).HasOrthogonalProjection] (hK : Monotone K)
    (hstrong : ∀ u : Lp ℂ 2 μ, Tendsto (fun D => (K D).starProjection u) atTop (𝓝 u))
    (n : ℕ) (ψ : SymmetricSector μ n) :
    Tendsto (fun D => symmetricSubspaceProjection μ (K D) n ψ) atTop (𝓝 ψ) := by
  let U : ℕ → Submodule ℂ (SymmetricSector μ n) := fun D => symmetricSubspace μ (K D) n
  have hU : Monotone U := fun D E hDE => symmetricSubspace_mono μ (hK hDE) n
  have hdense : (⨆ D, U D).topologicalClosure = ⊤ := by
    apply top_unique
    rw [← symmetricSubspace_top_eq μ n]
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro χ ⟨u, rfl⟩
      have hlim : Tendsto (fun D => symmetricTensorContinuousMultilinear μ n
          (fun i => (K D).starProjection (u i))) atTop
          (𝓝 (symmetricTensorContinuousMultilinear μ n (fun i => (u i : Lp ℂ 2 μ)))) :=
        ((symmetricTensorContinuousMultilinear μ n).cont.tendsto _).comp
          (tendsto_pi_nhds.mpr (fun i => hstrong (u i)))
      apply (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hlim
      apply Filter.Eventually.of_forall
      intro D
      apply (iSup U).le_topologicalClosure
      apply le_iSup U D
      exact (Submodule.span ℂ _).le_topologicalClosure (Submodule.subset_span
        ⟨(fun i => (K D).orthogonalProjectionOnto (u i)), rfl⟩)
    · exact Submodule.isClosed_topologicalClosure _
  exact Submodule.starProjection_tendsto_self U hU ψ (by rw [hdense])
end GeneralSpatial

section PhysicalFourier
variable (L : ℝ) [Fact (0 < L)]

/-- Original finite Fourier range in physical length-L volume. -/
def physicalFourierRange (D : ℕ) : Submodule ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
  LinearMap.range (physicalFullFourierProjection L D).toLinearMap

instance physicalFourierRange_finiteDimensional (D : ℕ) :
    FiniteDimensional ℂ (physicalFourierRange L D) := by
  classical
  let S : Submodule ℂ (Lp ℂ 2 (volume : Measure (AddCircle L))) :=
    Submodule.span ℂ (physicalFourierMode L '' (fullFourierModes D : Set ℤ))
  letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ
    ((fullFourierModes D).finite_toSet.image (physicalFourierMode L))
  apply Submodule.finiteDimensional_of_le (S₂ := S)
  rintro x ⟨u, rfl⟩
  change physicalFullFourierProjection L D u ∈ S
  rw [physicalFullFourierProjection_sum]
  apply Submodule.sum_mem
  intro m hm
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨m, hm, rfl⟩

/-- Orthogonal projection onto this actual range is the SAME literal original
Fourier sum, rather than a newly assumed one-particle projection. -/
theorem physicalFourierRange_starProjection (D : ℕ)
    (u : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (physicalFourierRange L D).starProjection u = physicalFullFourierProjection L D u := by
  apply (physicalFourierRange L D).eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self _ u)
  rintro v ⟨w, rfl⟩
  change inner ℂ (u - physicalFullFourierProjection L D u)
    (physicalFullFourierProjection L D w) = 0
  rw [inner_sub_left]
  apply sub_eq_zero.mpr
  calc
    inner ℂ u (physicalFullFourierProjection L D w) =
        inner ℂ u (physicalFullFourierProjection L D
          (physicalFullFourierProjection L D w)) :=
      congrArg (fun z => inner ℂ u z)
        (physicalFullFourierProjection_idempotent L D w).symm
    _ = inner ℂ (physicalFullFourierProjection L D u)
        (physicalFullFourierProjection L D w) :=
      (physicalFullFourierProjection_selfadjoint L D u
        (physicalFullFourierProjection L D w)).symm

theorem physicalFourierRange_monotone : Monotone (physicalFourierRange L) := by
  intro D E hDE x hx
  rcases hx with ⟨u, rfl⟩
  refine ⟨physicalFullFourierProjection L D u, ?_⟩
  have hnest (z : Lp ℂ 2 (volume : Measure (AddCircle L))) :
      physicalFullFourierProjection L D (physicalFullFourierProjection L E z) =
        physicalFullFourierProjection L D z := by
    simp only [physicalFullFourierProjection_apply, (physicalHaarL2Equiv L).apply_symm_apply,
      haarFullFourierProjection_nested L D E hDE]
  apply ext_inner_right ℂ
  intro z
  calc
    inner ℂ (physicalFullFourierProjection L E (physicalFullFourierProjection L D u)) z =
        inner ℂ (physicalFullFourierProjection L D u) (physicalFullFourierProjection L E z) :=
      physicalFullFourierProjection_selfadjoint L E _ _
    _ = inner ℂ u (physicalFullFourierProjection L D (physicalFullFourierProjection L E z)) :=
      physicalFullFourierProjection_selfadjoint L D _ _
    _ = inner ℂ u (physicalFullFourierProjection L D z) :=
      congrArg (fun v => inner ℂ u v) (hnest z)
    _ = inner ℂ (physicalFullFourierProjection L D u) z :=
      (physicalFullFourierProjection_selfadjoint L D u z).symm

/-- Literal physical tensor cutoff, acting on the established spatial sectors. -/
def physicalFourierSectorSpace (D n : ℕ) :
    Submodule ℂ (SymmetricSector (volume : Measure (AddCircle L)) n) :=
  symmetricSubspace (volume : Measure (AddCircle L)) (physicalFourierRange L D) n

instance physicalFourierSectorSpace_finiteDimensional (D n : ℕ) :
    FiniteDimensional ℂ (physicalFourierSectorSpace L D n) :=
  symmetricSubspace_finiteDimensional _ _ n

def symmetricFourierProjection (D n : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n :=
  (physicalFourierSectorSpace L D n).starProjection

theorem symmetricFourierProjection_mixed (D n : ℕ)
    (u : Fin n → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    symmetricFourierProjection L D n (symmetricTensorContinuousMultilinear volume n u) =
      symmetricTensorContinuousMultilinear volume n
        (fun i => physicalFullFourierProjection L D (u i)) := by
  have h := symmetricSubspaceProjection_mixed volume (physicalFourierRange L D) n u
  simpa only [symmetricSubspaceProjection, symmetricFourierProjection,
    physicalFourierSectorSpace, physicalFourierRange_starProjection] using h

theorem symmetricFourierProjection_tendsto (n : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) n) :
    Tendsto (fun D => symmetricFourierProjection L D n ψ) atTop (𝓝 ψ) := by
  apply symmetricSubspaceProjection_tendsto volume (physicalFourierRange L)
    (physicalFourierRange_monotone L) _ n ψ
  intro u
  simpa only [physicalFourierRange_starProjection] using physicalFullFourierProjection_tendsto L u

theorem symmetricFourierProjection_norm_le (D n : ℕ)
    (ψ : SymmetricSector (volume : Measure (AddCircle L)) n) :
    ‖symmetricFourierProjection L D n ψ‖ ≤ ‖ψ‖ :=
  (physicalFourierSectorSpace L D n).norm_starProjection_apply_le ψ

theorem symmetricFourierProjection_selfadjoint (D n : ℕ)
    (ψ χ : SymmetricSector (volume : Measure (AddCircle L)) n) :
    inner ℂ (symmetricFourierProjection L D n ψ) χ =
      inner ℂ ψ (symmetricFourierProjection L D n χ) :=
  (physicalFourierSectorSpace L D n).inner_starProjection_left_eq_right ψ χ
end PhysicalFourier
end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile05

-- Original LiebLiniger.FixedPeriod.Quantum.CompactKernelCompression; body SHA256 0b9d2f2be35028cfb491183dfc23d0f1df7a55b5e9f4e32d7efa9563ac747682
section LLFPQ2017OriginalFile06

/-! Compact kernels and strongly convergent self-adjoint contractions. The
input-side argument uses compact A* A and the C*-square identity, so it needs
neither an assumed compact adjoint nor a new finite-rank approximation API.
This is an equivalent local proof of the compact-compression prerequisite.
Source-only root candidate, not compiler evidence. -/
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology InnerProduct
namespace LiebLiniger.FixedPeriod.Quantum

private theorem complex_contracting_strong_uniform_compact {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : ℕ → G →L[ℂ] G) (hc : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hs : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (K : Set G) (hK : IsCompact K) :
    TendstoUniformlyOn (fun n x => P n x) (fun x => x) atTop K := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let T : ℕ → K → G := fun n x => P n x
  have hLip : ∀ n, LipschitzWith 1 (T n) := by
    intro n
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [T, NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub,
      Subtype.dist_eq] using hc n ((x : G) - (y : G))
  have heq : Equicontinuous T :=
    (LipschitzWith.uniformEquicontinuous T 1 hLip).equicontinuous
  have hp : Tendsto T atTop (𝓝 (fun x : K => (x : G))) :=
    tendsto_pi_nhds.mpr (fun x => hs x)
  have hu := (heq.tendsto_uniformFun_iff_pi atTop (fun x : K => (x : G))).mpr hp
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  simpa only [Function.comp_def, T, UniformFun.toFun_ofFun] using
    (UniformFun.tendsto_iff_tendstoUniformly.mp hu)

/-- Strongly convergent contractions converge uniformly on a compact kernel's
unit-ball image, earning output operator-norm convergence. -/
theorem compact_output_compression_tendsto {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    (P : ℕ → G →L[ℂ] G) (hc : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hs : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (A : E →L[ℂ] G) (hA : IsCompactOperator A) :
    Tendsto (fun n => ‖(P n).comp A - A‖) atTop (𝓝 (0 : ℝ)) := by
  let K : Set G := closure (A '' Metric.closedBall 0 1)
  have hK : IsCompact K := hA.isCompact_closure_image_closedBall 1
  have hu := complex_contracting_strong_uniform_compact P hc hs K hK
  rw [Metric.tendstoUniformlyOn_iff] at hu
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  filter_upwards [hu (epsilon / 2) (half_pos hepsilon)] with n hn
  have hnorm : ‖(P n).comp A - A‖ ≤ epsilon / 2 := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hepsilon).le
    intro x hx
    have hAx : A x ∈ K := subset_closure ⟨x, by simp [hx], rfl⟩
    have h := hn (A x) hAx
    simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      dist_eq_norm, norm_sub_rev] using h.le
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using
    hnorm.trans_lt (half_lt_self hepsilon)

/-- Input-side norm convergence for a compact map, earned without assuming a
compact adjoint. Self-adjointness belongs to the explicit projection data. -/
theorem compact_input_compression_tendsto {E G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (P : ℕ → E →L[ℂ] E) (hc : ∀ n x, ‖P n x‖ ≤ ‖x‖)
    (hself : ∀ n x y, inner ℂ (P n x) y = inner ℂ x (P n y))
    (hs : ∀ x, Tendsto (fun n => P n x) atTop (𝓝 x))
    (A : E →L[ℂ] G) (hA : IsCompactOperator A) :
    Tendsto (fun n => ‖A.comp (P n) - A‖) atTop (𝓝 (0 : ℝ)) := by
  let Q : ℕ → E →L[ℂ] E := fun n => P n - ContinuousLinearMap.id ℂ E
  let K : E →L[ℂ] E := (ContinuousLinearMap.adjoint A).comp A
  have hK : IsCompactOperator K := hA.clm_comp (ContinuousLinearMap.adjoint A)
  have hleft := compact_output_compression_tendsto P hc hs K hK
  have hPn (n : ℕ) : ‖P n‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simpa only [one_mul] using hc n x
  have hQn (n : ℕ) : ‖Q n‖ ≤ 2 := by
    calc
      ‖Q n‖ ≤ ‖P n‖ + ‖ContinuousLinearMap.id ℂ E‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hPn n) (ContinuousLinearMap.norm_id_le : ‖ContinuousLinearMap.id ℂ E‖ ≤ 1)
      _ = 2 := by norm_num
  have hQstar (n : ℕ) : ContinuousLinearMap.adjoint (Q n) = Q n := by
    have hPstar : ContinuousLinearMap.adjoint (P n) = P n :=
      ((ContinuousLinearMap.eq_adjoint_iff (P n) (P n)).mpr (hself n)).symm
    simp only [Q, map_sub, ContinuousLinearMap.adjoint_id, hPstar]
  have hfactor (n : ℕ) :
      (ContinuousLinearMap.adjoint (A.comp (Q n))).comp (A.comp (Q n)) =
        ((Q n).comp K).comp (Q n) := by
    rw [ContinuousLinearMap.adjoint_comp, hQstar]
    ext x
    rfl
  have hright (n : ℕ) : A.comp (P n) - A = A.comp (Q n) := by
    ext x
    simp only [Q, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_sub]
  have hleft_eq (n : ℕ) : (Q n).comp K = (P n).comp K - K := by
    ext x
    rfl
  have hbound (n : ℕ) : ‖A.comp (P n) - A‖ ^ 2 ≤
      2 * ‖(P n).comp K - K‖ := by
    rw [hright, pow_two, ← ContinuousLinearMap.norm_adjoint_comp_self, hfactor]
    calc
      ‖((Q n).comp K).comp (Q n)‖ ≤ ‖(Q n).comp K‖ * ‖Q n‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖(Q n).comp K‖ * 2 :=
        mul_le_mul_of_nonneg_left (hQn n) (norm_nonneg _)
      _ = 2 * ‖(P n).comp K - K‖ := by rw [hleft_eq]; ring
  rw [Metric.tendsto_nhds]
  intro epsilon hepsilon
  have hsmall : 0 < epsilon ^ 2 / 4 := by positivity
  filter_upwards [hleft.eventually_lt_const hsmall] with n hn
  have ht : ‖A.comp (P n) - A‖ < epsilon := by
    by_contra hnot
    have hle : epsilon ≤ ‖A.comp (P n) - A‖ := le_of_not_gt hnot
    have hprod := mul_nonneg (sub_nonneg.mpr hle)
      (add_nonneg (norm_nonneg (A.comp (P n) - A)) hepsilon.le)
    nlinarith only [hbound n, hn, hprod, sq_nonneg epsilon]
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using ht

end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile06

-- Original LiebLiniger.FixedPeriod.Quantum.PhysicalCompactTensorCompression; body SHA256 b9c4734327784f9dba94d374190f5b79e7f7d2afa14cee0d21abc93f3af460a2
section LLFPQ2017OriginalFile07

/-! Q2-017 source-exact physical compact tensor compression. Both tensor
projections are the actual spatial finite Fourier projections. Finite rank and
zero-particle identity are proved, not required from a representation premise.
SOURCE ONLY / UNCOMPILED; root owns kernel and independent acceptance gates. -/
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace Topology
namespace LiebLiniger.FixedPeriod.Quantum

private theorem symmetricSubspace_zero_eq_top {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ] (K : Submodule ℂ (Lp ℂ 2 μ)) :
    symmetricSubspace μ K 0 = ⊤ := by
  apply top_unique
  rw [← symmetricSubspace_top_eq μ 0]
  apply Submodule.topologicalClosure_minimal
  · apply Submodule.span_le.mpr
    rintro ψ ⟨u, rfl⟩
    let v : Fin 0 → K := fun i => Fin.elim0 i
    have huv : (fun i => (u i : Lp ℂ 2 μ)) = (fun i => (v i : Lp ℂ 2 μ)) := by
      funext i
      exact Fin.elim0 i
    change symmetricTensorContinuousMultilinear μ 0 (fun i => (u i : Lp ℂ 2 μ)) ∈
      symmetricSubspace μ K 0
    rw [huv]
    exact (Submodule.span ℂ _).le_topologicalClosure
      (Submodule.subset_span ⟨v, rfl⟩)
  · exact Submodule.isClosed_topologicalClosure _

variable (L : ℝ) [Fact (0 < L)]

/-- Every finite-mode cutoff is the identity on the actual zero-particle
(vacuum) sector, even before any compactness assumption. -/
theorem symmetricFourierProjection_zero (D : ℕ) :
    symmetricFourierProjection L D 0 =
      ContinuousLinearMap.id ℂ (SymmetricSector (volume : Measure (AddCircle L)) 0) := by
  apply ContinuousLinearMap.ext
  intro ψ
  change (physicalFourierSectorSpace L D 0).starProjection ψ = ψ
  apply (physicalFourierSectorSpace L D 0).starProjection_eq_self_iff.mpr
  change ψ ∈ symmetricSubspace volume (physicalFourierRange L D) 0
  rw [symmetricSubspace_zero_eq_top]
  trivial

/-- WHOLE Q2-017 norm approximation: the two source physical tensor powers
compress every compact p-to-q kernel in operator norm. No tensor realization,
tensor convergence, adjoint compactness or finite-rank premise is supplied. -/
theorem compactKernel_compress_norm_tendsto (p q : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) (hA : IsCompactOperator A) :
    Tendsto (fun D => ‖((symmetricFourierProjection L D q).comp A).comp
      (symmetricFourierProjection L D p) - A‖) atTop (𝓝 (0 : ℝ)) := by
  let P := fun D => symmetricFourierProjection L D p
  let Q := fun D => symmetricFourierProjection L D q
  have hin := compact_input_compression_tendsto P
    (fun D => symmetricFourierProjection_norm_le L D p)
    (fun D => symmetricFourierProjection_selfadjoint L D p)
    (symmetricFourierProjection_tendsto L p) A hA
  have hout := compact_output_compression_tendsto Q
    (fun D => symmetricFourierProjection_norm_le L D q)
    (symmetricFourierProjection_tendsto L q) A hA
  have hQ (D : ℕ) : ‖Q D‖ ≤ 1 := (physicalFourierSectorSpace L D q).starProjection_norm_le
  have hdecomp (D : ℕ) : ((Q D).comp A).comp (P D) - A =
      (Q D).comp (A.comp (P D) - A) + ((Q D).comp A - A) := by
    apply ContinuousLinearMap.ext
    intro ψ
    change (Q D) (A ((P D) ψ)) - A ψ =
      (Q D) (A ((P D) ψ) - A ψ) + ((Q D) (A ψ) - A ψ)
    rw [map_sub]
    abel
  have hbound (D : ℕ) : ‖((Q D).comp A).comp (P D) - A‖ ≤
      ‖A.comp (P D) - A‖ + ‖(Q D).comp A - A‖ := by
    rw [hdecomp]
    apply (ContinuousLinearMap.opNorm_add_le _ _).trans
    exact add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul_of_nonneg_right (hQ D)
          (ContinuousLinearMap.opNorm_nonneg _)).trans_eq (one_mul _)))
      (le_refl ‖(Q D).comp A - A‖)
  exact squeeze_zero (fun D => ContinuousLinearMap.opNorm_nonneg _) hbound
    (by simpa only [zero_add] using hin.add hout)

/-- WHOLE Q2-017 finite-rank conclusion for the SAME actual compressed kernel.
The statement asserts actual range dimension, not a supplied factorization. -/
theorem compactKernel_compress_finiteDimensional (p q D : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    FiniteDimensional ℂ (LinearMap.range
      (((symmetricFourierProjection L D q).comp A).comp
        (symmetricFourierProjection L D p)).toLinearMap) := by
  apply Submodule.finiteDimensional_of_le (S₂ := physicalFourierSectorSpace L D q)
  rintro χ ⟨ψ, rfl⟩
  exact (physicalFourierSectorSpace L D q).starProjection_apply_mem _

end LiebLiniger.FixedPeriod.Quantum

end -- closes the original anonymous noncomputable section
end LLFPQ2017OriginalFile07

