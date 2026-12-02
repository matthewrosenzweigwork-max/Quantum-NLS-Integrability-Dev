import LiebLiniger.FixedPeriod.Quantum.FiniteModeWickProduct
import LiebLiniger.FixedPeriod.Quantum.PhysicalFourierCompactCompression
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Actual derivative-contraction operator-norm continuity, including the
source physical finite-Fourier compact-kernel approximants. The bilinear
bounded map is earned from actual sourceK linearity and the checked falling-
factorial kernel bound; no continuity or contraction-limit hypothesis appears.
This is the norm-convergence obligation in Q2-027, not its remaining compactness
or product passage. SOURCE ONLY / UNCOMPILED. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- Locally cache the existing operator-space structures on actual sectors. -/
local instance q2027_sectorCLM_normedAddCommGroup (p q : ℕ) :
    NormedAddCommGroup (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) := inferInstance

local instance q2027_sectorCLM_normedSpace (p q : ℕ) :
    NormedSpace ℂ (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) := inferInstance

/-- The actual guarded derivative-contraction map as a bounded bilinear map on
independent bounded physical kernels, with its earned source factorial bound. -/
def sourceDerivativeContractionKernelCLM (p q r s j : ℕ) :
    (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) →L[ℂ]
      (SymmetricSector μ r →L[ℂ] SymmetricSector μ s) →L[ℂ]
        (SymmetricSector μ (p + r - j) →L[ℂ] SymmetricSector μ (q + s - j)) :=
  (LinearMap.mk₂ ℂ (fun (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
      (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) =>
        sourceDerivativeContractionKernel μ A B j)
    (fun A B C => sourceDerivativeContractionKernel_add_left μ A B C j)
    (fun c A B => sourceDerivativeContractionKernel_smul_left μ c A B j)
    (fun A B C => sourceDerivativeContractionKernel_add_right μ A B C j)
    (fun c A B => sourceDerivativeContractionKernel_smul_right μ c A B j)).mkContinuous₂
      ((p.descFactorial j : ℝ) * (s.descFactorial j : ℝ))
      (fun A B => norm_sourceDerivativeContractionKernel_le μ A B j)

@[simp] theorem sourceDerivativeContractionKernelCLM_apply (p q r s j : ℕ)
    (A : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : SymmetricSector μ r →L[ℂ] SymmetricSector μ s) :
    sourceDerivativeContractionKernelCLM μ p q r s j A B =
      sourceDerivativeContractionKernel μ A B j := rfl

/-- Joint operator-norm continuity of the SAME actual original-degree source
kernel, including overlarge-j zero branches and all zero-particle degrees. -/
theorem continuous_sourceDerivativeContractionKernel (p q r s j : ℕ) :
    Continuous (fun z : (SymmetricSector μ p →L[ℂ] SymmetricSector μ q) ×
        (SymmetricSector μ r →L[ℂ] SymmetricSector μ s) =>
      sourceDerivativeContractionKernel μ z.1 z.2 j) :=
  (sourceDerivativeContractionKernelCLM μ p q r s j).continuous₂

/-- Joint convergence of a continuous map on a pair, proved before specializing
to the concrete contraction spaces. -/
private theorem q2027_tendsto_continuous_pair {ι α β γ : Type*}
    [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]
    {l : Filter ι} (f : α × β → γ) (hf : Continuous f)
    (A : ι → α) (B : ι → β) (A0 : α) (B0 : β)
    (hA : Tendsto A l (𝓝 A0)) (hB : Tendsto B l (𝓝 B0)) :
    Tendsto (fun i => f (A i, B i)) l (𝓝 (f (A0, B0))) :=
  (hf.tendsto (A0, B0)).comp (hA.prodMk_nhds hB)

/-- Genuine source contraction preserves joint operator-norm limits. No
contraction convergence is a supplied premise; it follows from actual bounds. -/
theorem sourceDerivativeContractionKernel_tendsto {ι : Type*} {l : Filter ι}
    {p q r s j : ℕ}
    (A : ι → SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B : ι → SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (A0 : SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (B0 : SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (hA : Tendsto A l (𝓝 A0)) (hB : Tendsto B l (𝓝 B0)) :
    Tendsto (fun i => sourceDerivativeContractionKernel μ (A i) (B i) j) l
      (𝓝 (sourceDerivativeContractionKernel μ A0 B0 j)) := by
  exact q2027_tendsto_continuous_pair
    (α := SymmetricSector μ p →L[ℂ] SymmetricSector μ q)
    (β := SymmetricSector μ r →L[ℂ] SymmetricSector μ s)
    (γ := SymmetricSector μ (p + r - j) →L[ℂ] SymmetricSector μ (q + s - j))
    (l := l)
    (fun z => sourceDerivativeContractionKernel μ z.1 z.2 j)
    (continuous_sourceDerivativeContractionKernel μ p q r s j) A B A0 B0 hA hB

variable (L : ℝ) [Fact (0 < L)]

/-- Concrete Q2-027 contraction-limit obligation for the SAME actual physical
finite Fourier compressions of both independent compact kernels. No tensor-
compactness premise, support identity or norm-convergence premise is assumed.
All source j and zero degrees are included. -/
theorem compactKernel_contraction_compress_norm_tendsto (p q r s j : ℕ)
    (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q)
    (B : SymmetricSector (volume : Measure (AddCircle L)) r →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) s)
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    Tendsto (fun D => ‖sourceDerivativeContractionKernel (volume : Measure (AddCircle L))
        (((symmetricFourierProjection L D q).comp A).comp (symmetricFourierProjection L D p))
        (((symmetricFourierProjection L D s).comp B).comp (symmetricFourierProjection L D r)) j -
      sourceDerivativeContractionKernel (volume : Measure (AddCircle L)) A B j‖)
      atTop (𝓝 (0 : ℝ)) := by
  have hA0 := (tendsto_iff_norm_sub_tendsto_zero).mpr
    (compactKernel_compress_norm_tendsto L p q A hA)
  have hB0 := (tendsto_iff_norm_sub_tendsto_zero).mpr
    (compactKernel_compress_norm_tendsto L r s B hB)
  exact (tendsto_iff_norm_sub_tendsto_zero).mp
    (sourceDerivativeContractionKernel_tendsto (volume : Measure (AddCircle L))
      _ _ A B hA0 hB0 (j := j))
end LiebLiniger.FixedPeriod.Quantum
