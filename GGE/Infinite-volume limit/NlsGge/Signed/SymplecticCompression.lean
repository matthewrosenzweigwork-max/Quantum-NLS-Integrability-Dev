import NlsGge.Birkhoff.F01Determinant38d
import NlsGge.ThirdConsultation.PDE.OneSmoothing
import NlsGge.ThirdConsultation.PDE.BirkhoffRealization
import NlsGge.ThirdConsultation.PDE.BirkhoffRaw

/-!
`T = Φ 𝓕⁻¹`, `Φ = physicalBirkhoff`, via `actualBirkhoffInput38` / `actualOneSmoothingInput38`. -/

set_option autoImplicit false

open Filter Topology
open NlsGge.Pilot NlsGge.Sobolev38 NlsGge.Birkhoff NlsGge.GKDefinitionDesign
open NlsGge.ThirdConsultation.PDE

namespace NlsGge.Signed.Periodic

theorem compressed_symplectic_determinant :
    -- T = Φ 𝓕⁻¹ : the Birkhoff map T of the realized input is Φ = physicalBirkhoff on Fourier images
    (∀ u : PhysicalL2, actualBirkhoffInput38.T (fourierSeq38 u) = (physicalBirkhoff u : ℤ → ℂ)) ∧
    -- x ↦ DT(x) - I is continuous from h¹ into HS(h⁰)
    Continuous (actualBirkhoffInput38.BHS actualOneSmoothingInput38) ∧
    -- finite real determinants: |det L_N|² = det(I + J_N C_N^* J_{>N} C_N) for every x ∈ h¹, N
    (∀ (x : H1_38) (N : ℕ), |actualBirkhoffInput38.detLN x N| ^ 2 = actualBirkhoffInput38.detMN x N) ∧
    -- convergence to 1 for each x ∈ h¹
    (∀ x : H1_38, Tendsto (fun N : ℕ => |actualBirkhoffInput38.detLN x N| ^ 2) atTop (𝓝 1)) ∧
    -- uniformly on compact subsets of h¹
    (∀ K : Set H1_38, IsCompact K →
      TendstoUniformlyOn (fun (N : ℕ) (x : H1_38) => |actualBirkhoffInput38.detLN x N| ^ 2)
        (fun _ => (1 : ℝ)) atTop K) := by
  refine ⟨fun u => ?_, actualBirkhoffInput38.continuous_BHS actualOneSmoothingInput38,
    fun x N => actualBirkhoffInput38.F01_06_identity x N,
    fun x => actualBirkhoffInput38.tendsto_sq_detLN actualOneSmoothingInput38 x,
    fun K hK => actualBirkhoffInput38.tendstoUniformlyOn_sq_detLN actualOneSmoothingInput38 hK⟩
  exact actualT38_fourierSeq38 u

end NlsGge.Signed.Periodic
