import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Signed.PhysicalPeriod

/-! CP7 FP-02 `thm:FP-02`: complete energy and partition integrals on every Fourier plane and finite-gap

`energyOf`/`spectralMeasure` are defined in `EnsembleTransportSpectral`. -/
set_option autoImplicit false
open MeasureTheory
open NlsGge.Pilot NlsGge.GKDefinitionDesign NlsGge.SpectralFoundations
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal
noncomputable section
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe

/--
`S = evenSeries σ` a convex reference at `p>2, b>0`, `P` a finitely supported even polynomial
(coefficients `P j` of `r^{2j}`), `L>0`.  Uncertified IN-BIRKHOFF / IN-SPECTRAL-TRACE /
IN-PHYSICAL-PERIOD conclusions are NOT hypotheses. -/
theorem full_energy_partitions (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (P : ℕ →₀ ℝ) (L : ℝ) (hL : 0 < L) :
    let β : ℕ → ℝ := fun j => σ j + P j
    -- (a) complete charge series: absolute, locally uniform convergence on every Fourier plane
    (∀ (N : ℕ) (R : ℝ), ∃ M : ℕ → ℝ, Summable M ∧
        ∀ z : Plane N, ∑ i, ‖z i‖ ≤ R → ∀ j : ℕ,
          |β j * periodCharge j L (planeField L N z)| ≤ M j) ∧
      (∀ (N : ℕ) (z : Plane N), Summable fun j : ℕ => β j * periodCharge j L (planeField L N z)) ∧
    -- (a') absolutely on every finite-gap field
      (∀ u : SmoothPeriodic L, NlsGge.ThirdConsultation.finiteGap (unitL2 L u) →
        Summable fun j : ℕ => |β j * periodCharge j L u.val.toFun|) ∧
    -- (b) spectral integral and the lower bound `E_S ≥ η Q_0`, on planes and finite-gap fields
      (∀ u : SmoothPeriodic L,
        ((∃ (N : ℕ) (z : Plane N), u.val.toFun = planeField L N z) ∨
          NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) →
        (∀ j : ℕ, Integrable (fun r : ℝ => r ^ (2 * j)) (spectralMeasure L u) ∧
          ∫ r, r ^ (2 * j) ∂(spectralMeasure L u) = periodCharge j L u.val.toFun) ∧
        Integrable (evenSeries β) (spectralMeasure L u) ∧
        energyOf β L u = ∫ r, evenSeries β r ∂(spectralMeasure L u) ∧
        (∀ B η : ℝ, IsConvexReferenceWith p b σ B η →
          η * periodCharge 0 L u.val.toFun ≤ energyOf σ L u)) ∧
    -- (c) finite Fourier partition integrals: finite and strictly positive
      (∀ N : ℕ, ∃ hE : EnergySummable β L N,
        0 < rawCanonical β L N hE ∧ rawCanonical β L N hE < ⊤) ∧
    -- (c') finite-gap: the chart Φ_L⁻¹ (DEF-FINITE-ENSEMBLES, `FiniteGapChart`) maps active coordinates to smooth
    --      finite-gap fields; the full charge series converges at EVERY chart field (domain witness) BEFORE the
    --      partition integral is formed, and every finite-gap partition integral is finite and strictly positive
      (∀ (Λ : Finset ℤ) (z : Λ → ℂ),
        NlsGge.ThirdConsultation.finiteGap (unitL2 L (NlsGge.Signed.Periodic.FiniteGap.finiteGapChart L hL Λ z))) ∧
      (∀ Λ : Finset ℤ, ∃ hE : NlsGge.Signed.Periodic.FiniteGap.FiniteGapEnergySummable β L hL Λ,
        0 < NlsGge.Signed.Periodic.FiniteGap.finiteGapPartition β L hL Λ hE ∧
        NlsGge.Signed.Periodic.FiniteGap.finiteGapPartition β L hL Λ hE < ⊤) := by
  intro β
  obtain ⟨Bβ, hβ⟩ := NlsGge.Signed.EnsembleAux.exists_coeff_bound_convex_add_poly hb hσ P
  obtain ⟨Bσ, ηs, hσW⟩ := hσ
  have hσb := hσW.2.2.1
  have hOK : ∀ u : SmoothPeriodic L,
      ((∃ (N : ℕ) (z : Plane N), u.val.toFun = planeField L N z) ∨
        NlsGge.ThirdConsultation.finiteGap (unitL2 L u)) → AbsOK p b L u := by
    intro u hu c B hc
    rcases hu with ⟨N, z, hz⟩ | hfg
    · exact plane_absSummable hp hb L hL c B hc N z u hz
    · exact finiteGap_absSummable hp L hL u hfg c B hc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro N R
    exact plane_bound_physical hp hb L hL β Bβ hβ N R
  · intro N z
    have h := summable_of_absSummable L hL (planeSmooth L hL N z) β
      (plane_absSummable hp hb L hL β Bβ hβ N z _ (planeSmooth_toFun L hL N z))
    rwa [planeSmooth_toFun] at h
  · intro u hfg
    have h := finiteGap_absSummable hp L hL u hfg β Bβ hβ
    exact h.congr fun j => by rw [abs_mul, abs_of_nonneg (periodCharge_nonneg L hL u j)]
  · intro u hu
    have hs := hOK u hu β Bβ hβ
    obtain ⟨-, hI, hE⟩ := spectral_energy_of_summable hp hb L hL u β Bβ hβ hs
    refine ⟨fun j => spectral_moments L hL u j, hI, hE, fun B η hW => ?_⟩
    exact energy_ge_eta_mass hp hb hW L hL u (hOK u hu σ B hW.2.2.1)
  · intro N
    obtain ⟨hE, -, h1, h2, -⟩ := physical_period_normalizers L hL p b hp hb σ ⟨Bσ, ηs, hσW⟩ P N
    exact ⟨hE, h1, h2⟩
  · intro Λ z
    exact chart_finiteGap L hL Λ z
  · intro Λ
    exact finiteGap_partition_pos_finite hp hb σ ⟨Bσ, ηs, hσW⟩ P L hL Λ

end NlsGge.Signed.Periodic
