/-
CONDITIONAL `LLFP-S2-010` (support-only, no ledger credit), the form with the Fourier-multiplier `L^2` Hilbert transform.
The record's local context defines `H rho` as the `L^2` Hilbert transform with multiplier `-i pi sign(xi)` (phase `exp(-i xi x)`);
the displayed identity l.440-442 reads `H rho (r) := pv int rho(s)/(r-s) ds`.  `S2010Conditional` proves the identity for the
principal value; here it is transported to the accepted-tree canonical `L^2` Hilbert transform
`LLFPTruncatedHilbertCandidate.realHilbertTransformLp` (`HilbertTransformLimit`, multiplier `-i pi sign(2 pi eta)` for the Fourier
convention of the accepted tree, `realHilbertTransformLp_fourier`) through the accepted theorem `realHilbertTransformLp_eq_pv`
(the pv limit and the `L^2` limit agree `rho dr`-a.e.) and the pushforward `q_* Leb|(0,1) = rho dr` of S2-009 (`rho dr << Leb`,
so a null set of `r` pulls back to a null set of `t`).  Representative-independent: `rho dr`-null sets are `q^{-1}`-null.
Same contract fields as `S2010Conditional` (BK5, BK6).
-/
import LiebLiniger.FixedPeriod.Conditional.S2010Conditional
import LiebLiniger.FixedPeriod.Spectral.HilbertTransformLimit

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open scoped Topology ENNReal
open NlsGge.Pilot NlsGge.SpectralFoundations
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LLFPTruncatedHilbertCandidate

/-- **`LLFP-S2-010`, CONDITIONAL on `LLFP-EXT-BIRKHOFF`, `L^2` Hilbert transform form** (fields BK5 `sobolev`, BK6 `hact`).
`rho = LLFPS2006Rho` is in `L^1 cap L^2` (S2-003); for the canonical `L^2` Hilbert transform
`H rho = realHilbertTransformLp (rho as an L^2 class)` (Fourier multiplier `-i pi sign`) and any of its representatives,
`H rho (q t) = L (q t - p t) / (2 M)` for Lebesgue-almost every `t in (0,1)`. -/
theorem LLFPS2010_hilbertLp_of_fields (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hS : LLFPBirkhoffSobolev Φ)
    (hact : ∀ (v : PhysicalL2) (n : ℤ), ‖(Φ v : ℤ → ℂ) n‖ ^ 2 = actualGapActionAllE02_38 v n)
    (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ∃ h2 : MemLp (LLFPS2006Rho L Φ E θ) 2 volume,
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ((realHilbertTransformLp (h2.toLp (LLFPS2006Rho L Φ E θ)) : Lp (α := ℝ) ℝ 2 volume) : ℝ → ℝ)
            (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
          (L / (2 * ∑' m : ℤ, E m)) *
            (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t) := by
  obtain ⟨-, h1, -, -, h2, -⟩ := LLFPS2003_of_fields L Φ hS hact E hE hMom θ hM
  refine ⟨h2, ?_⟩
  have h9 := LLFPS2009_of_fields L Φ hS hact E hE hMom θ hM
  set ρ := LLFPS2006Rho L Φ E θ with hρ
  have hpv : ∀ᵐ r ∂(volume.withDensity fun s : ℝ => ENNReal.ofReal (ρ s)),
      Tendsto (fun δ : ℝ => realTruncatedHilbert ρ δ r) (𝓝[>] 0) (𝓝 (LLFPS2007Hilbert ρ r)) := by
    filter_upwards [(LLFPS2006_of_sobolev L Φ hS E hE hMom θ hM).1] with r hr
    obtain ⟨h, hh⟩ := hr
    have e : LLFPS2007Hilbert ρ r = h := hh.limUnder_eq
    rw [e]
    exact hh
  have hae := realHilbertTransformLp_eq_pv h1 h2 hpv
  have hmap : Measure.map (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m))
      (volume.restrict (Ioo (0 : ℝ) 1)) = volume.withDensity fun s : ℝ => ENNReal.ofReal (ρ s) := h9.2.2.2.1
  have hq := (h9.2.1).aemeasurable (μ := volume.restrict (Ioo (0 : ℝ) 1))
  have hae' : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      LLFPS2007Hilbert ρ (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
        ((realHilbertTransformLp (h2.toLp ρ) : Lp (α := ℝ) ℝ 2 volume) : ℝ → ℝ)
          (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) :=
    ae_of_ae_map (f := LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m))
      (p := fun r => LLFPS2007Hilbert ρ r =
        ((realHilbertTransformLp (h2.toLp ρ) : Lp (α := ℝ) ℝ 2 volume) : ℝ → ℝ) r) hq (by rw [hmap]; exact hae)
  filter_upwards [hae', LLFPS2010_of_fields L Φ hS hact E hE hMom θ hM] with t h3 h4
  rw [← h3]
  exact h4.2

/-- The same with the whole shared contract (fields really used: BK5, BK6). -/
theorem LLFPS2010_hilbertLp_conditional (L : ℝ) [Fact (0 < L)] (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)
    (hB : LLFPExtBirkhoffContract Φ) (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (hMom : ∀ s : ℝ, 0 ≤ s → Summable (fun m : ℤ => (1 + (2 * Real.pi * (m : ℝ) / L) ^ 2) ^ s * E m))
    (θ : ℤ → ℝ) (hM : 0 < ∑' m : ℤ, E m) :
    ∃ h2 : MemLp (LLFPS2006Rho L Φ E θ) 2 volume,
      ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ((realHilbertTransformLp (h2.toLp (LLFPS2006Rho L Φ E θ)) : Lp (α := ℝ) ℝ 2 volume) : ℝ → ℝ)
            (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t) =
          (L / (2 * ∑' m : ℤ, E m)) *
            (LLFPS2009Q L (LLFPS2001InverseBirkhoff L Φ E θ) (∑' m : ℤ, E m) t - LLFPS2010P L E t) :=
  LLFPS2010_hilbertLp_of_fields L Φ hB.sobolev hB.action E hE hMom θ hM

end LiebLiniger.FixedPeriod.Conditional
