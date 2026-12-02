import NlsGge.GK38.ContourAction
import NlsGge.GK38.ActionRealBridge

/-! Complete unit-period actual contour-action binding for LLFP-EXT-CONTOUR.
The same concrete discriminant, canonical root, all labelled physical gap
actions and locally constant isolating circles are used throughout.
-/

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.ContourActions
open Set Metric Filter Topology MeasureTheory
open NlsGge.Pilot NlsGge.Schur NlsGge.Analysis NlsGge.SpectralFoundations
open NlsGge.GK38

/-- The contour discriminant is the actual full physical monodromy trace. -/
theorem actual_discriminant_binding (u : PhysicalL2) (z : ℂ) :
    discrim (realSlice u) z = 2 * actualPhysicalUnitHalfTrace32 u z :=
  discrim_realSlice u z

/-- Genuine real Banach analyticity of every actual physical gap action. -/
theorem actual_gap_action_analytic (n : ℤ) :
    AnalyticOnNhd ℝ (fun u : PhysicalL2 => actualGapActionAllE02_38 u n) univ := by
  intro u _
  have hC : AnalyticAt ℝ (fun v : PhysicalL2 => gkActionC38 (realSlice v) n) u :=
    ((action_analytic38 n (realSlice u) (realSlice_mem_gkW u)).restrictScalars
      (𝕜 := ℝ)).comp (realSlice.analyticAt u)
  have hR : AnalyticAt ℝ (fun v : PhysicalL2 => (gkActionC38 (realSlice v) n).re) u :=
    (Complex.reCLM.analyticAt _).comp hC
  simpa only [ActionRealBridge.action_real_bridge, Complex.ofReal_re] using hR

/-- Complete source interface. Around every actual physical L2 potential one
fixed isolating family works throughout a complex neighbourhood. The actual
canonical root is analytic and nonzero on the circles and squares to the
actual discriminant squared minus four. The same physical actions equal the
counterclockwise circle integrals with prefactor 1/pi. No gap is assumed open. -/
theorem unitPeriod_action_contour (u₀ : PhysicalL2) :
    ∃ V : Set PotPair, V ∈ 𝓝 (realSlice u₀) ∧ IsOpen V ∧ V ⊆ gkW ∧
      ∃ C : ℤ → ℂ, ∃ R : ℤ → ℝ,
        (∀ φ ∈ V, IsolatingFamily38 φ C R) ∧
        ∀ n : ℤ, 0 < R n ∧
          AnalyticOnNhd ℂ (fun φ : PotPair => gkActionC38 φ n) V ∧
          AnalyticOnNhd ℂ
            (fun φ : PotPair => (1 / (Real.pi : ℂ)) * circleIntegral
              (fun z : ℂ => z * deriv (discrim φ) z / canonRoot38 φ z) (C n) (R n)) V ∧
          AnalyticOnNhd ℂ (fun p : PotPair × ℂ => canonRoot38 p.1 p.2)
            (V ×ˢ sphere (C n) (R n)) ∧
          (∀ φ ∈ V,
            CircleIntegrable (fun z : ℂ => z * deriv (discrim φ) z / canonRoot38 φ z)
              (C n) (R n) ∧
            gkActionC38 φ n = (1 / (Real.pi : ℂ)) * circleIntegral
              (fun z : ℂ => z * deriv (discrim φ) z / canonRoot38 φ z) (C n) (R n) ∧
            ∀ z ∈ sphere (C n) (R n), canonRoot38 φ z ≠ 0 ∧
              canonRoot38 φ z ^ 2 = discrim φ z ^ 2 - 4) ∧
          (∀ u : PhysicalL2, realSlice u ∈ V →
            (actualGapActionAllE02_38 u n : ℂ) =
              (1 / (Real.pi : ℂ)) * circleIntegral
                (fun z : ℂ => z * deriv (discrim (realSlice u)) z /
                  canonRoot38 (realSlice u) z) (C n) (R n)) ∧
          AnalyticOnNhd ℝ (fun u : PhysicalL2 => actualGapActionAllE02_38 u n) univ := by
  obtain ⟨V, hV, hVW, hVo, _, C, R, hf⟩ :=
    local_isolatingFamily (realSlice u₀) (realSlice_mem_gkW u₀)
  have huV : realSlice u₀ ∈ V := mem_of_mem_nhds hV
  refine ⟨V, hV, hVo, hVW, C, R, hf, ?_⟩
  intro n
  have hfixed := fixed_action_integrable_analytic V C R hVo hVW hf
    (realSlice u₀) huV n
  refine ⟨isolating_radius_pos38 (hf (realSlice u₀) huV) n,
    (action_analytic38 n).mono hVW, hfixed.2, ?_, ?_, ?_, actual_gap_action_analytic n⟩
  · intro p hp
    exact canonRoot_analytic38 p
      ⟨hVW hp.1, fixed_sphere_subset p.1 C R (hf p.1 hp.1) n hp.2⟩
  · intro φ hφ
    refine ⟨hfixed.1 φ hφ, local_fixed_agreement38 V hVW C R hf φ hφ n, ?_⟩
    intro z hz
    have hcut := fixed_sphere_subset φ C R (hf φ hφ) n hz
    refine ⟨canonRoot_ne_zero38 φ (hVW hφ) z hcut, ?_⟩
    simpa only [perChar_eq] using canonRoot_sq38 φ (hVW hφ) z hcut
  · intro u hu
    exact (ActionRealBridge.contour_action_family_real u C R (hf (realSlice u) hu) n).symm

/-- Closed gaps are explicitly included: their actual contour action is zero. -/
theorem closed_gap_contour_zero (u : PhysicalL2) (n : ℤ)
    (hclosed : actualGapLowerAllE02_38 u n = actualGapUpperAllE02_38 u n) :
    (1 / (Real.pi : ℂ)) * circleIntegral
      (fun z : ℂ => z * deriv (discrim (realSlice u)) z /
        canonRoot38 (realSlice u) z)
      (discC (realSlice u) n) (discR (realSlice u) n) = 0 := by
  change gkActionC38 (realSlice u) n = 0
  rw [ActionRealBridge.action_real_bridge]
  simp [actualGapActionAllE02_38, hclosed]

/-- The exact canonical free sign, rather than an arbitrary square root. -/
theorem canonical_free_root_sign (z : ℂ) (hz : z ∉ gapSegments38 (0 : PotPair)) :
    canonRoot38 (0 : PotPair) z = -2 * Complex.I * Complex.sin z :=
  canonRoot_free38 z hz

end LiebLiniger.FixedPeriod.ContourActions
