import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_010Assemble
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_008Physical

/-! LLFP-Q2-010: consistency of the extracted d-mode limit laws.

Source (frozen TeX line 1021): the extracted d-mode probability `ν_d` is the coordinate
projection of `ν_e` whenever `d ≤ e`.

Proof (source route). A bounded continuous test on `ℂ^d` is composed with the coordinate
projection `ℂ^e → ℂ^d`. At each finite `ε` the d-mode Husimi law of the fixed-`N` state is the head
marginal of the e-mode Husimi law: this is the accepted Q2-003 generic marginal theorem applied to
the Q2-001 fixed-N reduced operators, whose partial-trace relation
(`llfpQ2010_nestedReducedPartialTrace`, the fixed-N Wigner-lemma marginal) is derived here from the
three-block coherence of the physical fixed-N tensor charts. Passing to the two weak limits
supplied by Q2-008 (the projection is weakly continuous and `ProbabilityMeasure` is Hausdorff)
gives the claim; bounded continuous tests determine finite-dimensional Borel probabilities. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

/-- **LLFP-Q2-010 (finite ε, same state).** The fixed-N reduced operator of the kept head frame
of `E` is the Q2-003 intrinsic partial trace of the fixed-N reduced operator of `E`. -/
theorem llfpQ2010_nestedReducedPartialTrace {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (N : ℕ) (ψ : SymmetricSector μ N) :
    llfpQ2010NestedReducedPartialTrace μ E hE N ψ :=
  fun x => nestedPartialTrace_core μ E hE N ψ x

/-- **LLFP-Q2-010 (finite ε, Husimi laws).** The head-coordinate marginal of the e-mode Husimi law
of a normalized fixed-N state is its d-mode Husimi law. -/
theorem llfpQ2010_husimi_marginal {d k : ℕ} (E : Fin (d + k) → Lp ℂ 2 μ)
    (hE : Orthonormal ℂ E) (ε : ℝ) (hε : 0 < ε) (N : ℕ) (ψ : SymmetricSector μ N)
    (hψ : ‖ψ‖ = 1) :
    (llfpQ2008HusimiProb μ E hE ε hε N ψ hψ).map (finHeadCoordinates d k) =
      llfpQ2008HusimiProb μ (nestedKeptFrame μ E) (nestedKeptFrame_orthonormal μ E hE) ε hε N ψ
        hψ :=
  llfpQ2010_prob_marginal μ E hE ε hε N ψ hψ (llfpQ2010_nestedReducedPartialTrace μ E hE N ψ)

theorem llfpQ2008HusimiProb_congr_frame {d : ℕ} {K K' : Fin d → Lp ℂ 2 μ} (h : K = K')
    (hK : Orthonormal ℂ K) (hK' : Orthonormal ℂ K') (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (ψ : SymmetricSector μ N) (hψ : ‖ψ‖ = 1) :
    llfpQ2008HusimiProb μ K hK ε hε N ψ hψ = llfpQ2008HusimiProb μ K' hK' ε hε N ψ hψ := by
  subst h
  rfl

/-- **LLFP-Q2-010 (consistency of the extracted limit laws, general nested frames).**
Let `e d` be orthonormal frames of `d` modes with `e d` the length-`d` prefix of `e e'` whenever
`d ≤ e'`. If the d-mode and e'-mode Husimi probabilities of `ψ_{φ(l)}` converge weakly to `ν_d`
and `ν_{e'}`, then `ν_d` is the image of `ν_{e'}` under the projection to the first `d`
coordinates. -/
theorem llfpQ2010_limit_consistency (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (N : ℕ → ℕ)
    (ψ : ∀ l, SymmetricSector μ (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (e : ∀ d : ℕ, Fin d → Lp ℂ 2 μ) (he : ∀ d, Orthonormal ℂ (e d))
    (hnest : ∀ (d e' : ℕ) (h : d ≤ e') (i : Fin d), e d i = e e' (Fin.castLE h i))
    (φ : ℕ → ℕ) {d e' : ℕ} (hde : d ≤ e')
    (νd : ProbabilityMeasure (Fin d → ℂ)) (νe : ProbabilityMeasure (Fin e' → ℂ))
    (hd : Tendsto (fun l => llfpQ2008HusimiProb μ (e d) (he d) (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 νd))
    (hee : Tendsto (fun l => llfpQ2008HusimiProb μ (e e') (he e') (ε (φ l)) (hε (φ l)) (N (φ l))
      (ψ (φ l)) (hψ (φ l))) atTop (𝓝 νe)) :
    νd = νe.map (fun z : Fin e' → ℂ => fun i : Fin d => z (Fin.castLE hde i)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hde
  have hK : e d = nestedKeptFrame μ (e (d + k)) := funext fun i => hnest d (d + k) hde i
  have hmarg : ∀ l, (llfpQ2008HusimiProb μ (e (d + k)) (he (d + k)) (ε (φ l)) (hε (φ l))
      (N (φ l)) (ψ (φ l)) (hψ (φ l))).map (finHeadCoordinates d k) =
      llfpQ2008HusimiProb μ (e d) (he d) (ε (φ l)) (hε (φ l)) (N (φ l)) (ψ (φ l))
        (hψ (φ l)) := by
    intro l
    rw [llfpQ2010_husimi_marginal]
    exact llfpQ2008HusimiProb_congr_frame μ hK.symm _ _ _ _ _ _ _
  exact llfpQ2010_limit_projection (d := d) (k := k) _ _ νe νd hmarg hee hd

end LiebLiniger.FixedPeriod.Quantum
end
