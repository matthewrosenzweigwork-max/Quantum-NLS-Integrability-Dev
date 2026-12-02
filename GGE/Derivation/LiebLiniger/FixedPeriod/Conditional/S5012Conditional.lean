/-
`LLFP-S5-012` (CONDITIONAL node; support-only, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Integrable envelope for finite charge polynomials".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.763-769 (`sp:eq:chargeenvelope`, proof of
`sp:cor:charges`; source dependency `sp:eq:chargepointwise` = S3-032 / S3-033):

  For every polynomial `P` in finitely many even-charge coordinates there is `G_P(E) >= 0` with moments of every finite order
  under `P_W` such that `|P(q_eps(E))| <= G_P(E)` for all `eps > 0` and `|P(q_cl(E))| <= G_P(E)` on the admissible set.

Here `q_eps(E)_j = eps sum_{a=1}^{N_eps} k_a^(2j)` (`quantumCharge`, the exact ordered Bethe roots `Actions.roots`) and
`q_cl(E)_j = Q_(2j)(u_E)` (`periodLocalCharge L U j` of the smooth periodic representative `U` of `u_E = Phi_L^{-1}(z)`,
`|z_{-m}|^2 = E_m`, for arbitrary phases).  `P_W = fullWeightActionLaw b L`.

Proof.  `G_P` (module `S5012Envelope`, no contract) is the polynomial with absolute coefficients evaluated at the nonnegative
charge envelopes `chargeBound`; the finite-`eps` bound is S5-011; moments are S4-020 + product/sum closure.  The classical
bound passes the finite-`eps` bound to the limit `eps -> 0` using the root-moment convergence: S3-032 (`M > 0`, via BK5 + BK6
through S3-026/S2-009/S2-001) and S3-033 (`M = 0`, vacuum).  The only contract is `LLFPExtBirkhoffContract Phi`; no new field.
Aux names `LLFPCond_aux_S5012_*`.
-/
import LiebLiniger.FixedPeriod.Conditional.S5012Envelope
import LiebLiniger.FixedPeriod.Conditional.S3032Conditional
import LiebLiniger.FixedPeriod.Conditional.S3033ZeroMass

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge NlsGge.Weights NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Spectral LiebLiniger.FixedPeriod.Quantum
  LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling LiebLiniger.FixedPeriod.PhysicalQuantiles
open LiebLiniger.FixedPeriod.Conditional.F0007Chain
open scoped Topology ENNReal NNReal ContDiff

section Main

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- The inverse Birkhoff field `u_E` realises the labels: `|Phi_L(u_E)_{-m}|^2 = E_m` (contract-free: `Phi_L (Phi_L^{-1} z) = z`). -/
theorem LLFPCond_aux_S5012_hE (D : Actions) (θ : ℤ → ℝ) (m : ℤ) :
    ‖(LLFPBirkhoffPeriodMap D.L Φ (LLFPS2001InverseBirkhoff D.L Φ D.E θ) : ℤ → ℂ) (-m)‖ ^ 2 = D.E m := by
  have hmem : Memℓp (LLFPS2001Coords D.E θ) 2 :=
    LLFPCond_aux_S2001_coords_mem D.E θ D.nonnegative D.mass_summable
  rw [LLFPS2001_inverseBirkhoff_eq D.L Φ D.E θ hmem, LLFPCond_aux_F6_right_inv]
  have h := LLFPCond_aux_S2001_coords_norm_sq D.E θ D.nonnegative (-m)
  rw [neg_neg] at h
  exact h

/-- Existence of the smooth representative `U` of `u_E` (S2-001; BK5). -/
theorem LLFPS5012_exists_representative (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    ∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L),
      LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper :=
  LLFPS2001_conditional_smoothPeriodL2 D.L Φ hB D.E D.nonnegative (fun s _ => D.polynomial_summable s) θ

/-- The root-moment limit for EVERY admissible `E` (`M > 0`: S3-032; `M = 0`: S3-033, vacuum): for every smooth representative
`U` of `u_E`, `eps sum_a k_a^(2j) -> Q_(2j)(u_E) = periodLocalCharge D.L U j` as `eps -> 0+`. -/
theorem LLFPS5012_limits (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L)
    (hu : LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper) (j : ℕ) :
    Tendsto (evenRootMoment D j) (𝓝[>] (0 : ℝ)) (𝓝 (periodLocalCharge D.L U j)) := by
  have hM0 : 0 ≤ D.mass := tsum_nonneg D.nonnegative
  rcases hM0.lt_or_eq with hM | hM
  · exact (LLFPS3032_of_representative Φ D hB θ hM U hU hper hu j).1
  · -- vacuum: every particle number vanishes, so the root moment is the empty sum, and the classical charge is `0`
    have hM' : (∑' m : ℤ, D.E m) = 0 := hM.symm
    obtain ⟨-, -, hN, -⟩ := occupation_vacuum_of_mass_zero D.E D.nonnegative D.mass_summable hM'
    have hQ : periodLocalCharge D.L U j = 0 := by
      obtain ⟨-, -, -, -, -, -, -, h8⟩ := LLFPS3033_conditional D.L D.bounds Φ hB
        (LLFPS2001InverseBirkhoff D.L Φ D.E θ) D.E (LLFPCond_aux_S5012_hE Φ D θ) D.nonnegative
        D.admissible hM'
      exact h8 U hU hper (hu ▸ smoothPeriodL2_coeFn D.L U hU hper) j
    rw [hQ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    have hcount : D.count e = 0 := by
      rw [D.count_eq_particleNumber]
      exact hN e
    have : IsEmpty (Fin (D.count e)) := ⟨fun a => by have := a.2; omega⟩
    rw [evenRootMoment_of_pos D j he]
    simp

/-- **Classical-charge envelope.**  If `U` is a smooth representative of `u_E` then `|P(Q_cl(E))| <= G_P(E)`, where
`Q_cl(E)_j = Q_(2j)(u_E)`: the finite-`eps` bound of S5-011 passed to the limit `eps -> 0+`. -/
theorem LLFPS5012_classical_envelope (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ)
    (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U D.L)
    (hu : LLFPS2001InverseBirkhoff D.L Φ D.E θ = smoothPeriodL2 D.L U hU hper)
    (F : Finset ℕ) (P : MvPolynomial F ℂ) :
    ‖MvPolynomial.eval (fun j : F => ((periodLocalCharge D.L U j : ℝ) : ℂ)) P‖ ≤
      chargePolyEnvelope D.L F P D.E := by
  have hlim : Tendsto (fun e : ℝ => MvPolynomial.eval (fun j : F => ((evenRootMoment D j e : ℝ) : ℂ)) P)
      (𝓝[>] (0 : ℝ)) (𝓝 (MvPolynomial.eval (fun j : F => ((periodLocalCharge D.L U j : ℝ) : ℂ)) P)) :=
    (P.continuous_eval.tendsto _).comp
      (tendsto_pi_nhds.2 fun j => (Complex.continuous_ofReal.tendsto _).comp
        (LLFPS5012_limits Φ D hB θ U hU hper hu j))
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with e he
  have := LLFPS5012_quantum_envelope D.L D.period_pos D.bounds D.E D.nonnegative D.admissible F P e he
  have h2 : (fun j : F => ((evenRootMoment D j e : ℝ) : ℂ)) =
      (fun j : F => ((quantumCharge D j e he : ℝ) : ℂ)) := by
    funext j
    rw [evenRootMoment_of_pos D j he]
    rfl
  rw [h2]
  exact this

end Main

/-! ### Headline -/

section Headline

variable (L : ℝ) [Fact (0 < L)] {c : ℕ → ℝ} (b : CoefficientBounds c) (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S5-012` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (graph parents S3-032, S3-033, S4-020, S5-011).
Fix `L > 0`, the coefficient bounds `b` of the weight `W`, `P_W = fullWeightActionLaw b L` (the countable product of exponential
laws of rates `a_m = W(xi_m)`), a finite set `F` of charge indices and a polynomial `P` with complex coefficients in the
coordinates `(x_j)_{j in F}` (`x_j` = the `j`-th even charge).  Then there is `G : (Z -> R) -> R` with
* `G >= 0` everywhere,
* finite moments of every order `p >= 0` under `P_W` (`G^p` is `P_W`-integrable),
* for every admissible `E` (`E >= 0`, `S_W(E) < oo`):
  (a) for every `eps > 0`: `|P(q_eps(E))| <= G(E)` where `q_eps(E)_j = eps sum_{a<=N_eps} k_a^(2j)` over the exact ordered
      Bethe roots of the floor-occupation configuration (this part uses no contract);
  (b) for every choice of phases `theta`, `u_E = Phi_L^{-1}(z)` (`|z_{-m}|^2 = E_m`, phases `theta`) is the circle class of a
      smooth periodic `U`, and for every such `U`, `|P(q_cl(E))| <= G(E)` with `q_cl(E)_j = Q_(2j)(u_E) = periodLocalCharge L U j`. -/
theorem LLFPS5012_conditional (hB : LLFPExtBirkhoffContract Φ) (F : Finset ℕ) (P : MvPolynomial F ℂ) :
    ∃ G : (ℤ → ℝ) → ℝ,
      (∀ E, 0 ≤ G E) ∧
      (∀ p : ℝ, 0 ≤ p → Integrable (fun E => G E ^ p) (fullWeightActionLaw b L)) ∧
      ∀ (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
        (hS : Summable (fun m : ℤ => weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))),
        (∀ (ε : ℝ) (hε : 0 < ε),
          ‖MvPolynomial.eval (fun j : F =>
            ((ε * ∑ a : Fin ((admissibleActions L Fact.out b E hE hS).count ε),
              ((admissibleActions L Fact.out b E hE hS).roots ε hε a) ^ (2 * (j : ℕ)) : ℝ) : ℂ)) P‖ ≤ G E) ∧
        ∀ θ : ℤ → ℝ,
          (∃ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L),
            LLFPS2001InverseBirkhoff L Φ E θ = smoothPeriodL2 L U hU hper) ∧
          ∀ (U : ℝ → ℂ) (hU : ContDiff ℝ ∞ U) (hper : Function.Periodic U L),
            LLFPS2001InverseBirkhoff L Φ E θ = smoothPeriodL2 L U hU hper →
              ‖MvPolynomial.eval (fun j : F => ((periodLocalCharge L U j : ℝ) : ℂ)) P‖ ≤ G E := by
  refine ⟨chargePolyEnvelope L F P, chargePolyEnvelope_nonneg L F Fact.out P,
    chargePolyEnvelope_moments b L F Fact.out P, fun E hE hS => ⟨fun ε hε => ?_, fun θ => ⟨?_, ?_⟩⟩⟩
  · exact LLFPS5012_quantum_envelope L Fact.out b E hE hS F P ε hε
  · exact LLFPS5012_exists_representative Φ (admissibleActions L Fact.out b E hE hS) hB θ
  · intro U hU hper hu
    exact LLFPS5012_classical_envelope Φ (admissibleActions L Fact.out b E hE hS) hB θ U hU hper hu F P

end Headline

end LiebLiniger.FixedPeriod.Conditional
