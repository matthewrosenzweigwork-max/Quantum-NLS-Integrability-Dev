/-
CONDITIONAL `LLFP-S4-015` (support-only, not rooted, no ledger credit; providers EXT-BIRKHOFF / NLS-UNIT stay OPEN):
"Deterministic l1 convergence and uniform label tail".  Frozen source
`handoff/llfp/source/lieb_liniger_fixed_period_consolidated_20261012T215332Z.tex` l.670-680 (`sp:eq:l1terms`, `sp:eq:uniformtail`):

  `sum_m |r_m^eps(E) - r_m^cl(E)| -> 0`  as `eps -> 0+`,
  `sup_{eps>0} sum_{|m|>R} |r_m^eps(E)| <= A(E) sum_{|m|>R} a_m E_m/<m>^(3/2) -> 0`  as `R -> infinity`.

Proof (record skeleton, first route): the accepted S4-012 (`Spectral.quantum_label_remainder_bound`) gives the summable majorant
`|r_m^eps| <= A a_m E_m/<m>^(3/2)` for EVERY `eps > 0`; the conditional S4-014 gives the same bound for `r_m^cl`; the conditional S4-013
(`LLFPS4013_conditional`) gives `r_m^eps -> r_m^cl` for each `m`.  Dominated convergence for series (Mathlib
`tendsto_tsum_of_dominated_convergence`, contract-free core `tendsto_tsum_abs_sub_of_dominated`) with majorant `2 A a_m E_m/<m>^(3/2)`
gives the l1 assertion.  Summing the quantum majorant over `|m| > R` (contract-free) gives the uniform tail bound, and the tail of a summable
series tends to `0` (contract-free core `tendsto_tail_tsum_zero`).
Contract fields used: none of its own; `LLFPExtBirkhoffContract` (BK5, BK6) is consumed only through `LLFPS4013_conditional` /
`LLFPS4014_conditional`.  See `S4015.NOTES.md`.
-/
import LiebLiniger.FixedPeriod.Conditional.S4014Conditional

set_option autoImplicit false
noncomputable section
namespace LiebLiniger.FixedPeriod.Conditional

open MeasureTheory Set Filter
open NlsGge.Pilot NlsGge.SpectralFoundations NlsGge.Birkhoff
open LiebLiniger.FixedPeriod LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.Quantum.PeriodSpectralRescaling
open LiebLiniger.FixedPeriod.CellAveragingCandidate LiebLiniger.FixedPeriod.PhysicalQuantiles
open scoped Topology ENNReal BoundedContinuousFunction

section Core

/-- Contract-free core 1 (dominated convergence for series, absolute-difference form): if `f i m -> g m` for every label `m`, `|f i m| <= b m`
eventually in `i` (all `m`), `|g m| <= b m`, and `b` is summable, then `sum_m |f i m - g m| -> 0`. -/
theorem tendsto_tsum_abs_sub_of_dominated {ι : Type*} {l : Filter ι} {f : ι → ℤ → ℝ} {g b : ℤ → ℝ}
    (hb : Summable b) (hlim : ∀ m, Tendsto (fun i => f i m) l (𝓝 (g m)))
    (hbd : ∀ᶠ i in l, ∀ m, |f i m| ≤ b m) (hg : ∀ m, |g m| ≤ b m) :
    Tendsto (fun i => ∑' m, |f i m - g m|) l (𝓝 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := l) (f := fun i m => |f i m - g m|) (g := fun _ => (0 : ℝ))
    (bound := fun m => 2 * b m) (hb.mul_left 2)
    (fun m => by
      have := ((hlim m).sub_const (g m)).abs
      simpa using this)
    (by
      filter_upwards [hbd] with i hi m
      rw [Real.norm_eq_abs, abs_abs]
      calc |f i m - g m| ≤ |f i m| + |g m| := abs_sub _ _
        _ ≤ b m + b m := add_le_add (hi m) (hg m)
        _ = 2 * b m := by ring)
  simpa using h

/-- Contract-free core 2 (tails of a summable family vanish): `sum_{|m| > R} b m -> 0` as `R -> infinity` (`R : ℕ`); no summability
hypothesis is needed (a non-summable family has all `tsum`s `0`). -/
theorem tendsto_tail_tsum_zero (b : ℤ → ℝ) :
    Tendsto (fun R : ℕ => ∑' m : {m : ℤ // (R : ℤ) < |m|}, b m) atTop (𝓝 0) := by
  have hT : Tendsto (fun R : ℕ => (Finset.Icc (-(R : ℤ)) (R : ℤ))) atTop atTop := by
    refine tendsto_atTop_finset_of_monotone (fun R S hRS => ?_) (fun x => ?_)
    · intro y hy
      rw [Finset.mem_Icc] at hy ⊢
      have : (R : ℤ) ≤ S := by exact_mod_cast hRS
      omega
    · refine ⟨x.natAbs, ?_⟩
      rw [Finset.mem_Icc]
      omega
  have h := (tendsto_tsum_compl_atTop_zero b).comp hT
  refine h.congr (fun R => ?_)
  let e : {m : ℤ // (R : ℤ) < |m|} ≃ {m : ℤ // m ∉ Finset.Icc (-(R : ℤ)) (R : ℤ)} :=
    Equiv.subtypeEquivRight (fun m => by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le]
      constructor
      · intro hm
        rcases lt_abs.1 hm with h | h
        · exact Or.inr h
        · exact Or.inl (by omega)
      · intro hm
        rw [lt_abs]
        rcases hm with h | h
        · exact Or.inr (by omega)
        · exact Or.inl h)
  exact (Equiv.tsum_eq e (fun x => b x.1)).symm

end Core

section Headline

variable (Φ : PhysicalL2 ≃ LLFPBirkhoffCoordinates)

/-- **`LLFP-S4-015` (headline), CONDITIONAL on `LLFP-EXT-BIRKHOFF`** (BK5 `sobolev`, BK6 `action`, only through S4-013/S4-014; no new field).
Fix `L > 0` and coefficient bounds `b` for `c` (`beta_j = c_j/(j!)^4`, `W = weight c`).  There are constants `C, kappa > 0`, depending only on
`(c, b, L)` and chosen BEFORE the action sequence, such that for every nonnegative admissible `E : ℤ → ℝ` (`hadm` is `S_W(E) < infinity`, as `Summable`)
and every phases `theta`, with `D` the action carrier built from `(L, c, b, E)`, `M = sum E`, `H = sum xi_m^2 E_m`,
`A(E) = C exp(kappa M^(1/4)) (1 + M + sqrt H)`, `w_m := a_m E_m/<m>^(3/2)` (`a_m = W(2 pi m/L)`, `<m> = sqrt(1+m^2)`):
* (a) for every `eps > 0`, `sum_m |r_m^eps|` and `sum_m |r_m^eps - r_m^cl|` are summable (so the `tsum`s below are not junk);
* (b) `sum_m |r_m^eps - r_m^cl| -> 0` as `eps -> 0+` (`nhdsWithin 0 (Ioi 0)`);
* (c) for every `R : ℕ` and `eps > 0`: `sum_{|m|>R} |r_m^eps| <= A(E) sum_{|m|>R} w_m`;
* (d) the sup form: for every `R`, the family `eps ↦ sum_{|m|>R} |r_m^eps|` (`eps > 0`) is bounded above and its supremum is `<= A(E) sum_{|m|>R} w_m`;
* (e) `A(E) sum_{|m|>R} w_m -> 0` as `R -> infinity`. -/
theorem LLFPS4015_conditional (hB : LLFPExtBirkhoffContract Φ) {c : ℕ → ℝ} (b : NlsGge.CoefficientBounds c)
    (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
      ∀ (E : ℤ → ℝ) (hE : ∀ m, 0 ≤ E m)
        (hadm : Summable (fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
          (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ))) (θ : ℤ → ℝ),
        let D : Actions := ⟨L, hL, c, b, E, hE, hadm⟩
        let M := ∑' k : ℤ, E k
        let H := ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / L) ^ 2 * E k
        let A := C * Real.exp (κ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H)
        (∀ ε : ℝ, 0 < ε →
          Summable (fun m : ℤ => |quantumLabelRemainder D m ε|) ∧
          Summable (fun m : ℤ => |quantumLabelRemainder D m ε - classicalLabelRemainder Φ D θ m|)) ∧
        Tendsto (fun ε : ℝ => ∑' m : ℤ, |quantumLabelRemainder D m ε - classicalLabelRemainder Φ D θ m|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        (∀ (R : ℕ) (ε : ℝ), 0 < ε →
          ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε| ≤
            A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / L) * E m.1 /
              (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
        (∀ R : ℕ,
          BddAbove (Set.range (fun ε : Set.Ioi (0 : ℝ) =>
            ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε.1|)) ∧
          (⨆ ε : Set.Ioi (0 : ℝ), ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε.1|) ≤
            A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / L) * E m.1 /
              (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
        Tendsto (fun R : ℕ =>
          A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / L) * E m.1 /
            (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, κ, hκ, h12⟩ := Spectral.quantum_label_remainder_bound b L hL
  refine ⟨C, hC, κ, hκ, ?_⟩
  intro E hE hadm θ D M H A
  have hmem : E ∈ Spectral.admissibleActionSet c L := actions_mem_admissibleActionSet D
  set w : ℤ → ℝ := fun m : ℤ => NlsGge.Weights.weight c (2 * Real.pi * (m : ℝ) / L) * E m /
    (Real.sqrt (1 + (m : ℝ) ^ 2)) ^ (3 / 2 : ℝ) with hw
  have hwsum : Summable w := hadm
  have hb : Summable (fun m : ℤ => A * w m) := hwsum.mul_left A
  -- the quantum majorant, for every `ε > 0`
  have hq : ∀ ε : ℝ, 0 < ε → ∀ m : ℤ, |quantumLabelRemainder D m ε| ≤ A * w m := by
    intro ε hε m
    have h := h12 E hmem ε hε m
    simp only [quantumLabelRemainder, dif_pos hε]
    have h2 := h.1.trans h.2
    rw [hw]; dsimp only
    rw [← mul_div_assoc, ← mul_assoc]
    exact h2
  -- the classical majorant (the S4-014 argument, run with the S4-012 constants `C, κ` fixed above)
  have hcl : ∀ m : ℤ, |classicalLabelRemainder Φ D θ m| ≤ A * w m := by
    intro m
    refine abs_le_of_tendsto_nhdsGT_of_bound (LLFPS4013_conditional Φ D hB θ m) ?_
    intro ε hε
    exact hq ε hε m
  have hqs : ∀ ε : ℝ, 0 < ε → Summable (fun m : ℤ => |quantumLabelRemainder D m ε|) := fun ε hε =>
    (summable_abs_tsum_le hb (hq ε hε)).1
  have hcs : Summable (fun m : ℤ => |classicalLabelRemainder Φ D θ m|) := (summable_abs_tsum_le hb hcl).1
  have htail : ∀ (R : ℕ) (ε : ℝ), 0 < ε →
      ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε| ≤
        A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, w m.1 := by
    intro R ε hε
    rw [← tsum_mul_left]
    exact ((hqs ε hε).subtype _).tsum_le_tsum (fun m => hq ε hε m.1) ((hb.subtype _))
  refine ⟨fun ε hε => ⟨hqs ε hε, ?_⟩, ?_, htail, ?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_)
      (((hqs ε hε).add hcs))
    exact abs_sub _ _
  · refine tendsto_tsum_abs_sub_of_dominated (l := 𝓝[>] (0 : ℝ)) (f := fun ε m => quantumLabelRemainder D m ε)
      (g := fun m => classicalLabelRemainder Φ D θ m) hb
      (fun m => LLFPS4013_conditional Φ D hB θ m) ?_ hcl
    filter_upwards [self_mem_nhdsWithin] with ε hε m using hq ε hε m
  · intro R
    have hne : Nonempty (Set.Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
    refine ⟨⟨A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, w m.1, ?_⟩, ?_⟩
    · rintro _ ⟨ε, rfl⟩
      exact htail R ε.1 ε.2
    · exact ciSup_le (fun ε => htail R ε.1 ε.2)
  · have h0 := tendsto_tail_tsum_zero w
    simpa using h0.const_mul A

/-- The same headline for an arbitrary action carrier `D : Actions` (`D.admissible` is `S_W(D.E) < ∞`); constants `C, kappa` are those of the
accepted S4-012 for `(D.bounds, D.L)`.  Statement is the headline with `D` in place of the rebuilt carrier. -/
theorem LLFPS4015_conditional_carrier (D : Actions) (hB : LLFPExtBirkhoffContract Φ) (θ : ℤ → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ κ : ℝ, 0 < κ ∧
      let M := ∑' k : ℤ, D.E k
      let H := ∑' k : ℤ, (2 * Real.pi * (k : ℝ) / D.L) ^ 2 * D.E k
      let A := C * Real.exp (κ * M ^ (1 / 4 : ℝ)) * (1 + M + Real.sqrt H)
      (∀ ε : ℝ, 0 < ε →
        Summable (fun m : ℤ => |quantumLabelRemainder D m ε|) ∧
        Summable (fun m : ℤ => |quantumLabelRemainder D m ε - classicalLabelRemainder Φ D θ m|)) ∧
      Tendsto (fun ε : ℝ => ∑' m : ℤ, |quantumLabelRemainder D m ε - classicalLabelRemainder Φ D θ m|)
        (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      (∀ (R : ℕ) (ε : ℝ), 0 < ε →
        ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε| ≤
          A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight D.c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / D.L) * D.E m.1 /
            (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
      (∀ R : ℕ,
        BddAbove (Set.range (fun ε : Set.Ioi (0 : ℝ) =>
          ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε.1|)) ∧
        (⨆ ε : Set.Ioi (0 : ℝ), ∑' m : {m : ℤ // (R : ℤ) < |m|}, |quantumLabelRemainder D m.1 ε.1|) ≤
          A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight D.c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / D.L) * D.E m.1 /
            (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) ∧
      Tendsto (fun R : ℕ =>
        A * ∑' m : {m : ℤ // (R : ℤ) < |m|}, NlsGge.Weights.weight D.c (2 * Real.pi * ((m.1 : ℤ) : ℝ) / D.L) * D.E m.1 /
          (Real.sqrt (1 + ((m.1 : ℤ) : ℝ) ^ 2)) ^ (3 / 2 : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, κ, hκ, h⟩ := LLFPS4015_conditional Φ hB D.bounds D.L D.period_pos
  exact ⟨C, hC, κ, hκ, h D.E D.nonnegative D.admissible θ⟩

end Headline

end LiebLiniger.FixedPeriod.Conditional
