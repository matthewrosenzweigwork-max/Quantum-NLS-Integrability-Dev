import NlsGge.Signed.IdentificationDefinitions
import NlsGge.Hierarchy.Positive.Coercivity
import NlsGge.InfiniteVolume.PositiveEnergy.Definitions
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import NlsGge.Signed.PeriodicInvarianceLimit
import NlsGge.InfiniteVolume.PositiveEnergy.MeasurableDensity
import NlsGge.InfiniteVolume.Hierarchy.BorelClassShift
import NlsGge.InfiniteVolume.Specification.KernelDefinitions
import NlsGge.InfiniteVolume.Fields.LocalSpacesPolishHelpers
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import NlsGge.InfiniteVolume.Moments.MO01Root

/-! Scratch extraction from the pinned Lane.MO03Cond source. The literal MO01/MO03
propositions, their data, conditional proofs, and imports are preserved. The two
-/

-- ===== MO-01 approved statement =====

/-!

`NlsGge.InfiniteVolume.Moments.factorial_charge_means`, module `NlsGge/InfiniteVolume/Moments/ChargeMeans.lean`.

Source-facing `μ_{W,L}`: as in the approved FP-01 statement (Terra r36, sha 962b4f58) and its consumers, the law is
referred to through the FP-01 characterization `IsFourierCanonicalLimit β L hL μ` (production
`NlsGge/Signed/IdentificationDefinitions.lean`, approved definitions), i.e. the statement holds for THE law
`μ_{W,L}` (unique by FP-01) and is stated for every measure with that characterization.
`ω_j = factorialWeight p b j` (DEF-SYMBOL, approved), `Q_{2j,L} = periodCharge j L` (DEF-GRADED-CHARGES, approved),
admissibility `IsAdmissible p b β` (DEF-SYMBOL), convex reference `IsConvexReferenceWith` (DEF-CONVEX-REFERENCE).
NEW probe-local literal helpers: `correctedCoefficients` (`W = S + P`, finite polynomial support `0..m`) and
`chargeMeanExt` (the extended mean `∫⁻ Q_{2j,L} dμ`, so finiteness precedes division and real conversion). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open scoped ENNReal ContDiff


-- ===== MO-03 r2 approved statement =====

/-!


* `μ_{W,L}` through the FP-01 characterization `IsFourierCanonicalLimit β L hL μ` (IdentificationDefinitions, approved r36);
* `ω_j = factorialWeight p b j`, admissibility `IsAdmissible p b β`, convex reference `IsConvexReferenceWith`;
* `ω_j/(j+1)^a = PositiveEnergy.weight p a b j`, `ρ_{2j}(u;x) = Hierarchy.Positive.density j u x`,
  `e_{p,a,b} = PositiveEnergy.energy`, `e^{abs,J}_{W,a} = PositiveEnergy.absoluteEnergy β a J`
  (DEF-DAMPED-ENERGIES, admitted c09e4dba; source 06_moments.tex:5-20).
NEW probe-local helper (verbatim copy of the approved MO-01 probe helper, MO-01/statement.lean:25-26): `correctedCoefficients`
(`W = S + P`, finite polynomial support), for the compact-coefficient uniformity sentence (:303-304).
All energies/expectations are extended nonnegative (`ℝ≥0∞`) lintegrals; nothing is presupposed integrable (:315). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7MO03Probe

/-- verbatim copy of the approved MO-01 probe helper (`CP7MO01Probe.correctedCoefficients`, MO-01/statement.lean:25-26). -/
def correctedCoefficients (σ : ℕ → ℝ) (m : ℕ) (a : Fin (m + 1) → ℝ) : ℕ → ℝ :=
  fun j => σ j + if h : j < m + 1 then a ⟨j, h⟩ else 0

/-- the damped positive tail `Σ_{j>K} ω_j/(j+1)^a ρ_{2j}(u;x)` (extended nonnegative; real cutoff `K`, `j > K`). -/
def dampedTail (p a b K : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if K < (j : ℝ) then weight p a b j * ENNReal.ofReal (density j u.toFun x) else 0

/-- the absolute-coefficient tail `Σ_{j>K} |β_j|/(j+1)^a ρ_{2j}(u;x)`. -/
def absoluteTail (β : ℕ → ℝ) (a K : ℝ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑' j : ℕ, if K < (j : ℝ) then
    ENNReal.ofReal (|β j| / ((j : ℝ) + 1) ^ a) * ENNReal.ofReal (density j u.toFun x) else 0

end NlsGge.Signed.Periodic.CP7MO03Probe

namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal ContDiff
open NlsGge.Signed.Periodic.CP7FP01Probe

section
open NlsGge.Signed.Periodic.CP7MO01Probe
/-- MO-01, the exact approved proposition (explicit text). -/
def MO01Statement : Prop :=
    -- (1) every admissible physical symbol: one constant `C_W` before `j` and `L`; finiteness before division
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∃ CW : ℝ, 0 ≤ CW ∧
        ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
    -- (2) one fixed convex reference `S` and finite polynomial support `0..m`: one constant for all correction
    --     coefficient vectors in a compact set (no sign or nonvanishing condition on any coefficient)
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a ∈ K, ∀ (j : ℕ) (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit (correctedCoefficients σ m a) L (lt_of_lt_of_le one_pos hL) μ →
          chargeMeanExt j L μ < ⊤ ∧
          factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ C * ((j : ℝ) + 1) ^ (p / 2 - 1))
end

section
open NlsGge.Signed.Periodic.CP7MO03Probe
/-- MO-03 r2, the exact approved proposition (explicit text). -/
def MO03Statement : Prop :=
    -- (1) tail bound under `μ_{W,L}`: `C_a` chosen after `a`, before `L, K, I`
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            -- (2) `ω_j ↦ |β_j|` multiplies the bound by at most the coefficient upper constant `B`
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u.val x) ∂μ ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) ∧
        -- (3) the same bounds under every locally smoothly weak limit `ν` of the periodic field laws (`L_k → ∞`)
        (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
          ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
            (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
          ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
            (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
          ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          (∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u x) ∂(ν : Measure SmoothLocal) ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u x) ∂(ν : Measure SmoothLocal) ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) ∧
          -- (4) expectation convergence of `∫_I e_{p,a,b}` and `∫_I e^{abs,J}_{W,a}` to finite limits under `ν`
          (∀ (s t : ℝ), s ≤ t → ∀ J : ℕ,
            (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal))) ∧
            (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal)))))) ∧
    -- (5) compact-coefficient uniformity with a fixed reference: one `C_a` for all correction vectors in a compact set
    (∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (Kc : Set (Fin (m + 1) → ℝ)), IsCompact Kc →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (correctedCoefficients σ m c) L (lt_of_lt_of_le one_pos hL) μ →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))) ∧
          -- r2 (review 3621694a): the ν-limit tail bound with the SAME compact-set constant `C` (06:297-304, :336-338)
          (∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
            ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
              (∀ k, IsFourierCanonicalLimit (correctedCoefficients σ m c) (L k)
                (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
            ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
              (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
            ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u x) ∂(ν : Measure SmoothLocal) ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))))
end

/-! ### Clause (1) real-analysis core (proof :313-316): tail of `(j+1)^{p/2-1-a}` over `j > K`. -/

/-- Lemma A: `Σ_{i ∈ [n₀, M)} (i+1)^{-(1+e)} ≤ n₀^{-e}/e` for `e > 0`, `1 ≤ n₀ ≤ M` (sum ≤ integral, decreasing). -/
theorem sum_Ico_rpow_le (e : ℝ) (he : 0 < e) (n₀ M : ℕ) (hn₀ : 1 ≤ n₀) (hM : n₀ ≤ M) :
    ∑ i ∈ Finset.Ico n₀ M, ((i : ℝ) + 1) ^ (-(1 + e)) ≤ (n₀ : ℝ) ^ (-e) / e := by
  have hpos : (0 : ℝ) < n₀ := by exact_mod_cast hn₀
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-(1 + e))) (Set.Icc (n₀ : ℝ) (M : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hpos hx.1) hxy (by linarith)
  have h := AntitoneOn.sum_le_integral_Ico hM hanti
  have hint : ∫ x in (n₀ : ℝ)..(M : ℝ), x ^ (-(1 + e)) = ((M : ℝ) ^ (-e) - (n₀ : ℝ) ^ (-e)) / (-e) := by
    rw [integral_rpow (Or.inr ⟨by linarith, ?_⟩)]
    · congr 1 <;> ring_nf
    · rw [Set.mem_uIcc]; push_neg
      exact ⟨fun h0 => absurd h0 (not_le.mpr hpos), fun h0 => absurd h0 (not_le.mpr (lt_of_lt_of_le hpos (by exact_mod_cast hM)))⟩
  have hcast : ∀ i : ℕ, ((↑(i + 1) : ℝ)) ^ (-(1 + e)) = ((i : ℝ) + 1) ^ (-(1 + e)) := by
    intro i; push_cast; ring_nf
  simp only [hcast] at h
  rw [hint] at h
  have hMe : 0 ≤ (M : ℝ) ^ (-e) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  calc ∑ i ∈ Finset.Ico n₀ M, ((i : ℝ) + 1) ^ (-(1 + e)) ≤ ((M : ℝ) ^ (-e) - (n₀ : ℝ) ^ (-e)) / (-e) := h
    _ = ((n₀ : ℝ) ^ (-e) - (M : ℝ) ^ (-e)) / e := by field_simp; ring
    _ ≤ (n₀ : ℝ) ^ (-e) / e := by
        apply div_le_div_of_nonneg_right _ he.le; linarith

/-- Lemma B (real cutoff `K ≥ 0`): `Σ_{j>K} (j+1)^{-(1+e)} ≤ 2^e/e · (K+1)^{-e}`. The factor `2^e` (absent from the source's
displayed constant `C/(a-p/2)`) is needed for REAL `K`: with `n₀ = ⌊K⌋₊+1` one only has `n₀ ≥ (K+1)/2`. It is absorbed by the
existential constant `C` of the approved statement. -/
theorem tsum_tail_rpow_le (e : ℝ) (he : 0 < e) (K : ℝ) (hK : 0 ≤ K) :
    ∑' j : ℕ, (if K < (j : ℝ) then ((j : ℝ) + 1) ^ (-(1 + e)) else 0) ≤ 2 ^ e / e * (K + 1) ^ (-e) := by
  classical
  set n₀ : ℕ := ⌊K⌋₊ + 1 with hn₀def
  have hn₀ : 1 ≤ n₀ := by omega
  have hiff : ∀ j : ℕ, K < (j : ℝ) ↔ n₀ ≤ j := by
    intro j
    rw [← Nat.floor_lt hK]
    omega
  have hterm : ∀ j : ℕ, 0 ≤ (if K < (j : ℝ) then ((j : ℝ) + 1) ^ (-(1 + e)) else 0) := by
    intro j; split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_refl 0
  have hbound : (n₀ : ℝ) ^ (-e) / e ≤ 2 ^ e / e * (K + 1) ^ (-e) := by
    have hK1 : (0 : ℝ) < (K + 1) / 2 := by linarith
    have hlt : K < (n₀ : ℝ) := by
      have := Nat.lt_floor_add_one K
      rw [hn₀def]; push_cast; exact this
    have hge : (K + 1) / 2 ≤ (n₀ : ℝ) := by
      have : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
      linarith
    have h1 : (n₀ : ℝ) ^ (-e) ≤ ((K + 1) / 2) ^ (-e) :=
      Real.rpow_le_rpow_of_nonpos hK1 hge (by linarith)
    have h2 : ((K + 1) / 2) ^ (-e) = 2 ^ e * (K + 1) ^ (-e) := by
      rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      field_simp
    rw [div_mul_eq_mul_div, le_div_iff₀ he, div_mul_cancel₀ _ he.ne']
    linarith [h1, h2.le, h2.ge]
  refine Real.tsum_le_of_sum_range_le hterm (fun n => ?_)
  calc ∑ i ∈ Finset.range n, (if K < (i : ℝ) then ((i : ℝ) + 1) ^ (-(1 + e)) else 0)
      = ∑ i ∈ (Finset.range n).filter (fun i : ℕ => K < (i : ℝ)), (((i : ℕ) : ℝ) + 1) ^ (-(1 + e)) := by
        rw [Finset.sum_filter]
    _ ≤ ∑ i ∈ Finset.Ico n₀ (max n₀ n), (((i : ℕ) : ℝ) + 1) ^ (-(1 + e)) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          rw [Finset.mem_filter, Finset.mem_range] at hi
          rw [Finset.mem_Ico]
          exact ⟨(hiff i).1 hi.2, lt_of_lt_of_le hi.1 (le_max_right _ _)⟩
        · intro i _ _; exact Real.rpow_nonneg (by positivity) _
    _ ≤ (n₀ : ℝ) ^ (-e) / e := sum_Ico_rpow_le e he n₀ (max n₀ n) hn₀ (le_max_left _ _)
    _ ≤ 2 ^ e / e * (K + 1) ^ (-e) := hbound

end NlsGge.InfiniteVolume.Moments.MO03Cond


/-! ===== MO-03 round 2 (author mo03-cond, 2026-11-20): clauses (1), (2), (5)(i), μ-parts. Prefix = mo03_cond.lean
(8adeed02…) plus three imports: PeriodicInvarianceLimit (UNTRACKED/UNCERTIFIED; `canonical_translate_invariant`, line 85),
PositiveEnergy.MeasurableDensity (certified MO-07 5228b77e;
`measurable_rhohat`, `rhohat_eq`), Hierarchy.BorelClassShift (certified HI-12 6fe14c74; `density_translate`). -/
namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- VERBATIM copy (renamed `…_copy`) of `NlsGge.InfiniteVolume.Moments.MO01Root.isProb_of_canonical`
(wt/q1/NlsGge/InfiniteVolume/Moments/MO01Root.lean:54-78, file sha256 3ce9e3a9c73712342220fc21dfd312c16ad4c2c1e5314c716dafd3c8946a9eb0,
UNTRACKED); copied because importing MO01Root clashes with the verbatim MO-01 probe helpers. -/
theorem isProb_of_canonical_copy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) : IsProbabilityMeasure μ := by
  obtain ⟨hE, hpos, hfin, hlim⟩ := h
  have hN : ∀ N, IsProbabilityMeasure (normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N)) := by
    intro N
    constructor
    rw [normalizedFourierCoordinateMeasure, Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (hpos N).ne' (hfin N).ne
  have h1 := hlim 1 le_rfl (BoundedContinuousFunction.const _ (1 : ℝ))
  have e : (fun N : ℕ => ∫ z, (BoundedContinuousFunction.const (PeriodicSobolev L 1) (1 : ℝ))
      (physicalSobolevEmbedding L hL 1 (fourierSmooth L hL.ne' N z))
        ∂(normalizedFourierCoordinateMeasure β L N (hE N) (hpos N) (hfin N))) = fun _ => (1 : ℝ) := by
    funext N
    haveI := hN N
    simp
  rw [e] at h1
  have h2 : (1 : ℝ) = ∫ u, (BoundedContinuousFunction.const (PeriodicSobolev L 1) (1 : ℝ))
      (physicalSobolevEmbedding L hL 1 u) ∂μ := tendsto_nhds_unique tendsto_const_nhds h1
  simp only [BoundedContinuousFunction.const_apply, integral_const, smul_eq_mul, mul_one] at h2
  constructor
  have h3 : (μ Set.univ).toReal = 1 := by simpa [Measure.real] using h2.symm
  exact (ENNReal.toReal_eq_one_iff _).mp h3

/-- pointwise density on the periodic field space, as an extended value. -/
def gD (j : ℕ) {L : ℝ} (x : ℝ) (u : SmoothPeriodic L) : ℝ≥0∞ := ENNReal.ofReal (density j u.val.toFun x)

theorem measurable_gD_joint (j : ℕ) (L : ℝ) :
    Measurable (fun q : SmoothPeriodic L × ℝ => gD j q.2 q.1) := by
  have hm : Measurable (fun q : SmoothPeriodic L × ℝ => ENNReal.ofReal (rhohat j (q.1.val, q.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_rhohat j).comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  have he : (fun q : SmoothPeriodic L × ℝ => gD j q.2 q.1) =
      fun q => ENNReal.ofReal (rhohat j (q.1.val, q.2)) := by
    funext q
    exact congrArg ENNReal.ofReal (rhohat_eq q.1.val j q.2).symm
  rw [he]
  exact hm

theorem measurable_gD (j : ℕ) (L x : ℝ) : Measurable (gD j (L := L) x) := by
  have hm : Measurable (fun u : SmoothPeriodic L => ENNReal.ofReal (rhohat j (u.val, x))) :=
    ENNReal.measurable_ofReal.comp ((measurable_rhohat j).comp (measurable_subtype_coe.prodMk measurable_const))
  have he : gD j (L := L) x = fun u => ENNReal.ofReal (rhohat j (u.val, x)) := by
    funext u
    exact congrArg ENNReal.ofReal (rhohat_eq u.val j x).symm
  rw [he]
  exact hm

/-- translation invariance of the canonical law makes `𝔼 ρ_{2j}(·;x)` independent of `x`. -/
theorem lintegral_gD_const (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (j : ℕ) (x : ℝ) :
    ∫⁻ u, gD j x u ∂μ = ∫⁻ u, gD j 0 u ∂μ := by
  haveI := isProb_of_canonical_copy β L hL μ h
  obtain ⟨hT, hmap⟩ := NlsGge.Signed.Periodic.Invariance.canonical_translate_invariant β L hL μ h x
  conv_rhs => rw [← hmap]
  rw [lintegral_map (measurable_gD j L 0) hT]
  refine lintegral_congr (fun u => ?_)
  simp only [gD]
  congr 1
  change density j u.val.toFun x = density j (fun z => u.val.toFun (z + x)) 0
  rw [NlsGge.InfiniteVolume.Hierarchy.density_translate (smoothPeriodic_contDiff L u), zero_add]

/-- Tonelli + constancy on a set of finite measure. -/
theorem lintegral_set_gD (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (j : ℕ) (S : Set ℝ) :
    ∫⁻ u, (∫⁻ x in S, gD j x u) ∂μ = volume S * ∫⁻ u, gD j 0 u ∂μ := by
  haveI := isProb_of_canonical_copy β L hL μ h
  rw [lintegral_lintegral_swap ((measurable_gD_joint j L).aemeasurable)]
  simp_rw [lintegral_gD_const β L hL μ h j]
  rw [setLIntegral_const, mul_comm]

/-- the extended charge mean is `L · 𝔼 ρ_{2j}(·;0)`. -/
theorem chargeMeanExt_eq (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (j : ℕ) :
    chargeMeanExt j L μ = ENNReal.ofReal L * ∫⁻ u, gD j 0 u ∂μ := by
  have hpt : ∀ u : SmoothPeriodic L,
      ENNReal.ofReal (periodCharge j L u.val.toFun) = ∫⁻ x in Set.Ioc 0 L, gD j x u := by
    intro u
    unfold periodCharge
    rw [intervalIntegral.integral_of_le hL.le]
    rw [ofReal_integral_eq_lintegral_ofReal]
    · rfl
    · exact ((continuous_density (smoothPeriodic_contDiff L u) j).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · exact Filter.Eventually.of_forall (fun x => density_nonneg j _ x)
  unfold chargeMeanExt
  simp_rw [hpt]
  rw [lintegral_set_gD β L hL μ h j, Real.volume_Ioc, sub_zero]

theorem weight_eq (p a b : ℝ) (j : ℕ) :
    weight p a b j = ENNReal.ofReal (factorialWeight p b j / ((j : ℝ) + 1) ^ a) := by
  unfold weight factorialWeight; congr 1; field_simp

/-- per-grade bound from an MO-01-type charge-mean bound. -/
theorem weight_mul_mean_le (p a b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : IsFourierCanonicalLimit β L hL μ) (j : ℕ)
    (hj : chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) :
    weight p a b j * ∫⁻ u, gD j 0 u ∂μ ≤ ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) := by
  rw [chargeMeanExt_eq β L hL μ h j] at hj
  set c := ∫⁻ u, gD j 0 u ∂μ
  have hLpos : ENNReal.ofReal L ≠ 0 := by simp [hL]
  have hc : c ≠ ⊤ := by
    intro hc; rw [hc, ENNReal.mul_top hLpos] at hj; exact lt_irrefl _ hj.1
  have hreal : factorialWeight p b j * c.toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1) := by
    have := hj.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hL.le] at this
    calc factorialWeight p b j * c.toReal = factorialWeight p b j / L * (L * c.toReal) := by
          field_simp
      _ ≤ _ := this
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hfw : 0 ≤ factorialWeight p b j := by unfold factorialWeight; positivity
  rw [weight_eq, ← ENNReal.ofReal_toReal hc, ← ENNReal.ofReal_mul (div_nonneg hfw (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  rw [show p / 2 - 1 - a = (p / 2 - 1) + (-a) by ring, Real.rpow_add hj1, Real.rpow_neg hj1.le]
  calc factorialWeight p b j / ((j : ℝ) + 1) ^ a * c.toReal
      = (factorialWeight p b j * c.toReal) * (((j : ℝ) + 1) ^ a)⁻¹ := by ring
    _ ≤ (CW * ((j : ℝ) + 1) ^ (p / 2 - 1)) * (((j : ℝ) + 1) ^ a)⁻¹ :=
        mul_le_mul_of_nonneg_right hreal (inv_nonneg.mpr (by positivity))
    _ = CW * (((j : ℝ) + 1) ^ (p / 2 - 1) * (((j : ℝ) + 1) ^ a)⁻¹) := by ring

theorem measurable_gD_x (j : ℕ) {L : ℝ} (u : SmoothPeriodic L) : Measurable (fun x : ℝ => gD j x u) :=
  ENNReal.measurable_ofReal.comp (continuous_density (smoothPeriodic_contDiff L u) j).measurable

theorem measurable_set_gD (j : ℕ) (L : ℝ) (S : Set ℝ) :
    Measurable (fun u : SmoothPeriodic L => ∫⁻ x in S, gD j x u) := by
  have := (measurable_gD_joint j L).lintegral_prod_right' (ν := volume.restrict S)
  exact this

/-- one grade: `𝔼 ∫_{[s,t]} w_j ρ_{2j} = (t-s) · w_j · 𝔼 ρ_{2j}(·;0)`. -/
theorem lint_term (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (p a b : ℝ) (j : ℕ) (s t : ℝ) (hst : s ≤ t) :
    ∫⁻ u, (∫⁻ x in Set.Icc s t, weight p a b j * gD j x u) ∂μ =
      ENNReal.ofReal (t - s) * (weight p a b j * ∫⁻ u, gD j 0 u ∂μ) := by
  have h1 : ∀ u : SmoothPeriodic L, ∫⁻ x in Set.Icc s t, weight p a b j * gD j x u =
      weight p a b j * ∫⁻ x in Set.Icc s t, gD j x u :=
    fun u => lintegral_const_mul _ (measurable_gD_x j u)
  simp_rw [h1]
  rw [lintegral_const_mul _ (measurable_set_gD j L _), lintegral_set_gD β L hL μ h j, Real.volume_Icc]
  ring

theorem summable_tail (e : ℝ) (he : 0 < e) (K : ℝ) :
    Summable (fun j : ℕ => if K < (j : ℝ) then ((j : ℝ) + 1) ^ (-(1 + e)) else 0) := by
  have hg0 : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + e))) := Real.summable_nat_rpow.mpr (by linarith)
  have hg : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-(1 + e))) := by
    have := (summable_nat_add_iff 1).mpr hg0
    simpa [Nat.cast_add, Nat.cast_one] using this
  refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) hg
  · split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_refl 0
  · split_ifs
    · exact le_refl _
    · exact Real.rpow_nonneg (by positivity) _

/-- **Clause (1), μ-part, from an MO-01-type per-grade bound**, with `C = C_W · 2^e/e`, `e = a - p/2`. -/
theorem tail_bound_mu (p a b CW : ℝ) (hb : 0 < b) (ha : p / 2 < a) (hCW : 0 ≤ CW)
    (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L)) (h : IsFourierCanonicalLimit β L hL μ)
    (hMO : ∀ j : ℕ, chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (K : ℝ) (hK : 0 ≤ K) (s t : ℝ) (hst : s ≤ t) :
    ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u.val x) ∂μ ≤
      ENNReal.ofReal (CW * (2 ^ (a - p / 2) / (a - p / 2)) * (t - s) * (K + 1) ^ (p / 2 - a)) := by
  classical
  have he : 0 < a - p / 2 := by linarith
  set e := a - p / 2 with he_def
  set f : ℕ → ℝ := fun j => if K < (j : ℝ) then ((j : ℝ) + 1) ^ (-(1 + e)) else 0 with hf_def
  have hfnn : ∀ j, 0 ≤ f j := by
    intro j; simp only [f]; split_ifs
    · exact Real.rpow_nonneg (by positivity) _
    · exact le_refl 0
  -- exchange
  have hstep : ∀ u : SmoothPeriodic L, ∫⁻ x in Set.Icc s t,
      NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u.val x =
      ∑' j : ℕ, ∫⁻ x in Set.Icc s t, (if K < (j : ℝ) then weight p a b j * gD j x u else 0) := by
    intro u
    rw [← lintegral_tsum]
    · rfl
    · intro j; by_cases hj : K < (j : ℝ)
      · simp only [hj, if_true]; exact ((measurable_gD_x j u).const_mul _).aemeasurable
      · simp only [hj, if_false]; exact aemeasurable_const
  simp_rw [hstep]
  rw [lintegral_tsum]
  swap
  · intro j; by_cases hj : K < (j : ℝ)
    · simp only [hj, if_true]
      have hfe : (fun u : SmoothPeriodic L => ∫⁻ x in Set.Icc s t, weight p a b j * gD j x u) =
          fun u => weight p a b j * ∫⁻ x in Set.Icc s t, gD j x u :=
        funext fun u => lintegral_const_mul _ (measurable_gD_x j u)
      rw [hfe]
      exact ((measurable_set_gD j L _).const_mul _).aemeasurable
    · simp only [hj, if_false, lintegral_const, zero_mul]; exact aemeasurable_const
  -- termwise bound
  have hterm : ∀ j : ℕ, ∫⁻ u, (∫⁻ x in Set.Icc s t, (if K < (j : ℝ) then weight p a b j * gD j x u else 0)) ∂μ ≤
      ENNReal.ofReal ((t - s) * CW) * ENNReal.ofReal (f j) := by
    intro j; by_cases hj : K < (j : ℝ)
    · simp only [hj, if_true, f]
      rw [lint_term β L hL μ h p a b j s t hst]
      have hw := weight_mul_mean_le p a b CW hb β L hL μ h j (hMO j)
      rw [show p / 2 - 1 - a = -(1 + e) by rw [he_def]; ring] at hw
      rw [ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ t - s), mul_assoc,
        ← ENNReal.ofReal_mul hCW]
      exact mul_le_mul' le_rfl hw
    · simp only [hj, if_false, lintegral_const, zero_mul, f, ENNReal.ofReal_zero, mul_zero, le_refl]
  calc ∑' j : ℕ, ∫⁻ u, (∫⁻ x in Set.Icc s t, (if K < (j : ℝ) then weight p a b j * gD j x u else 0)) ∂μ
      ≤ ∑' j : ℕ, ENNReal.ofReal ((t - s) * CW) * ENNReal.ofReal (f j) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal ((t - s) * CW) * ENNReal.ofReal (∑' j : ℕ, f j) := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg hfnn (summable_tail e he K)]
    _ ≤ ENNReal.ofReal ((t - s) * CW) * ENNReal.ofReal (2 ^ e / e * (K + 1) ^ (-e)) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (tsum_tail_rpow_le e he K hK))
    _ = ENNReal.ofReal (CW * (2 ^ e / e) * (t - s) * (K + 1) ^ (p / 2 - a)) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) hCW)]
        congr 1
        rw [show p / 2 - a = -e by rw [he_def]; ring]
        ring

/-- clause (2) pointwise: the absolute tail is at most `B` times the damped tail when `|β_j| ≤ B ω_j`. -/
theorem absoluteTail_le (p a b K B : ℝ) (hB : 0 ≤ B) (β : ℕ → ℝ)
    (hβB : ∀ j, |β j| ≤ B * factorialWeight p b j) (u : SmoothLocal) (x : ℝ) :
    NlsGge.Signed.Periodic.CP7MO03Probe.absoluteTail β a K u x ≤
      ENNReal.ofReal B * NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x := by
  unfold NlsGge.Signed.Periodic.CP7MO03Probe.absoluteTail NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum (fun j => ?_)
  split_ifs
  · rw [weight_eq, ← mul_assoc, ← ENNReal.ofReal_mul hB]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
    have hj : (0 : ℝ) < ((j : ℝ) + 1) ^ a := by positivity
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hβB j) hj.le
  · simp

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- **MO-03 clauses (1)+(2), μ-part (exact conjunct text), conditional on MO01Statement.** -/
theorem clause12_mu (hMO1 : MO01Statement) :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u.val x) ∂μ ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) := by
  intro p b hp hb β hβ a ha
  obtain ⟨CW, hCW, hMO⟩ := hMO1.1 p b hp hb β hβ
  have he : 0 < a - p / 2 := by linarith
  refine ⟨CW * (2 ^ (a - p / 2) / (a - p / 2)), by positivity, ?_⟩
  intro L hL μ hμ K hK s t hst
  have h1 := tail_bound_mu p a b CW hb ha hCW β L (lt_of_lt_of_le one_pos hL) μ hμ
    (fun j => hMO j L hL μ hμ) K hK s t hst
  refine ⟨h1, fun B hB hβB => ?_⟩
  calc ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u.val x) ∂μ
      ≤ ∫⁻ u, (∫⁻ x in Set.Icc s t, ENNReal.ofReal B * dampedTail p a b K u.val x) ∂μ :=
        lintegral_mono (fun u => lintegral_mono (fun x => absoluteTail_le p a b K B hB β hβB u.val x))
    _ = ENNReal.ofReal B * ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal (CW * (2 ^ (a - p / 2) / (a - p / 2)) * (t - s) * (K + 1) ^ (p / 2 - a)) :=
        mul_le_mul' le_rfl h1
    _ = ENNReal.ofReal (B * (CW * (2 ^ (a - p / 2) / (a - p / 2)) * (t - s) * (K + 1) ^ (p / 2 - a))) :=
        (ENNReal.ofReal_mul hB).symm

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- witness: `clause12_mu`'s proposition is exactly the μ-part of MO-03 clause (1)/(2) (projection from MO03Statement). -/
theorem clause12_mu_is_conjunct (h : MO03Statement) :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
          IsFourierCanonicalLimit β L (lt_of_lt_of_le one_pos hL) μ →
          ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
            ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
              ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)) ∧
            (∀ B : ℝ, 0 ≤ B → (∀ j, |β j| ≤ B * factorialWeight p b j) →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteTail β a K u.val x) ∂μ ≤
                ENNReal.ofReal (B * (C * (t - s) * (K + 1) ^ (p / 2 - a))))) := by
  intro p b hp hb β hβ a ha
  obtain ⟨C, hC, h1, _⟩ := h.1 p b hp hb β hβ a ha
  exact ⟨C, hC, h1⟩

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- **MO-03 clause (5)(i) (exact conjunct text), conditional on MO01Statement** (compact-coefficient uniformity). -/
theorem clause5i_mu (hMO1 : MO01Statement) :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (Kc : Set (Fin (m + 1) → ℝ)), IsCompact Kc →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (NlsGge.Signed.Periodic.CP7MO03Probe.correctedCoefficients σ m c) L
              (lt_of_lt_of_le one_pos hL) μ →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))) := by
  intro p b hp hb σ BS η hσ m Kc hKc a ha
  obtain ⟨CW, hCW, hMO⟩ := hMO1.2 p b hp hb σ BS η hσ m Kc hKc
  have he : 0 < a - p / 2 := by linarith
  refine ⟨CW * (2 ^ (a - p / 2) / (a - p / 2)), by positivity, ?_⟩
  intro c hc L hL μ hμ K hK s t hst
  exact tail_bound_mu p a b CW hb ha hCW _ L (lt_of_lt_of_le one_pos hL) μ hμ
    (fun j => hMO c hc j L hL μ hμ) K hK s t hst

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- witness: `clause5i_mu`'s proposition is exactly conjunct (5)(i) (projection from MO03Statement). -/
theorem clause5i_is_conjunct (h : MO03Statement) :
    ∀ (p b : ℝ), 2 < p → 0 < b → ∀ (σ : ℕ → ℝ) (BS η : ℝ), IsConvexReferenceWith p b σ BS η →
      ∀ (m : ℕ) (Kc : Set (Fin (m + 1) → ℝ)), IsCompact Kc →
      ∀ a : ℝ, p / 2 < a → ∃ C : ℝ, 0 ≤ C ∧
        ∀ c ∈ Kc,
          (∀ (L : ℝ) (hL : 1 ≤ L) (μ : Measure (SmoothPeriodic L)),
            IsFourierCanonicalLimit (NlsGge.Signed.Periodic.CP7MO03Probe.correctedCoefficients σ m c) L
              (lt_of_lt_of_le one_pos hL) μ →
            ∀ (K : ℝ), 0 ≤ K → ∀ (s t : ℝ), s ≤ t →
              ∫⁻ u, (∫⁻ x in Set.Icc s t, dampedTail p a b K u.val x) ∂μ ≤
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a))) := by
  intro p b hp hb σ BS η hσ m Kc hKc a ha
  obtain ⟨C, hC, h5⟩ := h.2 p b hp hb σ BS η hσ m Kc hKc a ha
  exact ⟨C, hC, fun c hc => (h5 c hc).1⟩

end NlsGge.InfiniteVolume.Moments.MO03Cond


/-! ===== MO-03 round 3 (author mo03-cond, 2026-11-20): clauses (3) and (5)(ii), the ν-limit bounds, with the SAME constants;
assembly of MO03Statement from MO01Statement and an explicit named clause-(4) antecedent. Prefix = mo03_cond_r2.lean (989b82a0…),
plus four imports: KernelDefinitions (admitted fe67dfef; jet-evaluation continuity), LocalSpacesPolishHelpers (certified ST-07
2581c3e8; Polish SmoothLocal), Mathlib Portmanteau and DominatedConvergence. -/
namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- joint continuity of `(u,x) ↦ ρ_{2j}(u;x)` on `SmoothLocal × ℝ` (polynomial in the real jets). -/
theorem continuous_density_local (j : ℕ) :
    Continuous (fun q : SmoothLocal × ℝ => density j q.1.toFun q.2) := by
  have hjet : Continuous (fun q : SmoothLocal × ℝ => realJet j q.1.toFun q.2) := by
    refine continuous_pi (fun v => ?_)
    cases hv : v.2
    · simp only [realJet, hv]
      exact Complex.continuous_re.comp (NlsGge.Specification.continuous_smoothDerivativeEvaluation v.1)
    · simp only [realJet, hv]
      exact Complex.continuous_im.comp (NlsGge.Specification.continuous_smoothDerivativeEvaluation v.1)
  have he : (fun q : SmoothLocal × ℝ => density j q.1.toFun q.2) =
      fun q => MvPolynomial.eval (realJet j q.1.toFun q.2) (rhoPoly j) :=
    funext fun q => density_eq_eval_rhoPoly (smoothLocal_contDiff q.1) j q.2
  rw [he]
  exact (MvPolynomial.continuous_eval (rhoPoly j)).comp hjet

section Partial
variable (p a b K : ℝ)

/-- real weight `ω_j/(j+1)^a`. -/
def wr (j : ℕ) : ℝ := factorialWeight p b j / ((j : ℝ) + 1) ^ a

theorem wr_nonneg (j : ℕ) : 0 ≤ wr p a b j := by
  unfold wr factorialWeight; rw [pow_mul]; positivity

/-- real partial tail integrand `Σ_{j<n, j>K} w_j ρ_{2j}(u;x)`. -/
def hpart (n : ℕ) (u : SmoothLocal) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range n, if K < (j : ℝ) then wr p a b j * density j u.toFun x else 0

theorem hpart_nonneg (n : ℕ) (u : SmoothLocal) (x : ℝ) : 0 ≤ hpart p a b K n u x := by
  unfold hpart
  refine Finset.sum_nonneg (fun j _ => ?_)
  split_ifs
  · exact mul_nonneg (wr_nonneg p a b j) (density_nonneg j _ x)
  · exact le_refl 0

theorem continuous_hpart (n : ℕ) : Continuous (fun q : SmoothLocal × ℝ => hpart p a b K n q.1 q.2) := by
  unfold hpart
  refine continuous_finset_sum _ (fun j _ => ?_)
  by_cases hj : K < (j : ℝ)
  · simp only [hj, if_true]; exact continuous_const.mul (continuous_density_local j)
  · simp only [hj, if_false]; exact continuous_const

/-- ENNReal partial tail. -/
def epart (n : ℕ) (u : SmoothLocal) (x : ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range n, if K < (j : ℝ) then weight p a b j * ENNReal.ofReal (density j u.toFun x) else 0

theorem epart_eq (n : ℕ) (u : SmoothLocal) (x : ℝ) :
    epart p a b K n u x = ENNReal.ofReal (hpart p a b K n u x) := by
  unfold epart hpart
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by
    split_ifs
    · exact mul_nonneg (wr_nonneg p a b j) (density_nonneg j _ x)
    · exact le_refl 0)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split_ifs
  · rw [ENNReal.ofReal_mul (wr_nonneg p a b j), weight_eq]; rfl
  · simp

theorem dampedTail_eq_iSup (u : SmoothLocal) (x : ℝ) :
    NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x = ⨆ n, epart p a b K n u x := by
  unfold NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail epart
  exact ENNReal.tsum_eq_iSup_nat

theorem epart_mono (u : SmoothLocal) (x : ℝ) : Monotone (fun n => epart p a b K n u x) := by
  intro m n hmn
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr hmn)

/-- the continuous truncated functional `g_n(u) = ∫_s^t h_n(u,x) dx`. -/
def gpart (n : ℕ) (s t : ℝ) (u : SmoothLocal) : ℝ := ∫ x in s..t, hpart p a b K n u x

theorem continuous_gpart (n : ℕ) (s t : ℝ) : Continuous (gpart p a b K n s t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (continuous_hpart p a b K n) s t

theorem gpart_nonneg (n : ℕ) (s t : ℝ) (hst : s ≤ t) (u : SmoothLocal) : 0 ≤ gpart p a b K n s t u :=
  intervalIntegral.integral_nonneg hst (fun x _ => hpart_nonneg p a b K n u x)

theorem ofReal_gpart (n : ℕ) (s t : ℝ) (hst : s ≤ t) (u : SmoothLocal) :
    ENNReal.ofReal (gpart p a b K n s t u) = ∫⁻ x in Set.Icc s t, epart p a b K n u x := by
  unfold gpart
  rw [intervalIntegral.integral_of_le hst, ofReal_integral_eq_lintegral_ofReal]
  · rw [setLIntegral_congr Ioc_ae_eq_Icc]
    exact lintegral_congr (fun x => (epart_eq p a b K n u x).symm)
  · exact ((continuous_hpart p a b K n).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  · exact Filter.Eventually.of_forall (fun x => hpart_nonneg p a b K n u x)

theorem measurable_epart_x (n : ℕ) (u : SmoothLocal) : Measurable (fun x => epart p a b K n u x) := by
  have : (fun x => epart p a b K n u x) = fun x => ENNReal.ofReal (hpart p a b K n u x) :=
    funext fun x => epart_eq p a b K n u x
  rw [this]
  exact ENNReal.measurable_ofReal.comp ((continuous_hpart p a b K n).comp
    (continuous_const.prodMk continuous_id)).measurable

/-- `u ↦ ∫_{[s,t]} dampedTail(u,·)` is the increasing supremum of the continuous `ofReal ∘ g_n`. -/
theorem lint_dampedTail_eq_iSup (s t : ℝ) (hst : s ≤ t) (u : SmoothLocal) :
    ∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x =
      ⨆ n, ENNReal.ofReal (gpart p a b K n s t u) := by
  simp_rw [dampedTail_eq_iSup p a b K u]
  rw [lintegral_iSup (fun n => measurable_epart_x p a b K n u) (fun m n hmn x => epart_mono p a b K u x hmn)]
  simp_rw [ofReal_gpart p a b K _ s t hst u]

theorem measurable_lint_dampedTail (s t : ℝ) (hst : s ≤ t) :
    Measurable (fun u : SmoothLocal =>
      ∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x) := by
  have : (fun u : SmoothLocal => ∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x) =
      fun u => ⨆ n, ENNReal.ofReal (gpart p a b K n s t u) :=
    funext fun u => lint_dampedTail_eq_iSup p a b K s t hst u
  rw [this]
  exact Measurable.iSup (fun n => ENNReal.measurable_ofReal.comp (continuous_gpart p a b K n s t).measurable)

end Partial

/-- **ν-limit damped-tail bound (generic; clauses (3) and (5)(ii))**: if every `μ_k` satisfies the per-grade MO-01 bound with
the SAME `C_W`, then the weak limit `ν` of `ν_k = (μ_k).map val` obeys the bound with the same `C = C_W · 2^e/e`. -/
theorem tail_bound_nu (p a b CW : ℝ) (hb : 0 < b) (ha : p / 2 < a) (hCW : 0 ≤ CW) (β : ℕ → ℝ)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (μ : ∀ k, Measure (SmoothPeriodic (L k)))
    (hμ : ∀ k, IsFourierCanonicalLimit β (L k) (hL k) (μ k))
    (hMO : ∀ k j, chargeMeanExt j (L k) (μ k) < ⊤ ∧
      factorialWeight p b j / L k * (chargeMeanExt j (L k) (μ k)).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (νk : ℕ → ProbabilityMeasure SmoothLocal)
    (hν : ∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val))
    (ν : ProbabilityMeasure SmoothLocal) (hconv : Tendsto νk atTop (𝓝 ν))
    (K : ℝ) (hK : 0 ≤ K) (s t : ℝ) (hst : s ≤ t) :
    ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x) ∂(ν : Measure SmoothLocal) ≤
      ENNReal.ofReal (CW * (2 ^ (a - p / 2) / (a - p / 2)) * (t - s) * (K + 1) ^ (p / 2 - a)) := by
  set bound := ENNReal.ofReal (CW * (2 ^ (a - p / 2) / (a - p / 2)) * (t - s) * (K + 1) ^ (p / 2 - a))
  -- bound for every k
  have hk : ∀ k, ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K u x)
      ∂(νk k : Measure SmoothLocal) ≤ bound := by
    intro k
    rw [hν k, lintegral_map (measurable_lint_dampedTail p a b K s t hst) measurable_subtype_coe]
    exact tail_bound_mu p a b CW hb ha hCW β (L k) (hL k) (μ k) (hμ k) (hMO k) K hK s t hst
  simp_rw [lint_dampedTail_eq_iSup p a b K s t hst]
  rw [lintegral_iSup (f := fun n u => ENNReal.ofReal (gpart p a b K n s t u))
    (fun n => (ENNReal.measurable_ofReal.comp (continuous_gpart p a b K n s t).measurable :
      Measurable (fun u => ENNReal.ofReal (gpart p a b K n s t u))))
    (fun m n hmn u => by
      show ENNReal.ofReal (gpart p a b K m s t u) ≤ ENNReal.ofReal (gpart p a b K n s t u)
      rw [ofReal_gpart p a b K m s t hst u, ofReal_gpart p a b K n s t hst u]
      exact lintegral_mono (fun x => epart_mono p a b K u x hmn))]
  refine iSup_le (fun n => ?_)
  have hport := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ := (ν : Measure SmoothLocal)) (μs := fun k => (νk k : Measure SmoothLocal))
    (continuous_gpart p a b K n s t) (fun u => gpart_nonneg p a b K n s t hst u)
    (fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG)
  refine hport.trans ?_
  have hle : ∀ k, ∫⁻ u, ENNReal.ofReal (gpart p a b K n s t u) ∂(νk k : Measure SmoothLocal) ≤ bound := by
    intro k
    refine le_trans (lintegral_mono (fun u => ?_)) (hk k)
    rw [ofReal_gpart p a b K n s t hst u]
    refine lintegral_mono (fun x => ?_)
    rw [dampedTail_eq_iSup p a b K u x]
    exact le_iSup (fun m => epart p a b K m u x) n
  calc atTop.liminf (fun k => ∫⁻ u, ENNReal.ofReal (gpart p a b K n s t u) ∂(νk k : Measure SmoothLocal))
      ≤ atTop.liminf (fun _ : ℕ => bound) := Filter.liminf_le_liminf (Filter.Eventually.of_forall hle)
    _ = bound := Filter.liminf_const bound


/-- generic clause-(2) transfer: absolute tail integral ≤ `B` · damped tail integral, for any law and any field map. -/
theorem abs_le_damped {X : Type*} [MeasurableSpace X] (m : Measure X) (φ : X → SmoothLocal)
    (p a b K B : ℝ) (hB : 0 ≤ B) (β : ℕ → ℝ) (hβB : ∀ j, |β j| ≤ B * factorialWeight p b j) (s t : ℝ) :
    ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.absoluteTail β a K (φ u) x) ∂m ≤
      ENNReal.ofReal B * ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K (φ u) x) ∂m := by
  calc ∫⁻ u, (∫⁻ x in Set.Icc s t, NlsGge.Signed.Periodic.CP7MO03Probe.absoluteTail β a K (φ u) x) ∂m
      ≤ ∫⁻ u, (∫⁻ x in Set.Icc s t, ENNReal.ofReal B *
          NlsGge.Signed.Periodic.CP7MO03Probe.dampedTail p a b K (φ u) x) ∂m :=
        lintegral_mono (fun u => lintegral_mono (fun x => absoluteTail_le p a b K B hB β hβB (φ u) x))
    _ = _ := by simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- **MO-03 clause (4), as an explicit named antecedent** (exact clause-(4) text with its own binders; it does not involve the
constant `C`). Pending MO-02 (DEF-LOCAL-POLYNOMIAL-TEST review). -/
def Clause4Prop : Prop :=
  ∀ (p b : ℝ), 2 < p → 0 < b → ∀ β : ℕ → ℝ, IsAdmissible p b β → ∀ a : ℝ, p / 2 < a →
    ∀ (L : ℕ → ℝ) (hL : ∀ k, 1 ≤ L k), Tendsto L atTop atTop →
      ∀ (μ : ∀ k, Measure (SmoothPeriodic (L k))),
        (∀ k, IsFourierCanonicalLimit β (L k) (lt_of_lt_of_le one_pos (hL k)) (μ k)) →
      ∀ (νk : ℕ → ProbabilityMeasure SmoothLocal),
        (∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val)) →
      ∀ ν : ProbabilityMeasure SmoothLocal, Tendsto νk atTop (𝓝 ν) →
          (∀ (s t : ℝ), s ≤ t → ∀ J : ℕ,
            (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, energy p a b u x) ∂(ν : Measure SmoothLocal))) ∧
            (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal)) < ⊤ ∧
            Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(νk k : Measure SmoothLocal))
              atTop (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, absoluteEnergy β a J u x) ∂(ν : Measure SmoothLocal))))

/-- **MO-03 (exact approved statement r2), conditional on MO01Statement and the named clause-(4) antecedent.**
Clauses (1),(2),(3),(5)(i),(5)(ii) are PROVED here with the same constants; clause (4) is the antecedent. -/
theorem MO03_of_MO01_clause4 (hMO1 : MO01Statement) (h4 : Clause4Prop) : MO03Statement := by
  unfold MO03Statement
  refine ⟨?_, ?_⟩
  · intro p b hp hb β hβ a ha
    obtain ⟨CW, hCW, hMO⟩ := hMO1.1 p b hp hb β hβ
    have he : 0 < a - p / 2 := by linarith
    refine ⟨CW * (2 ^ (a - p / 2) / (a - p / 2)), by positivity, ?_, ?_⟩
    · intro L hL μ hμ K hK s t hst
      have h1 := tail_bound_mu p a b CW hb ha hCW β L (lt_of_lt_of_le one_pos hL) μ hμ
        (fun j => hMO j L hL μ hμ) K hK s t hst
      refine ⟨h1, fun B hB hβB => ?_⟩
      refine (abs_le_damped μ (fun u => u.val) p a b K B hB β hβB s t).trans ?_
      rw [ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl h1
    · intro L hL hLt μ hμ νk hν ν hconv
      refine ⟨fun K hK s t hst => ?_, h4 p b hp hb β hβ a ha L hL hLt μ hμ νk hν ν hconv⟩
      have h1 := tail_bound_nu p a b CW hb ha hCW β L (fun k => lt_of_lt_of_le one_pos (hL k)) μ hμ
        (fun k j => hMO j (L k) (hL k) (μ k) (hμ k)) νk hν ν hconv K hK s t hst
      refine ⟨h1, fun B hB hβB => ?_⟩
      refine (abs_le_damped (ν : Measure SmoothLocal) id p a b K B hB β hβB s t).trans ?_
      rw [ENNReal.ofReal_mul hB]
      exact mul_le_mul' le_rfl h1
  · intro p b hp hb σ BS η hσ m Kc hKc a ha
    obtain ⟨CW, hCW, hMO⟩ := hMO1.2 p b hp hb σ BS η hσ m Kc hKc
    have he : 0 < a - p / 2 := by linarith
    refine ⟨CW * (2 ^ (a - p / 2) / (a - p / 2)), by positivity, fun c hc => ⟨?_, ?_⟩⟩
    · intro L hL μ hμ K hK s t hst
      exact tail_bound_mu p a b CW hb ha hCW _ L (lt_of_lt_of_le one_pos hL) μ hμ
        (fun j => hMO c hc j L hL μ hμ) K hK s t hst
    · intro L hL hLt μ hμ νk hν ν hconv K hK s t hst
      exact tail_bound_nu p a b CW hb ha hCW _ L (fun k => lt_of_lt_of_le one_pos (hL k)) μ hμ
        (fun k j => hMO c hc j (L k) (hL k) (μ k) (hμ k)) νk hν ν hconv K hK s t hst

end NlsGge.InfiniteVolume.Moments.MO03Cond


/-! ===== MO-03 round 4, stage 1 (author mo03-cond, 2026-11-20): MO-14-type period-uniform fixed derivative moments, from
MO01Statement + the CERTIFIED `NlsGge.Hierarchy.Positive.fixed_charge_coercivity` (IN-FIXED-CHARGE-COERCIVITY 6b124721) +
translation invariance. Prefix = mo03_cond_r3.lean (6b611bfc…) verbatim. Source: 06_charge_moments.tex:207-232 (MO-14 + proof). -/
namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- pointwise derivative moment integrand `‖u^{(k)}(x)‖^e` on the periodic field space. -/
def dD (k : ℕ) (e : ℝ) {L : ℝ} (x : ℝ) (u : SmoothPeriodic L) : ℝ≥0∞ :=
  ENNReal.ofReal (‖iteratedDeriv k u.val.toFun x‖ ^ e)

theorem continuous_dD_local (k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    Continuous (fun q : SmoothLocal × ℝ => ‖iteratedDeriv k q.1.toFun q.2‖ ^ e) :=
  (NlsGge.Specification.continuous_smoothDerivativeEvaluation k).norm.rpow_const (fun _ => Or.inr he)

theorem measurable_dD_joint (k : ℕ) (e : ℝ) (he : 0 ≤ e) (L : ℝ) :
    Measurable (fun q : SmoothPeriodic L × ℝ => dD k e q.2 q.1) := by
  have hm : Measurable (fun q : SmoothPeriodic L × ℝ =>
      ENNReal.ofReal ((fun r : SmoothLocal × ℝ => ‖iteratedDeriv k r.1.toFun r.2‖ ^ e) (q.1.val, q.2))) :=
    ENNReal.measurable_ofReal.comp ((continuous_dD_local k e he).measurable.comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  exact hm

theorem measurable_dD (k : ℕ) (e : ℝ) (he : 0 ≤ e) (L x : ℝ) : Measurable (dD k e (L := L) x) := by
  have hm : Measurable (fun u : SmoothPeriodic L =>
      ENNReal.ofReal ((fun r : SmoothLocal × ℝ => ‖iteratedDeriv k r.1.toFun r.2‖ ^ e) (u.val, x))) :=
    ENNReal.measurable_ofReal.comp ((continuous_dD_local k e he).measurable.comp
      (measurable_subtype_coe.prodMk measurable_const))
  exact hm

/-- translation invariance: `𝔼 ‖u^{(k)}(x)‖^e` does not depend on `x`. -/
theorem lintegral_dD_const (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (k : ℕ) (e : ℝ) (he : 0 ≤ e) (x : ℝ) :
    ∫⁻ u, dD k e x u ∂μ = ∫⁻ u, dD k e 0 u ∂μ := by
  haveI := isProb_of_canonical_copy β L hL μ h
  obtain ⟨hT, hmap⟩ := NlsGge.Signed.Periodic.Invariance.canonical_translate_invariant β L hL μ h x
  conv_rhs => rw [← hmap]
  rw [lintegral_map (measurable_dD k e he L 0) hT]
  refine lintegral_congr (fun u => ?_)
  simp only [dD]
  congr 2
  change ‖iteratedDeriv k u.val.toFun x‖ = ‖iteratedDeriv k (fun z => u.val.toFun (z + x)) 0‖
  rw [iteratedDeriv_comp_add_const]
  simp

/-- Tonelli: `𝔼 ∫_{(0,L]} ‖u^{(k)}‖^e = L · 𝔼 ‖u^{(k)}(0)‖^e`. -/
theorem lintegral_period_dD (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (k : ℕ) (e : ℝ) (he : 0 ≤ e) :
    ∫⁻ u, (∫⁻ x in Set.Ioc 0 L, dD k e x u) ∂μ = ENNReal.ofReal L * ∫⁻ u, dD k e 0 u ∂μ := by
  haveI := isProb_of_canonical_copy β L hL μ h
  rw [lintegral_lintegral_swap ((measurable_dD_joint k e he L).aemeasurable)]
  simp_rw [lintegral_dD_const β L hL μ h k e he]
  rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- **MO-14-type moment bound (stage 1, PROVED from an MO-01-type bound)**: for `k ≤ j`, with `e = 2(j+1)/(k+1)`,
`𝔼_μ ‖u^{(k)}(x)‖^e ≤ C_j · C_W (j+1)^{p/2-1} / ω_j`, uniformly in `L ≥ 1` (indeed `L > 0`) and `x`. -/
theorem deriv_moment_le (p b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : IsFourierCanonicalLimit β L hL μ) (j k : ℕ) (hkj : k ≤ j)
    (Cj : ℝ) (hCj : ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
        ∀ k : ℕ, k ≤ j →
          ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^ ((2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1)) ≤
            Cj * periodCharge j L u)
    (hMOj : chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (x : ℝ) :
    ∫⁻ u, dD k ((2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1)) x u ∂μ ≤
      ENNReal.ofReal (max Cj 0 * (CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j)) := by
  set e : ℝ := (2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1) with he_def
  have he : 0 ≤ e := by positivity
  have hω : 0 < factorialWeight p b j := by unfold factorialWeight; rw [pow_mul]; positivity
  rw [lintegral_dD_const β L hL μ h k e he x]
  -- per field: ∫⁻_{(0,L]} ‖u^{(k)}‖^e ≤ ofReal (max Cj 0) * ofReal (Q_{2j,L})
  have hpt : ∀ u : SmoothPeriodic L, ∫⁻ x in Set.Ioc 0 L, dD k e x u ≤
      ENNReal.ofReal (max Cj 0) * ENNReal.ofReal (periodCharge j L u.val.toFun) := by
    intro u
    have hcont : Continuous (fun x => ‖iteratedDeriv k u.val.toFun x‖ ^ e) :=
      ((smoothPeriodic_contDiff L u).continuous_iteratedDeriv k (by simp)).norm.rpow_const (fun _ => Or.inr he)
    have hint : ∫⁻ x in Set.Ioc 0 L, dD k e x u = ENNReal.ofReal (∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u.val.toFun x‖ ^ e) := by
      rw [intervalIntegral.integral_of_le hL.le, ofReal_integral_eq_lintegral_ofReal]
      · rfl
      · exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
      · exact Filter.Eventually.of_forall (fun x => Real.rpow_nonneg (norm_nonneg _) _)
    have hQ : 0 ≤ periodCharge j L u.val.toFun :=
      intervalIntegral.integral_nonneg hL.le (fun x _ => density_nonneg j _ x)
    have hco := hCj L u.val.toFun hL (smoothPeriodic_contDiff L u) u.property k hkj
    rw [hint, ← ENNReal.ofReal_mul (le_max_right _ _)]
    apply ENNReal.ofReal_le_ofReal
    exact hco.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hQ)
  have hsum : ∫⁻ u, (∫⁻ x in Set.Ioc 0 L, dD k e x u) ∂μ ≤
      ∫⁻ u, ENNReal.ofReal (max Cj 0) * ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ :=
    lintegral_mono hpt
  rw [lintegral_period_dD β L hL μ h k e he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at hsum
  -- chargeMeanExt = ∫⁻ ofReal Q
  have hcm : ∫⁻ u, ENNReal.ofReal (periodCharge j L u.val.toFun) ∂μ = chargeMeanExt j L μ := rfl
  rw [hcm] at hsum
  -- bound chargeMeanExt by L·C_W(j+1)^{p/2-1}/ω_j
  have hfin := hMOj.1
  have hreal : (chargeMeanExt j L μ).toReal ≤ L * (CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j) := by
    have h2 := hMOj.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hL] at h2
    rw [mul_div_assoc', le_div_iff₀ hω]
    linarith
  have hcmle : chargeMeanExt j L μ ≤ ENNReal.ofReal L *
      ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j) := by
    rw [← ENNReal.ofReal_mul hL.le, ← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal hreal
  have hLpos : ENNReal.ofReal L ≠ 0 := by simp [hL]
  have hLtop : ENNReal.ofReal L ≠ ⊤ := ENNReal.ofReal_ne_top
  have key : ENNReal.ofReal L * ∫⁻ u, dD k e 0 u ∂μ ≤ ENNReal.ofReal L *
      (ENNReal.ofReal (max Cj 0) * ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j)) := by
    calc ENNReal.ofReal L * ∫⁻ u, dD k e 0 u ∂μ ≤ ENNReal.ofReal (max Cj 0) * chargeMeanExt j L μ := hsum
      _ ≤ ENNReal.ofReal (max Cj 0) * (ENNReal.ofReal L *
            ENNReal.ofReal (CW * ((j : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b j)) := mul_le_mul' le_rfl hcmle
      _ = _ := by ring
  have := (ENNReal.mul_le_mul_iff_right hLpos hLtop).1 key
  rw [← ENNReal.ofReal_mul (le_max_right _ _)] at this
  exact this

end NlsGge.InfiniteVolume.Moments.MO03Cond


/-! ===== MO-03 round 5, stage 2 (author mo03-cond, 2026-11-20): deterministic polynomial domination of `ρ_{2j}` by jet norms.
Prefix = mo03_cond_r4.lean (c7a020bc…) verbatim. -/
namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory NlsGge.Hierarchy.Positive

/-- generic: `|P(y)| ≤ (Σ |coeff|) · (1 + Σ_i |y_i|)^{totalDegree P}`. -/
theorem eval_abs_le {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (y : ι → ℝ) :
    |MvPolynomial.eval y P| ≤ (∑ d ∈ P.support, |P.coeff d|) * (1 + ∑ i, |y i|) ^ P.totalDegree := by
  set B := 1 + ∑ i, |y i| with hBdef
  have hsum : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg (y i))
  have hB1 : 1 ≤ B := by linarith
  have hyB : ∀ i, |y i| ≤ B := fun i => by
    have := Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
    linarith
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun d hd => ?_))
  rw [abs_mul, Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc ∏ i, |y i ^ d i| = ∏ i, |y i| ^ d i := by simp only [abs_pow]
    _ ≤ ∏ i, B ^ d i := by
        gcongr with i
        exact hyB i
    _ = B ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ B ^ P.totalDegree := by
        apply pow_le_pow_right₀ hB1
        have := MvPolynomial.le_totalDegree hd
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

/-- **stage 2**: `ρ_{2j}(u;x) ≤ C_j (1 + Σ_v ‖u^{(v)}(x)‖)^{D_j}`, with `C_j = Σ|coeff(rhoPoly j)|`, `D_j = totalDegree`. -/
theorem density_le_jet (j : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    density j u x ≤ (∑ d ∈ (rhoPoly j).support, |(rhoPoly j).coeff d|) *
      (1 + ∑ v : Fin (j + 1) × Bool, ‖iteratedDeriv v.1 u x‖) ^ (rhoPoly j).totalDegree := by
  rw [density_eq_eval_rhoPoly hu j x]
  refine (le_abs_self _).trans ((eval_abs_le _ _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  gcongr with v
  unfold realJet
  split_ifs
  · exact Complex.abs_im_le_norm _
  · exact Complex.abs_re_le_norm _

end NlsGge.InfiniteVolume.Moments.MO03Cond


/-! ===== MO-03 round 6, stage 2b (author mo03-cond, 2026-11-20). Prefix = mo03_cond_r5.lean (b0a33ac4…) verbatim. -/
namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic NlsGge.InfiniteVolume
open scoped ENNReal
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

/-- `Cρ j = Σ|coeff(rhoPoly j)|`, `Dρ j = totalDegree (rhoPoly j)`. -/
def Cρ (j : ℕ) : ℝ := ∑ d ∈ (rhoPoly j).support, |(rhoPoly j).coeff d|
def Dρ (j : ℕ) : ℕ := (rhoPoly j).totalDegree

theorem Cρ_nonneg (j : ℕ) : 0 ≤ Cρ j := Finset.sum_nonneg (fun _ _ => abs_nonneg _)

/-- power-mean: `(1 + Σ_v a_v)^{m+1} ≤ (#ι+1)^m (1 + Σ_v a_v^{m+1})` for `a ≥ 0`. -/
theorem one_add_sum_pow_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ v, 0 ≤ a v) (m : ℕ) :
    (1 + ∑ v, a v) ^ (m + 1) ≤ ((Fintype.card ι : ℝ) + 1) ^ m * (1 + ∑ v, a v ^ (m + 1)) := by
  classical
  let f : Option ι → ℝ := fun o => Option.elim o 1 a
  have hf : ∀ o ∈ (Finset.univ : Finset (Option ι)), 0 ≤ f o := by
    intro o _; cases o
    · simp [f]
    · exact ha _
  have h := pow_sum_div_card_le_sum_pow hf m
  have hs : ∑ o, f o = 1 + ∑ v, a v := by simp [f, Fintype.sum_option]
  have hs2 : ∑ o, f o ^ (m + 1) = 1 + ∑ v, a v ^ (m + 1) := by simp [f, Fintype.sum_option]
  have hc : ((Finset.univ : Finset (Option ι)).card : ℝ) = (Fintype.card ι : ℝ) + 1 := by
    simp [Finset.card_univ, Fintype.card_option]
  rw [hs, hs2, hc] at h
  have hpos : (0 : ℝ) < ((Fintype.card ι : ℝ) + 1) ^ m := by positivity
  rw [div_le_iff₀ hpos] at h
  linarith

/-- deterministic: `ρ_{2j}² ≤ Cρ² (2(j+1)+1)^{2D+1} (1 + Σ_v ‖u^{(v)}‖^{2D+2})`. -/
theorem density_sq_le (j : ℕ) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (x : ℝ) :
    density j u x ^ 2 ≤ Cρ j ^ 2 * ((Fintype.card (Fin (j + 1) × Bool) : ℝ) + 1) ^ (2 * Dρ j + 1) *
      (1 + ∑ v : Fin (j + 1) × Bool, ‖iteratedDeriv v.1 u x‖ ^ (2 * Dρ j + 2)) := by
  set S := ∑ v : Fin (j + 1) × Bool, ‖iteratedDeriv v.1 u x‖ with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have h1 := density_le_jet j hu x
  have h0 := density_nonneg j u x
  have hsq : density j u x ^ 2 ≤ Cρ j ^ 2 * (1 + S) ^ (2 * Dρ j) := by
    have := pow_le_pow_left₀ h0 h1 2
    calc density j u x ^ 2 ≤ (Cρ j * (1 + S) ^ Dρ j) ^ 2 := this
      _ = Cρ j ^ 2 * (1 + S) ^ (2 * Dρ j) := by rw [mul_pow, ← pow_mul, mul_comm (Dρ j) 2]
  have hmono : (1 + S) ^ (2 * Dρ j) ≤ (1 + S) ^ (2 * Dρ j + 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have hpm := one_add_sum_pow_le (fun v : Fin (j + 1) × Bool => ‖iteratedDeriv v.1 u x‖) (fun _ => norm_nonneg _)
    (2 * Dρ j + 1)
  rw [show 2 * Dρ j + 1 + 1 = 2 * Dρ j + 2 by ring] at hpm
  calc density j u x ^ 2 ≤ Cρ j ^ 2 * (1 + S) ^ (2 * Dρ j) := hsq
    _ ≤ Cρ j ^ 2 * (1 + S) ^ (2 * Dρ j + 2) := mul_le_mul_of_nonneg_left hmono (sq_nonneg _)
    _ ≤ Cρ j ^ 2 * (((Fintype.card (Fin (j + 1) × Bool) : ℝ) + 1) ^ (2 * Dρ j + 1) *
          (1 + ∑ v : Fin (j + 1) × Bool, ‖iteratedDeriv v.1 u x‖ ^ (2 * Dρ j + 2))) :=
        mul_le_mul_of_nonneg_left hpm (sq_nonneg _)
    _ = _ := by ring


/-- index for the stage-1 bound giving exponent `2(D+1)` at derivative order `k`. -/
def jIdx (D k : ℕ) : ℕ := (D + 1) * (k + 1) - 1

theorem jIdx_succ (D k : ℕ) : jIdx D k + 1 = (D + 1) * (k + 1) := by
  unfold jIdx; have : 1 ≤ (D + 1) * (k + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity); omega

theorem k_le_jIdx (D k : ℕ) : k ≤ jIdx D k := by
  have h := jIdx_succ D k
  have : k + 1 ≤ (D + 1) * (k + 1) := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem exp_jIdx (D k : ℕ) : (2 * (((jIdx D k : ℕ) : ℝ) + 1)) / (((k : ℕ) : ℝ) + 1) = ((2 * D + 2 : ℕ) : ℝ) := by
  have h : ((jIdx D k : ℕ) : ℝ) + 1 = ((D : ℝ) + 1) * ((k : ℝ) + 1) := by exact_mod_cast jIdx_succ D k
  rw [h]; push_cast; field_simp

/-- coercivity constants (certified IN-FIXED-CHARGE-COERCIVITY). -/
noncomputable def Ccoer (j : ℕ) : ℝ := (fixed_charge_coercivity j).choose

theorem Ccoer_spec (j : ℕ) : ∀ (L : ℝ) (u : ℝ → ℂ), 0 < L → ContDiff ℝ ∞ u → Function.Periodic u L →
    ∀ k : ℕ, k ≤ j →
      ∫ x in (0 : ℝ)..L, ‖iteratedDeriv k u x‖ ^ ((2 * ((j : ℝ) + 1)) / ((k : ℝ) + 1)) ≤ Ccoer j * periodCharge j L u :=
  (fixed_charge_coercivity j).choose_spec.1

/-- uniform bound for one derivative-power moment at exponent `2(D+1)`. -/
noncomputable def Bk (p b CW : ℝ) (D k : ℕ) : ℝ :=
  max (Ccoer (jIdx D k)) 0 * (CW * (((jIdx D k : ℕ) : ℝ) + 1) ^ (p / 2 - 1) / factorialWeight p b (jIdx D k))

/-- **stage 2b**: uniform second moment of `ρ_{2j}(·;x)` from per-grade MO-01 bounds at all indices. -/
theorem density_sq_moment (p b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : IsFourierCanonicalLimit β L hL μ)
    (hMO : ∀ j : ℕ, chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (j : ℕ) (x : ℝ) :
    ∫⁻ u, ENNReal.ofReal (density j u.val.toFun x ^ 2) ∂μ ≤
      ENNReal.ofReal (Cρ j ^ 2 * ((Fintype.card (Fin (j + 1) × Bool) : ℝ) + 1) ^ (2 * Dρ j + 1)) *
        (1 + ∑ v : Fin (j + 1) × Bool, ENNReal.ofReal (Bk p b CW (Dρ j) v.1)) := by
  haveI := isProb_of_canonical_copy β L hL μ h
  set K := Cρ j ^ 2 * ((Fintype.card (Fin (j + 1) × Bool) : ℝ) + 1) ^ (2 * Dρ j + 1) with hK
  have hK0 : 0 ≤ K := by positivity
  -- each power moment equals a stage-1 integrand
  have hpow : ∀ (v : Fin (j + 1) × Bool) (u : SmoothPeriodic L),
      ENNReal.ofReal (‖iteratedDeriv v.1 u.val.toFun x‖ ^ (2 * Dρ j + 2)) =
        dD v.1 ((2 * (((jIdx (Dρ j) v.1 : ℕ) : ℝ) + 1)) / ((((v.1 : ℕ)) : ℝ) + 1)) x u := by
    intro v u
    unfold dD
    rw [exp_jIdx, Real.rpow_natCast]
  have hpt : ∀ u : SmoothPeriodic L, ENNReal.ofReal (density j u.val.toFun x ^ 2) ≤
      ENNReal.ofReal K * (1 + ∑ v : Fin (j + 1) × Bool,
        dD v.1 ((2 * (((jIdx (Dρ j) v.1 : ℕ) : ℝ) + 1)) / ((((v.1 : ℕ)) : ℝ) + 1)) x u) := by
    intro u
    have hd := density_sq_le j (smoothPeriodic_contDiff L u) x
    calc ENNReal.ofReal (density j u.val.toFun x ^ 2)
        ≤ ENNReal.ofReal (K * (1 + ∑ v : Fin (j + 1) × Bool, ‖iteratedDeriv v.1 u.val.toFun x‖ ^ (2 * Dρ j + 2))) :=
          ENNReal.ofReal_le_ofReal (by rw [hK]; exact hd)
      _ = ENNReal.ofReal K * (1 + ∑ v : Fin (j + 1) × Bool,
            ENNReal.ofReal (‖iteratedDeriv v.1 u.val.toFun x‖ ^ (2 * Dρ j + 2))) := by
          rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg (fun _ _ => by positivity)),
            ENNReal.ofReal_one, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      _ = _ := by simp_rw [hpow]
  calc ∫⁻ u, ENNReal.ofReal (density j u.val.toFun x ^ 2) ∂μ
      ≤ ∫⁻ u, ENNReal.ofReal K * (1 + ∑ v : Fin (j + 1) × Bool,
          dD v.1 ((2 * (((jIdx (Dρ j) v.1 : ℕ) : ℝ) + 1)) / ((((v.1 : ℕ)) : ℝ) + 1)) x u) ∂μ := lintegral_mono hpt
    _ = ENNReal.ofReal K * (1 + ∑ v : Fin (j + 1) × Bool,
          ∫⁻ u, dD v.1 ((2 * (((jIdx (Dρ j) v.1 : ℕ) : ℝ) + 1)) / ((((v.1 : ℕ)) : ℝ) + 1)) x u ∂μ) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const,
          measure_univ, one_mul, lintegral_finset_sum _ (fun v _ => measurable_dD _ _ (by positivity) L x)]
    _ ≤ ENNReal.ofReal K * (1 + ∑ v : Fin (j + 1) × Bool, ENNReal.ofReal (Bk p b CW (Dρ j) v.1)) := by
        gcongr with v
        exact deriv_moment_le p b CW hb β L hL μ h (jIdx (Dρ j) v.1) v.1 (k_le_jIdx _ _) _ (Ccoer_spec _)
          (hMO _) x


section UI
open Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] [HasOuterApproxClosed Ω]

/-- the truncation `min(F, n)` as a bounded continuous `ℝ≥0`-valued function. -/
noncomputable def truncBCF (F : Ω → ℝ) (hF : Continuous F) (n : ℕ) : BoundedContinuousFunction Ω NNReal :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => Real.toNNReal (min (F z) n), continuous_real_toNNReal.comp (hF.min continuous_const)⟩ n
    (fun x y => by
      simp only [ContinuousMap.coe_mk, NNReal.dist_eq]
      have h1 : ((Real.toNNReal (min (F x) n) : NNReal) : ℝ) ≤ n := by
        rw [Real.coe_toNNReal']; exact max_le (min_le_right _ _) (Nat.cast_nonneg n)
      have h2 : ((Real.toNNReal (min (F y) n) : NNReal) : ℝ) ≤ n := by
        rw [Real.coe_toNNReal']; exact max_le (min_le_right _ _) (Nat.cast_nonneg n)
      rw [abs_le]; constructor <;> linarith [NNReal.coe_nonneg (Real.toNNReal (min (F x) n)),
        NNReal.coe_nonneg (Real.toNNReal (min (F y) n))])

/-- pointwise splitting: `F ≤ min(F,n) + F²/n` for `n ≥ 1`, `F ≥ 0`. -/
theorem ofReal_le_trunc_add (F : ℝ) (hF0 : 0 ≤ F) (n : ℕ) (hn : 1 ≤ n) :
    ENNReal.ofReal F ≤ ENNReal.ofReal (min F n) + ENNReal.ofReal (F ^ 2) * ENNReal.ofReal (1 / (n : ℝ)) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← ENNReal.ofReal_mul (sq_nonneg F), ← ENNReal.ofReal_add (le_min hF0 hnpos.le) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  by_cases h : F ≤ n
  · rw [min_eq_left h]; have : 0 ≤ F ^ 2 * (1 / (n : ℝ)) := by positivity
    linarith
  · push_neg at h
    rw [min_eq_right h.le]
    have : F ≤ F ^ 2 * (1 / (n : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ hnpos]; nlinarith
    linarith

/-- **uniform-integrability convergence (stage 3 core)**: under weak convergence, a continuous nonnegative `F` with a
uniform second-moment bound has convergent, finite expectations. -/
theorem tendsto_lintegral_of_sq_bound (νk : ℕ → ProbabilityMeasure Ω) (ν : ProbabilityMeasure Ω)
    (hconv : Tendsto νk atTop (𝓝 ν)) (F : Ω → ℝ) (hF : Continuous F) (hF0 : ∀ z, 0 ≤ F z) (M : ℝ)
    (hk : ∀ k, ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(νk k : Measure Ω) ≤ ENNReal.ofReal M) :
    Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (F z) ∂(νk k : Measure Ω)) atTop
        (𝓝 (∫⁻ z, ENNReal.ofReal (F z) ∂(ν : Measure Ω))) ∧
      ∫⁻ z, ENNReal.ofReal (F z) ∂(ν : Measure Ω) < ⊤ := by
  have hopen : ∀ G, IsOpen G → (ν : Measure Ω) G ≤ atTop.liminf (fun k => (νk k : Measure Ω) G) :=
    fun G hG => ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hG
  -- second moment under ν
  have hν2 : ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(ν : Measure Ω) ≤ ENNReal.ofReal M := by
    refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure (hF.pow 2)
      (fun z => sq_nonneg (F z)) hopen).trans ?_
    calc atTop.liminf (fun k => ∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂(νk k : Measure Ω))
        ≤ atTop.liminf (fun _ : ℕ => ENNReal.ofReal M) := liminf_le_liminf (Eventually.of_forall hk)
      _ = ENNReal.ofReal M := liminf_const _
  -- truncated convergence
  have htr : ∀ n : ℕ, Tendsto (fun k => ∫⁻ z, ENNReal.ofReal (min (F z) n) ∂(νk k : Measure Ω)) atTop
      (𝓝 (∫⁻ z, ENNReal.ofReal (min (F z) n) ∂(ν : Measure Ω))) := fun n =>
    (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.1 hconv) (truncBCF F hF n)
  -- splitting for any probability measure with a second-moment bound
  have hsplit : ∀ (m : Measure Ω) (n : ℕ), 1 ≤ n →
      ∫⁻ z, ENNReal.ofReal (F z) ∂m ≤ ∫⁻ z, ENNReal.ofReal (min (F z) n) ∂m +
        (∫⁻ z, ENNReal.ofReal (F z ^ 2) ∂m) * ENNReal.ofReal (1 / (n : ℝ)) := by
    intro m n hn
    calc ∫⁻ z, ENNReal.ofReal (F z) ∂m
        ≤ ∫⁻ z, (ENNReal.ofReal (min (F z) n) + ENNReal.ofReal (F z ^ 2) * ENNReal.ofReal (1 / (n : ℝ))) ∂m :=
          lintegral_mono (fun z => ofReal_le_trunc_add (F z) (hF0 z) n hn)
      _ = _ := by
          have hm1 : Measurable (fun z => ENNReal.ofReal (min (F z) (n : ℝ))) :=
            ENNReal.measurable_ofReal.comp (hF.min continuous_const).measurable
          have hm2 : Measurable (fun z => ENNReal.ofReal (F z ^ 2)) :=
            ENNReal.measurable_ofReal.comp (hF.pow 2).measurable
          rw [lintegral_add_left hm1, lintegral_mul_const _ hm2]
  have hfin : ∫⁻ z, ENNReal.ofReal (F z) ∂(ν : Measure Ω) < ⊤ := by
    refine lt_of_le_of_lt (hsplit _ 1 le_rfl) ?_
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · calc ∫⁻ z, ENNReal.ofReal (min (F z) ((1 : ℕ) : ℝ)) ∂(ν : Measure Ω)
          ≤ ∫⁻ _z, ENNReal.ofReal 1 ∂(ν : Measure Ω) :=
            lintegral_mono (fun z => ENNReal.ofReal_le_ofReal (by simp))
        _ < ⊤ := by simp
    · exact ENNReal.mul_lt_top (lt_of_le_of_lt hν2 ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
  refine ⟨tendsto_of_le_liminf_of_limsup_le ?_ ?_, hfin⟩
  · exact lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hF hF0 hopen
  · refine ENNReal.le_of_forall_pos_le_add (fun ε hε _ => ?_)
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (M / (ε : ℝ)))
    have hn1 : 1 ≤ n := by exact_mod_cast (le_max_left _ _).trans hn.le
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hcM : ENNReal.ofReal M * ENNReal.ofReal (1 / (n : ℝ)) ≤ (ε : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_mul' (by positivity), ← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      have h2 : M / (ε : ℝ) < n := (le_max_right _ _).trans_lt hn
      rw [div_lt_iff₀ (by exact_mod_cast hε)] at h2
      rw [mul_one_div, div_le_iff₀ hnpos]; linarith
    calc atTop.limsup (fun k => ∫⁻ z, ENNReal.ofReal (F z) ∂(νk k : Measure Ω))
        ≤ atTop.limsup (fun k => ∫⁻ z, ENNReal.ofReal (min (F z) n) ∂(νk k : Measure Ω) + (ε : ℝ≥0∞)) := by
          refine limsup_le_limsup (Eventually.of_forall (fun k => ?_))
          refine (hsplit _ n hn1).trans (add_le_add le_rfl ?_)
          exact (mul_le_mul' (hk k) le_rfl).trans hcM
      _ = ∫⁻ z, ENNReal.ofReal (min (F z) n) ∂(ν : Measure Ω) + (ε : ℝ≥0∞) :=
          ((htr n).add tendsto_const_nhds).limsup_eq
      _ ≤ ∫⁻ z, ENNReal.ofReal (F z) ∂(ν : Measure Ω) + (ε : ℝ≥0∞) := by
          gcongr with z
          exact min_le_left _ _

end UI

end NlsGge.InfiniteVolume.Moments.MO03Cond

#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.lintegral_gD_const
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.chargeMeanExt_eq
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.weight_mul_mean_le
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.tsum_tail_rpow_le
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.tail_bound_mu
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.clause12_mu
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.clause12_mu_is_conjunct
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.clause5i_mu
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.clause5i_is_conjunct
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.continuous_density_local
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.tail_bound_nu
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.Clause4Prop
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.MO03_of_MO01_clause4
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.deriv_moment_le
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.eval_abs_le
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.density_le_jet
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.density_sq_le
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.density_sq_moment
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.tendsto_lintegral_of_sq_bound

/-! ===== MO-03 round 6, stages 3–4 (author mo03-cond, 2026-11-20): per-grade expectation convergence by uniform
integrability (second moments from stage 2b), constancy in `x` of the limit mean, Tannery over grades, and the
unconditional-in-clause-(4) assembly `MO03_of_MO01`. AUTHOR artifact; independent review required. -/

namespace NlsGge.InfiniteVolume.Moments.MO03Cond
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO01Probe

theorem measurable_rho_joint (i : ℕ) :
    Measurable (fun q : SmoothLocal × ℝ => ENNReal.ofReal (density i q.1.toFun q.2)) := by
  have he : (fun q : SmoothLocal × ℝ => ENNReal.ofReal (density i q.1.toFun q.2)) =
      fun q => ENNReal.ofReal (rhohat i (q.1, q.2)) := by
    funext q; exact congrArg ENNReal.ofReal (rhohat_eq q.1 i q.2).symm
  rw [he]
  exact ENNReal.measurable_ofReal.comp ((measurable_rhohat i).comp (measurable_fst.prodMk measurable_snd))

theorem continuous_rho_at (i : ℕ) (x : ℝ) : Continuous (fun u : SmoothLocal => density i u.toFun x) := by
  have hc : Continuous (fun u : SmoothLocal => ((u, x) : SmoothLocal × ℝ)) :=
    continuous_id.prodMk (continuous_const : Continuous fun _ : SmoothLocal => x)
  have h := (continuous_density_local i).comp hc
  simpa only [Function.comp_def] using h

theorem measurable_rho_x (i : ℕ) (u : SmoothLocal) :
    Measurable (fun x : ℝ => ENNReal.ofReal (density i u.toFun x)) := by
  have hc : Measurable (fun x : ℝ => ((u, x) : SmoothLocal × ℝ)) :=
    (measurable_const : Measurable fun _ : ℝ => u).prodMk measurable_id
  have h := (measurable_rho_joint i).comp hc
  simpa only [Function.comp_def, id_eq] using h

theorem measurable_rho_u (i : ℕ) (x : ℝ) :
    Measurable (fun u : SmoothLocal => ENNReal.ofReal (density i u.toFun x)) := by
  have hc : Measurable (fun u : SmoothLocal => ((u, x) : SmoothLocal × ℝ)) :=
    measurable_id.prodMk (measurable_const : Measurable fun _ : SmoothLocal => x)
  have h := (measurable_rho_joint i).comp hc
  simpa only [Function.comp_def, id_eq] using h

/-- Tonelli for a nonnegative grade series on a window. -/
theorem lint_series (m : Measure SmoothLocal) [SFinite m] (α : ℕ → ℝ≥0∞) (ι : ℕ → ℕ) (s t : ℝ) :
    ∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x)) ∂m =
      ∑' j, α j * ∫⁻ x in Set.Icc s t, ∫⁻ u, ENNReal.ofReal (density (ι j) u.toFun x) ∂m := by
  have hj : ∀ j : ℕ, Measurable (fun q : SmoothLocal × ℝ => α j * ENNReal.ofReal (density (ι j) q.1.toFun q.2)) :=
    fun j => measurable_const.mul (measurable_rho_joint (ι j))
  have hx : ∀ (j : ℕ) (u : SmoothLocal), Measurable (fun x : ℝ => α j * ENNReal.ofReal (density (ι j) u.toFun x)) :=
    fun j u => measurable_const.mul (measurable_rho_x (ι j) u)
  have hu : ∀ j : ℕ, Measurable (fun u : SmoothLocal =>
      ∫⁻ x in Set.Icc s t, α j * ENNReal.ofReal (density (ι j) u.toFun x)) := fun j => by
    have h := (hj j).lintegral_prod_right' (ν := volume.restrict (Set.Icc s t))
    simpa only using h
  have hxu : ∀ j : ℕ, Measurable (fun x : ℝ => ∫⁻ u, ENNReal.ofReal (density (ι j) u.toFun x) ∂m) := fun j => by
    have h := (measurable_rho_joint (ι j)).lintegral_prod_left' (μ := m)
    simpa only using h
  have h1 : ∀ u : SmoothLocal, ∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x) =
      ∑' j, ∫⁻ x in Set.Icc s t, α j * ENNReal.ofReal (density (ι j) u.toFun x) :=
    fun u => lintegral_tsum (fun j => (hx j u).aemeasurable)
  simp_rw [h1]
  rw [lintegral_tsum (fun j => (hu j).aemeasurable)]
  refine tsum_congr (fun j => ?_)
  rw [lintegral_lintegral_swap (f := fun (u : SmoothLocal) (x : ℝ) => α j * ENNReal.ofReal (density (ι j) u.toFun x))
    ((hj j).aemeasurable)]
  have h2 : ∀ x : ℝ, ∫⁻ u, α j * ENNReal.ofReal (density (ι j) u.toFun x) ∂m =
      α j * ∫⁻ u, ENNReal.ofReal (density (ι j) u.toFun x) ∂m :=
    fun x => lintegral_const_mul _ (measurable_rho_u (ι j) x)
  simp_rw [h2]
  exact lintegral_const_mul _ (hxu j)

theorem summable_shift_rpow (e : ℝ) (he : e < -1) (J : ℕ) :
    Summable (fun j : ℕ => (((j + J : ℕ) : ℝ) + 1) ^ e) := by
  have hg0 : Summable (fun n : ℕ => (n : ℝ) ^ e) := Real.summable_nat_rpow.mpr he
  refine ((summable_nat_add_iff (J + 1)).mpr hg0).congr (fun j => ?_)
  congr 1; push_cast; ring

/-- ENNReal Tannery with a real summable dominating sequence (via the real Tannery theorem). -/
theorem ennreal_tannery (f : ℕ → ℕ → ℝ≥0∞) (g : ℕ → ℝ≥0∞) (d : ℕ → ℝ) (hd0 : ∀ j, 0 ≤ d j) (hd : Summable d)
    (hf : ∀ j, Tendsto (fun k => f k j) atTop (𝓝 (g j))) (hb : ∀ k j, f k j ≤ ENNReal.ofReal (d j)) :
    Tendsto (fun k => ∑' j, f k j) atTop (𝓝 (∑' j, g j)) ∧ ∑' j, g j < ⊤ := by
  have hg : ∀ j, g j ≤ ENNReal.ofReal (d j) := fun j => le_of_tendsto' (hf j) (fun k => hb k j)
  have hfne : ∀ k j, f k j ≠ ⊤ := fun k j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hb k j)
  have hgne : ∀ j, g j ≠ ⊤ := fun j => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hg j)
  have hF : ∀ k, Summable (fun j => (f k j).toReal) := fun k =>
    Summable.of_nonneg_of_le (fun j => ENNReal.toReal_nonneg)
      (fun j => ENNReal.toReal_le_of_le_ofReal (hd0 j) (hb k j)) hd
  have hG : Summable (fun j => (g j).toReal) :=
    Summable.of_nonneg_of_le (fun j => ENNReal.toReal_nonneg)
      (fun j => ENNReal.toReal_le_of_le_ofReal (hd0 j) (hg j)) hd
  have hfe : ∀ k, ∑' j, f k j = ENNReal.ofReal (∑' j, (f k j).toReal) := fun k => by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => ENNReal.toReal_nonneg) (hF k)]
    exact tsum_congr (fun j => (ENNReal.ofReal_toReal (hfne k j)).symm)
  have hge : ∑' j, g j = ENNReal.ofReal (∑' j, (g j).toReal) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun j => ENNReal.toReal_nonneg) hG]
    exact tsum_congr (fun j => (ENNReal.ofReal_toReal (hgne j)).symm)
  refine ⟨?_, by rw [hge]; exact ENNReal.ofReal_lt_top⟩
  simp_rw [hfe]
  rw [hge]
  refine ENNReal.tendsto_ofReal ?_
  refine tendsto_tsum_of_dominated_convergence (f := fun k j => (f k j).toReal) (bound := d) hd
    (fun j => (ENNReal.tendsto_toReal (hgne j)).comp (hf j)) (Eventually.of_forall (fun k j => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (hd0 j) (hb k j)

/-- the stage-2b second-moment bound as one finite extended constant. -/
noncomputable def Msq (p b CW : ℝ) (i : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Cρ i ^ 2 * ((Fintype.card (Fin (i + 1) × Bool) : ℝ) + 1) ^ (2 * Dρ i + 1)) *
    (1 + ∑ v : Fin (i + 1) × Bool, ENNReal.ofReal (Bk p b CW (Dρ i) v.1))

theorem Msq_ne_top (p b CW : ℝ) (i : ℕ) : Msq p b CW i ≠ ⊤ := by
  unfold Msq
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 (fun _ _ => ENNReal.ofReal_ne_top)⟩)

/-- the pushed-forward mean of `ρ_{2i}(·;x)` is the (x-independent) periodic mean at `0`. -/
theorem nuk_mean (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (μ : Measure (SmoothPeriodic L))
    (h : IsFourierCanonicalLimit β L hL μ) (νk : Measure SmoothLocal)
    (hν : νk = μ.map (fun u : SmoothPeriodic L => u.val)) (i : ℕ) (x : ℝ) :
    ∫⁻ u, ENNReal.ofReal (density i u.toFun x) ∂νk = ∫⁻ u, gD i 0 u ∂μ := by
  have hm : Measurable (fun u : SmoothLocal => ENNReal.ofReal (density i u.toFun x)) := measurable_rho_u i x
  rw [hν, lintegral_map hm measurable_subtype_coe]
  exact lintegral_gD_const β L hL μ h i x

theorem nuk_sq (p b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (μ : Measure (SmoothPeriodic L)) (h : IsFourierCanonicalLimit β L hL μ)
    (hMO : ∀ j : ℕ, chargeMeanExt j L μ < ⊤ ∧
      factorialWeight p b j / L * (chargeMeanExt j L μ).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (νk : Measure SmoothLocal) (hν : νk = μ.map (fun u : SmoothPeriodic L => u.val)) (i : ℕ) (x : ℝ) :
    ∫⁻ u, ENNReal.ofReal (density i u.toFun x ^ 2) ∂νk ≤ Msq p b CW i := by
  have hm : Measurable (fun u : SmoothLocal => ENNReal.ofReal (density i u.toFun x ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((continuous_rho_at i x).pow 2).measurable
  rw [hν, lintegral_map hm measurable_subtype_coe]
  exact density_sq_moment p b CW hb β L hL μ h hMO i x

/-- **stage 3**: per-grade, per-point expectation convergence under the weak limit. -/
theorem mean_tendsto (p b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (μ : ∀ k, Measure (SmoothPeriodic (L k)))
    (hμ : ∀ k, IsFourierCanonicalLimit β (L k) (hL k) (μ k))
    (hMO : ∀ k j, chargeMeanExt j (L k) (μ k) < ⊤ ∧
      factorialWeight p b j / L k * (chargeMeanExt j (L k) (μ k)).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (νk : ℕ → ProbabilityMeasure SmoothLocal)
    (hν : ∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val))
    (ν : ProbabilityMeasure SmoothLocal) (hconv : Tendsto νk atTop (𝓝 ν)) (i : ℕ) (x : ℝ) :
    Tendsto (fun k => ∫⁻ u, gD i 0 u ∂(μ k)) atTop
      (𝓝 (∫⁻ u, ENNReal.ofReal (density i u.toFun x) ∂(ν : Measure SmoothLocal))) := by
  have hUI := tendsto_lintegral_of_sq_bound νk ν hconv (fun u => density i u.toFun x) (continuous_rho_at i x)
    (fun u => density_nonneg i _ x) (Msq p b CW i).toReal (fun k => by
      rw [ENNReal.ofReal_toReal (Msq_ne_top p b CW i)]
      exact nuk_sq p b CW hb β (L k) (hL k) (μ k) (hμ k) (hMO k) _ (hν k) i x)
  exact hUI.1.congr (fun k => nuk_mean β (L k) (hL k) (μ k) (hμ k) _ (hν k) i x)

/-- **stage 4 (generic)**: expectation convergence and finiteness for a dominated nonnegative grade series. -/
theorem series_conv (p b CW : ℝ) (hb : 0 < b) (β : ℕ → ℝ)
    (L : ℕ → ℝ) (hL : ∀ k, 0 < L k) (μ : ∀ k, Measure (SmoothPeriodic (L k)))
    (hμ : ∀ k, IsFourierCanonicalLimit β (L k) (hL k) (μ k))
    (hMO : ∀ k j, chargeMeanExt j (L k) (μ k) < ⊤ ∧
      factorialWeight p b j / L k * (chargeMeanExt j (L k) (μ k)).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1))
    (νk : ℕ → ProbabilityMeasure SmoothLocal)
    (hν : ∀ k, (νk k : Measure SmoothLocal) = (μ k).map (fun u : SmoothPeriodic (L k) => u.val))
    (ν : ProbabilityMeasure SmoothLocal) (hconv : Tendsto νk atTop (𝓝 ν))
    (α : ℕ → ℝ≥0∞) (ι : ℕ → ℕ) (c : ℕ → ℝ) (hc0 : ∀ j, 0 ≤ c j) (hc : Summable c)
    (hαc : ∀ k j, α j * ∫⁻ u, gD (ι j) 0 u ∂(μ k) ≤ ENNReal.ofReal (c j)) (hα : ∀ j, α j ≠ ⊤)
    (s t : ℝ) (hst : s ≤ t) :
    (∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x))
        ∂(ν : Measure SmoothLocal)) < ⊤ ∧
      Tendsto (fun k => ∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x))
          ∂(νk k : Measure SmoothLocal)) atTop
        (𝓝 (∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x))
          ∂(ν : Measure SmoothLocal))) := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ≥0∞,
      A = fun i => ∫⁻ u, ENNReal.ofReal (density i u.toFun 0) ∂(ν : Measure SmoothLocal) := ⟨_, rfl⟩
  have hT : ∀ i, Tendsto (fun k => ∫⁻ u, gD i 0 u ∂(μ k)) atTop (𝓝 (A i)) := fun i => by
    rw [hA]; exact mean_tendsto p b CW hb β L hL μ hμ hMO νk hν ν hconv i 0
  have hconst : ∀ (i : ℕ) (x : ℝ), ∫⁻ u, ENNReal.ofReal (density i u.toFun x) ∂(ν : Measure SmoothLocal) = A i :=
    fun i x => tendsto_nhds_unique (mean_tendsto p b CW hb β L hL μ hμ hMO νk hν ν hconv i x) (hT i)
  have hνser : ∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x))
      ∂(ν : Measure SmoothLocal) = ∑' j, α j * (ENNReal.ofReal (t - s) * A (ι j)) := by
    rw [lint_series]
    refine tsum_congr (fun j => ?_)
    simp_rw [hconst]
    rw [setLIntegral_const, Real.volume_Icc]
    ring
  have hkser : ∀ k, ∫⁻ u, (∫⁻ x in Set.Icc s t, ∑' j, α j * ENNReal.ofReal (density (ι j) u.toFun x))
      ∂(νk k : Measure SmoothLocal) =
        ∑' j, α j * (ENNReal.ofReal (t - s) * ∫⁻ u, gD (ι j) 0 u ∂(μ k)) := by
    intro k
    rw [lint_series]
    refine tsum_congr (fun j => ?_)
    simp_rw [nuk_mean β (L k) (hL k) (μ k) (hμ k) _ (hν k) (ι j)]
    rw [setLIntegral_const, Real.volume_Icc]
    ring
  have hbd : ∀ k j, α j * (ENNReal.ofReal (t - s) * ∫⁻ u, gD (ι j) 0 u ∂(μ k)) ≤
      ENNReal.ofReal ((t - s) * c j) := by
    intro k j
    rw [ENNReal.ofReal_mul (sub_nonneg.2 hst), mul_left_comm]
    exact mul_le_mul' le_rfl (hαc k j)
  have hTan := ennreal_tannery (fun k j => α j * (ENNReal.ofReal (t - s) * ∫⁻ u, gD (ι j) 0 u ∂(μ k)))
    (fun j => α j * (ENNReal.ofReal (t - s) * A (ι j))) (fun j => (t - s) * c j)
    (fun j => mul_nonneg (sub_nonneg.2 hst) (hc0 j)) (hc.mul_left _)
    (fun j => ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul (hT (ι j)) (Or.inr ENNReal.ofReal_ne_top))
      (Or.inr (hα j)))
    hbd
  rw [hνser]
  refine ⟨hTan.2, ?_⟩
  simp_rw [hkser]
  exact hTan.1

open NlsGge.Signed.Periodic.CP7MO03Probe in
/-- **MO-03 clause (4) from MO01Statement** (no further antecedent). -/
theorem clause4_of_MO01 (hMO1 : MO01Statement) : Clause4Prop := by
  intro p b hp hb β hβ a ha L hL _hLt μ hμ νk hν ν hconv s t hst J
  obtain ⟨CW, hCW, hMO⟩ := hMO1.1 p b hp hb β hβ
  unfold IsAdmissible IsAdmissibleWith at hβ
  obtain ⟨B, κ, R, hB, -, -, hβB, -⟩ := hβ
  have hL0 : ∀ k, 0 < L k := fun k => lt_of_lt_of_le one_pos (hL k)
  have hMOk : ∀ k j, chargeMeanExt j (L k) (μ k) < ⊤ ∧
      factorialWeight p b j / L k * (chargeMeanExt j (L k) (μ k)).toReal ≤ CW * ((j : ℝ) + 1) ^ (p / 2 - 1) :=
    fun k j => hMO j (L k) (hL k) (μ k) (hμ k)
  have he : p / 2 - 1 - a < -1 := by linarith
  have hE := series_conv p b CW hb β L hL0 μ hμ hMOk νk hν ν hconv (weight p a b) (fun j => j)
    (fun j => CW * ((j : ℝ) + 1) ^ (p / 2 - 1 - a)) (fun j => by positivity)
    (by simpa using (summable_shift_rpow _ he 0).mul_left CW)
    (fun k j => weight_mul_mean_le p a b CW hb β (L k) (hL0 k) (μ k) (hμ k) j (hMOk k j))
    (fun j => ENNReal.ofReal_ne_top) s t hst
  have hAb := series_conv p b CW hb β L hL0 μ hμ hMOk νk hν ν hconv
    (fun j => ENNReal.ofReal (|β (j + J)| / (((j + J : ℕ) : ℝ) + 1) ^ a)) (fun j => j + J)
    (fun j => B * (CW * (((j + J : ℕ) : ℝ) + 1) ^ (p / 2 - 1 - a))) (fun j => by positivity)
    (((summable_shift_rpow _ he J).mul_left CW).mul_left B)
    (fun k j => by
      have h1 : ENNReal.ofReal (|β (j + J)| / (((j + J : ℕ) : ℝ) + 1) ^ a) ≤
          ENNReal.ofReal B * weight p a b (j + J) := by
        rw [weight_eq, ← ENNReal.ofReal_mul hB.le]
        apply ENNReal.ofReal_le_ofReal
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (hβB (j + J)) (by positivity)
      calc ENNReal.ofReal (|β (j + J)| / (((j + J : ℕ) : ℝ) + 1) ^ a) * ∫⁻ u, gD (j + J) 0 u ∂(μ k)
          ≤ (ENNReal.ofReal B * weight p a b (j + J)) * ∫⁻ u, gD (j + J) 0 u ∂(μ k) := mul_le_mul' h1 le_rfl
        _ = ENNReal.ofReal B * (weight p a b (j + J) * ∫⁻ u, gD (j + J) 0 u ∂(μ k)) := mul_assoc _ _ _
        _ ≤ ENNReal.ofReal B * ENNReal.ofReal (CW * (((j + J : ℕ) : ℝ) + 1) ^ (p / 2 - 1 - a)) :=
            mul_le_mul' le_rfl (weight_mul_mean_le p a b CW hb β (L k) (hL0 k) (μ k) (hμ k) (j + J) (hMOk k (j + J)))
        _ = ENNReal.ofReal (B * (CW * (((j + J : ℕ) : ℝ) + 1) ^ (p / 2 - 1 - a))) :=
            (ENNReal.ofReal_mul hB.le).symm)
    (fun j => ENNReal.ofReal_ne_top) s t hst
  exact ⟨hE.1, hE.2, hAb.1, hAb.2⟩

/-- **MO-03 (exact approved statement r2) conditional ONLY on MO01Statement** (no Clause4Prop antecedent). -/
theorem MO03_of_MO01 (hMO1 : MO01Statement) : MO03Statement :=
  MO03_of_MO01_clause4 hMO1 (clause4_of_MO01 hMO1)

end NlsGge.InfiniteVolume.Moments.MO03Cond

#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.lint_series
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.ennreal_tannery
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.mean_tendsto
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.series_conv
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.clause4_of_MO01
#print axioms NlsGge.InfiniteVolume.Moments.MO03Cond.MO03_of_MO01
