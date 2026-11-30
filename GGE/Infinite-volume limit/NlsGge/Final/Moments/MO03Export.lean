import NlsGge.InfiniteVolume.Specification.SP05GrandAssembly
import NlsGge.Lane.MO03ProofData


/-!
d5038677); the proof is the existing term `MO03Cond.MO03_of_MO01 SP05Grand.mo01_lane_holds` of the frozen candidate. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology NlsGge.InfiniteVolume NlsGge.Hierarchy.Positive NlsGge.Signed NlsGge.Signed.Periodic
open NlsGge.InfiniteVolume.PositiveEnergy
open scoped ENNReal

namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic.CP7FP01Probe NlsGge.Signed.Periodic.CP7MO03Probe

/-- Formal statement. -/
theorem damped_energy_tails :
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
                ENNReal.ofReal (C * (t - s) * (K + 1) ^ (p / 2 - a)))) :=
  NlsGge.InfiniteVolume.Moments.MO03Cond.MO03_of_MO01 NlsGge.Specification.SP05Grand.mo01_lane_holds

end NlsGge.InfiniteVolume.Moments
