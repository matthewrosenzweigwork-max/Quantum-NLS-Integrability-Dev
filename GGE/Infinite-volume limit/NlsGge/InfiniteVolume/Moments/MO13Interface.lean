import NlsGge.Signed.FiniteGapChart
import NlsGge.Signed.IdentificationDefinitions
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
The probe-local definitions are copied verbatim into the SAME namespace as the probe; nothing is added to or removed from the statement. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7MO13Probe

def modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
abbrev Coordinates (N : ℕ) := (modes N) → ℂ

def fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Coordinates N) : SmoothPeriodic L :=
  smoothPartial L hL N (FiniteGap.extZeroFun (modes N) z)

def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) : Prop :=
  ∀ z : Coordinates N, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierChart L hL N z).val.toFun)

/-- Full charge series; the convergence domain precedes the real tsum. -/
def fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hE : FourierEnergySummable β L hL N) (z : Coordinates N) : ℝ :=
  ∑' j : ℕ, β j * periodCharge j L (fourierChart L hL N z).val.toFun

def fourierPartition (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) : ℝ≥0∞ :=
  ∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))

def fourierLaw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (_hpos : 0 < fourierPartition β L hL N hE)
    (_hfin : fourierPartition β L hL N hE < ⊤) : Measure (SmoothPeriodic L) :=
  Measure.map (fourierChart L hL N)
    ((fourierPartition β L hL N hE)⁻¹ •
      (volume.withDensity fun z : Coordinates N =>
        ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))))

/-- Bare proper-complex Gaussian integral, one factor pi/S per coordinate. -/
def freePartition (τ : ℕ → ℝ) (_hτ : ∀ r : ℝ, 0 < evenSeries τ r)
    (L : ℝ) (_hL : 0 < L) (Λ : Finset ℤ) : ℝ :=
  ∏ n ∈ Λ, Real.pi / evenSeries τ (physicalFrequency L n)

def coefficients (σ : ℕ → ℝ) (P : ℕ →₀ ℝ) : ℕ → ℝ := fun j => σ j + P j

def finiteCoefficients (m : ℕ) (a : Fin (m + 1) → ℝ) : ℕ →₀ ℝ :=
  ∑ i : Fin (m + 1), Finsupp.single i.val (a i)

/-- Exact sign: F = -sum P_i Q_{2i,L}; charges include every nonlinear grade. -/
def tilt (P : ℕ →₀ ℝ) (L : ℝ) (u : SmoothPeriodic L) : ℝ :=
  -(∑ j ∈ P.support, P j * periodCharge j L u.val.toFun)

end NlsGge.Signed.Periodic.CP7MO13Probe

namespace NlsGge.InfiniteVolume.Moments
open NlsGge.Signed.Periodic NlsGge.Signed.Periodic.CP7MO13Probe

/-- `thm:MO-13` (`all_index_reference_reserves`) as a `Prop`; not proved here. -/
def MO13Statement : Prop :=
  ∀ (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η),
    let d : ℕ → ℝ := fun j => η * factorialWeight p b j / 4
    let lower : ℕ → (ℕ →₀ ℝ) := fun j => Finsupp.single j (-d j)
    let σj : ℕ → ℕ → ℝ := fun j => coefficients σ (lower j)
    -- Same b, uniform upper bound and 3η/4 margin, including j=0.
    ∃ (B' : ℝ) (hSj : ∀ j : ℕ, IsConvexReferenceWith p b (σj j) B' (3 * η / 4)),
    let hS : ∀ r : ℝ, 0 < evenSeries σ r :=
      IsConvexReference.evenSeries_pos (by linarith) ⟨B, η, hσ⟩
    let hSsub : ∀ j : ℕ, ∀ r : ℝ, 0 < evenSeries (σj j) r :=
      fun j => IsConvexReference.evenSeries_pos (by linarith) ⟨B', 3 * η / 4, hSj j⟩
    ∃ (hEF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        FourierEnergySummable (coefficients σ P) L hL N)
      (hPF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        0 < fourierPartition (coefficients σ P) L hL N (hEF L hL P N))
      (hFF : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ),
        fourierPartition (coefficients σ P) L hL N (hEF L hL P N) < ⊤)
      (hEG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.FiniteGapEnergySummable (coefficients σ P) L hL Λ)
      (hPG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        0 < FiniteGap.finiteGapPartition (coefficients σ P) L hL Λ (hEG L hL P Λ))
      (hFG : ∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ),
        FiniteGap.finiteGapPartition (coefficients σ P) L hL Λ (hEG L hL P Λ) < ⊤),
    let νF := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (N : ℕ) =>
      fourierLaw (coefficients σ P) L hL N (hEF L hL P N) (hPF L hL P N) (hFF L hL P N)
    let νG := fun (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ) (Λ : Finset ℤ) =>
      FiniteGap.finiteGapLaw (coefficients σ P) L hL Λ
        (hEG L hL P Λ) (hPG L hL P Λ) (hFG L hL P Λ)
    ∃ (μ : ∀ (L : ℝ), 0 < L → (ℕ →₀ ℝ) → Measure (SmoothPeriodic L))
      (Z : ∀ (L : ℝ), 0 < L → (ℕ →₀ ℝ) → ℝ)
      (Zsub : ∀ (L : ℝ), 0 < L → ℕ → ℝ),
      -- Z(P) always uses the SAME S-Gaussian. Zsub(j) uses its OWN S_j-Gaussian.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        IsProbabilityMeasure (μ L hL P) ∧ 0 < Z L hL P ∧
        (∀ N, IsProbabilityMeasure (νF L hL P N)) ∧
        (∀ Λ, IsProbabilityMeasure (νG L hL P Λ)) ∧
        Tendsto (fun N => (fourierPartition (coefficients σ P) L hL N (hEF L hL P N)).toReal /
          freePartition σ hS L hL (modes N)) atTop (𝓝 (Z L hL P)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => (FiniteGap.finiteGapPartition (coefficients σ P) L hL (Λs k)
            (hEG L hL P (Λs k))).toReal / freePartition σ hS L hL (Λs k))
            atTop (𝓝 (Z L hL P))) ∧
        (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
          Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF L hL P N)
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)) ∧
          ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
            Tendsto (fun k => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG L hL P (Λs k))
              atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ L hL P)))) ∧
      (∀ (L : ℝ) (hL : 0 < L) (j : ℕ),
        0 < Zsub L hL j ∧ Zsub L hL j ≤ 1 ∧
        Tendsto (fun N => (fourierPartition (σj j) L hL N (hEF L hL (lower j) N)).toReal /
          freePartition (σj j) (hSsub j) L hL (modes N)) atTop (𝓝 (Zsub L hL j)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ k, n ∈ Λs k) →
          Tendsto (fun k => (FiniteGap.finiteGapPartition (σj j) L hL (Λs k)
            (hEG L hL (lower j) (Λs k))).toReal /
            freePartition (σj j) (hSsub j) L hL (Λs k)) atTop (𝓝 (Zsub L hL j)))) ∧
      -- Exact full physical tilts of the SAME cutoff-removed reference law.
      (∀ (L : ℝ) (hL : 0 < L) (P : ℕ →₀ ℝ),
        let F := tilt P L
        let M : ℝ := ∫ u, Real.exp (F u) ∂μ L hL 0
        Measurable F ∧ Integrable (fun u => Real.exp (F u)) (μ L hL 0) ∧ 0 < M ∧
        μ L hL P = (ENNReal.ofReal M)⁻¹ •
          (μ L hL 0).withDensity (fun u => ENNReal.ofReal (Real.exp (F u))) ∧
        Z L hL P = Z L hL 0 * M) ∧
      -- Convex-reference normalizers only: extensive lower bound and upper bound one.
      (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
        Real.exp (-(C0 * L)) ≤ Z L hL 0 ∧ Z L hL 0 ≤ 1) ∧
      -- C is chosen before BOTH j and L. Log summability precedes the product value.
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (L : ℝ) (hL : 0 < L), 1 ≤ L →
        let q := fun n : ℤ => evenSeries σ (physicalFrequency L n) /
          evenSeries (σj j) (physicalFrequency L n)
        let w := fun u : SmoothPeriodic L => Real.exp (d j * periodCharge j L u.val.toFun)
        (∀ n, 0 ≤ Real.log (q n)) ∧ Summable (fun n : ℤ => Real.log (q n)) ∧
        HasProd q (Real.exp (∑' n : ℤ, Real.log (q n))) ∧
        (∑' n : ℤ, Real.log (q n)) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1) ∧
        Measurable w ∧ Integrable w (μ L hL 0) ∧
        (∫⁻ u, ENNReal.ofReal (w u) ∂μ L hL 0) < ⊤ ∧ 0 < ∫ u, w u ∂μ L hL 0 ∧
        (∫ u, w u ∂μ L hL 0) = (Zsub L hL j / Z L hL 0) *
          Real.exp (∑' n : ℤ, Real.log (q n)) ∧
        Real.log (∫ u, w u ∂μ L hL 0) ≤ C * L * ((j : ℝ) + 1) ^ (p / 2 - 1)) ∧
      -- D and CP are shared over each compact set of a FIXED finite coefficient support.
      (∀ (m : ℕ) (K : Set (Fin (m + 1) → ℝ)), IsCompact K →
        ∃ D CP : ℝ, 0 ≤ D ∧ 0 ≤ CP ∧
          ∀ a ∈ K, ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
            let P := finiteCoefficients m a
            let F := tilt P L
            let M : ℝ := ∫ u, Real.exp (F u) ∂μ L hL 0
            Integrable (fun u => Real.exp (2 * |F u|)) (μ L hL 0) ∧
            0 < ∫ u, Real.exp (2 * |F u|) ∂μ L hL 0 ∧
            Real.log (∫ u, Real.exp (2 * |F u|) ∂μ L hL 0) ≤ D * L ∧
            Real.exp (-(D * L / 2)) ≤ M ∧ M ≤ Real.exp (D * L / 2) ∧
            Integrable (fun u => Real.exp (|F u|)) (μ L hL P) ∧
            (∫ u, Real.exp (|F u|) ∂μ L hL P) ≤ Real.exp (3 * D * L / 2) ∧
            Integrable F (μ L hL P) ∧ Integrable (fun u => |F u|) (μ L hL P) ∧
            (μ L hL P) ≪ (μ L hL 0) ∧
            Integrable (llr (μ L hL P) (μ L hL 0)) (μ L hL P) ∧
            (∀ᵐ u ∂μ L hL P, llr (μ L hL P) (μ L hL 0) u = F u - Real.log M) ∧
            InformationTheory.klDiv (μ L hL P) (μ L hL 0) < ⊤ ∧
            (InformationTheory.klDiv (μ L hL P) (μ L hL 0)).toReal =
              (∫ u, F u ∂μ L hL P) - Real.log M ∧
            0 ≤ (∫ u, F u ∂μ L hL P) - Real.log M ∧
            (∫ u, F u ∂μ L hL P) - Real.log M ≤ 2 * D * L ∧
            Real.exp (-(CP * L)) ≤ Z L hL P ∧ Z L hL P ≤ Real.exp (CP * L))

end NlsGge.InfiniteVolume.Moments
end

