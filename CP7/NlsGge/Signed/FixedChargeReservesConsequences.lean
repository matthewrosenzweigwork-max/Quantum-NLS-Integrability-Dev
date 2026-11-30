import NlsGge.InfiniteVolume.Moments.ReferenceReservesCompact

/-!
# Explicit conditional consequences of the approved FP-11 statement

The definitions below are literal copies of the independently approved FP-11
packet (SHA-256 a75fa8d9f8c9a7333423e2d4a22a11ddea02a743ede7b0e83ffa8a6283a1e570).
The single hypothesis hFP11 is its COMPLETE approved statement, not an assumed
reserve estimate or a replacement canonical law. No theorem in this file is
FP-11 or MO-04. In particular the common reference law may depend on the chosen
higher index, and physical tilted-law identification remains separate.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open NlsGge.Hierarchy.Positive NlsGge.Signed
open scoped ENNReal

namespace NlsGge.Signed.Periodic.CP7FP11Probe

/-- All Fourier indices -N,...,N, including zero. -/
def modes (N : ℕ) : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
abbrev Coordinates (N : ℕ) := (modes N) → ℂ

/-- Literal Fourier synthesis on a typed finite coordinate plane. The zero extension
is source-defined, not an off-domain fallback for an inverse or a norm. -/
def fourierChart (L : ℝ) (hL : 0 < L) (N : ℕ) (z : Coordinates N) : SmoothPeriodic L :=
  smoothPartial L hL N (FiniteGap.extZeroFun (modes N) z)

def FourierEnergySummable (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) : Prop :=
  ∀ z : Coordinates N, Summable (fun j : ℕ =>
    β j * periodCharge j L (fourierChart L hL N z).val.toFun)

/-- No hierarchy cutoff; the convergence witness is required before real tsum. -/
def fourierEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (_hE : FourierEnergySummable β L hL N) (z : Coordinates N) : ℝ :=
  ∑' j : ℕ, β j * periodCharge j L (fourierChart L hL N z).val.toFun

def fourierPartition (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N) : ℝ≥0∞ :=
  ∫⁻ z : Coordinates N, ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))

/-- Only positive finite partitions may be inverted to define a canonical law. -/
def fourierLaw (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ)
    (hE : FourierEnergySummable β L hL N)
    (_hpos : 0 < fourierPartition β L hL N hE)
    (_hfin : fourierPartition β L hL N hE < ⊤) : Measure (SmoothPeriodic L) :=
  Measure.map (fourierChart L hL N)
    ((fourierPartition β L hL N hE)⁻¹ •
      (volume.withDensity fun z : Coordinates N =>
        ENNReal.ofReal (Real.exp (-fourierEnergy β L hL N hE z))))

end NlsGge.Signed.Periodic.CP7FP11Probe


namespace NlsGge.Signed.Periodic
open CP7FP11Probe NlsGge.InfiniteVolume.Moments.ReferenceReserves

variable (hFP11 : ∀
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ),
    let d : ℝ := η * factorialWeight p b k / 4
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      -- Canonical identification of μ, with no assumed convergence or arbitrary choice.
      (∀ m : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L m) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL m u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL m u) ∂μ))) ∧
      -- Nonnegative expectations remain extended-real until this finiteness conclusion.
      let w : SmoothPeriodic L → ℝ≥0∞ := fun u =>
        ENNReal.ofReal (Real.exp (d * periodCharge k L u.val.toFun))
      Measurable w ∧
      ((⨆ N : ℕ, ∫⁻ u, w u ∂νF N) +
        (⨆ Λ : Finset ℤ, ∫⁻ u, w u ∂νG Λ) + ∫⁻ u, w u ∂μ < ⊤))

include hFP11

/-- Conditional MO-04 fixed-period compact moment step, with the entire
approved FP-11 theorem as the only additional mathematical hypothesis.
The three reference families and their common-law characterization are outputs.
All tilts here are the actual normalized probability tilts of those laws. -/
theorem compact_tilt_moments_of_fp11
    (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ) (B η : ℝ)
    (hσ : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L)
    (m r : ℕ) (J : Fin r → ℕ)
    (K : Set ((Fin (m + 1) → ℝ) × (Fin r → ℝ))) (hK : IsCompact K) :
    ∃ (hEF : ∀ N : ℕ, FourierEnergySummable σ L hL N)
      (hPF : ∀ N : ℕ, 0 < fourierPartition σ L hL N (hEF N))
      (hFF : ∀ N : ℕ, fourierPartition σ L hL N (hEF N) < ⊤)
      (hEG : ∀ Λ : Finset ℤ, FiniteGap.FiniteGapEnergySummable σ L hL Λ)
      (hPG : ∀ Λ : Finset ℤ, 0 < FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ))
      (hFG : ∀ Λ : Finset ℤ, FiniteGap.finiteGapPartition σ L hL Λ (hEG Λ) < ⊤),
    let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
    let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
    ∃ μ : Measure (SmoothPeriodic L),
      IsProbabilityMeasure μ ∧
      (∀ N, IsProbabilityMeasure (νF N)) ∧
      (∀ Λ, IsProbabilityMeasure (νG Λ)) ∧
      (∀ s : ℕ, ∀ H : BoundedContinuousFunction (PeriodicSobolev L s) ℝ,
        Tendsto (fun N => ∫ u, H (physicalSobolevEmbedding L hL s u) ∂νF N)
          atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL s u) ∂μ)) ∧
        ∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, H (physicalSobolevEmbedding L hL s u) ∂νG (Λs j))
            atTop (𝓝 (∫ u, H (physicalSobolevEmbedding L hL s u) ∂μ))) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ a ∈ K, (∀ i, 0 ≤ a.2 i) →
        let F := fun u : SmoothPeriodic L =>
          -(∑ i : Fin (m + 1), a.1 i * periodCharge i.val L u.val.toFun)
        let A := fun u : SmoothPeriodic L =>
          ∑ i : Fin r, a.2 i * periodCharge (J i) L u.val.toFun
        (∀ ρ : Measure (SmoothPeriodic L),
          (ρ = μ ∨ (∃ N, ρ = νF N) ∨ (∃ Λ, ρ = νG Λ)) →
          Integrable F ρ ∧ Integrable (fun u => Real.exp (F u)) ρ ∧
          D⁻¹ ≤ ∫ u, Real.exp (F u) ∂ρ ∧
          IsProbabilityMeasure (ρ.tilted F) ∧
          Integrable (fun u => Real.exp (A u) ^ 2) (ρ.tilted F) ∧
          (∫ u, Real.exp (A u) ^ 2 ∂ρ.tilted F) ≤ D ∧
          Integrable (fun u => Real.exp (A u)) (ρ.tilted F) ∧
          (∫⁻ u, ENNReal.ofReal (Real.exp (A u)) ∂ρ.tilted F) ≤ ENNReal.ofReal D) ∧
        Tendsto (fun N => ∫ u, Real.exp (A u) ∂(νF N).tilted F) atTop
          (𝓝 (∫ u, Real.exp (A u) ∂μ.tilted F)) ∧
        (∀ Λs : ℕ → Finset ℤ, Monotone Λs → (∀ n : ℤ, ∃ j, n ∈ Λs j) →
          Tendsto (fun j => ∫ u, Real.exp (A u) ∂(νG (Λs j)).tilted F) atTop
            (𝓝 (∫ u, Real.exp (A u) ∂μ.tilted F))) := by
  classical
  let k := max m (Finset.univ.sup J) + 1
  have hmk : m < k := (le_max_left _ _).trans_lt (Nat.lt_succ_self _)
  have hJ : ∀ i, J i < k := fun i =>
    ((Finset.le_sup (f := J) (Finset.mem_univ i)).trans (le_max_right _ _)).trans_lt
      (Nat.lt_succ_self _)
  let ε : ℝ := η * factorialWeight p b k / 4
  have hε : 0 < ε := div_pos (mul_pos hσ.2.1 (factorialWeight_pos hb k)) (by norm_num)
  obtain ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak, hw, hres⟩ :=
    hFP11 p b hp hb σ B η hσ L hL k
  let νF := fun N => fourierLaw σ L hL N (hEF N) (hPF N) (hFF N)
  let νG := fun Λ => FiniteGap.finiteGapLaw σ L hL Λ (hEG Λ) (hPG Λ) (hFG Λ)
  let w : SmoothPeriodic L → ℝ := fun u => Real.exp (ε * periodCharge k L u.val.toFun)
  let T : ℝ≥0∞ := (⨆ N, ∫⁻ u, ENNReal.ofReal (w u) ∂νF N) +
    (⨆ Λ, ∫⁻ u, ENNReal.ofReal (w u) ∂νG Λ) + ∫⁻ u, ENNReal.ofReal (w u) ∂μ
  have hT : T < ⊤ := hres
  have hwm : Measurable w := Real.measurable_exp.comp
    (((FiniteGap.measurable_periodCharge_smoothLocal L k).comp
      measurable_subtype_coe).const_mul ε)
  have hbound : ∀ ρ : Measure (SmoothPeriodic L),
      (ρ = μ ∨ (∃ N, ρ = νF N) ∨ (∃ Λ, ρ = νG Λ)) →
      IsProbabilityMeasure ρ ∧ Integrable w ρ ∧ (∫ u, w u ∂ρ) ≤ T.toReal := by
    intro ρ hρ
    have hpρ : IsProbabilityMeasure ρ := by
      rcases hρ with rfl | ⟨N, rfl⟩ | ⟨Λ, rfl⟩
      · exact hμ
      · exact hνF N
      · exact hνG Λ
    have hle : (∫⁻ u, ENNReal.ofReal (w u) ∂ρ) ≤ T := by
      rcases hρ with rfl | ⟨N, rfl⟩ | ⟨Λ, rfl⟩
      · exact le_add_left le_rfl
      · exact (le_iSup (fun N => ∫⁻ u, ENNReal.ofReal (w u) ∂νF N) N).trans
          ((le_add_right le_rfl).trans (le_add_right le_rfl))
      · exact (le_iSup (fun Λ => ∫⁻ u, ENNReal.ofReal (w u) ∂νG Λ) Λ).trans
          ((le_add_left le_rfl).trans (le_add_right le_rfl))
    exact ⟨hpρ, integrable_of_lintegral_bound ρ w hwm
      (fun _ => Real.exp_nonneg _) T hT hle⟩
  obtain ⟨C, hC, habs⟩ := compact_tilted_square_bound m r J K hK k hmk hJ ε hε
  let R := Real.exp (C * L) * T.toReal
  let D := 1 + R + R ^ 2
  have hR : 0 ≤ R := mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨hEF, hPF, hFF, hEG, hPG, hFG, μ, hμ, hνF, hνG, hweak,
    D, hD, fun a ha ht => ?_⟩
  intro F A
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hρ
    obtain ⟨hpρ, hires, hle⟩ := hbound ρ hρ
    let := hpρ
    have h := habs L hL ρ hires a ha ht
    dsimp only at h
    let Rρ := Real.exp (C * L) * ∫ u, w u ∂ρ
    have hRρ : 0 < Rρ := h.2.2.1
    have hRle : Rρ ≤ R := mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    have hsq : Rρ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hRρ.le hRle 2
    have hRD : R ≤ D := by dsimp only [D]; nlinarith only [sq_nonneg R]
    have hsqD : R ^ 2 ≤ D := by dsimp only [D]; linarith only [hR]
    have hfirstD : 1 + R ^ 2 ≤ D := by dsimp only [D]; linarith only [hR]
    refine ⟨h.1, h.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.1.trans (hsq.trans hsqD), h.2.2.2.2.2.2.2.2.1, ?_⟩
    · exact (inv_le_inv₀ hD hRρ).mpr (hRle.trans hRD) |>.trans h.2.2.2.2.1
    · exact h.2.2.2.2.2.2.2.2.2.2.trans (ENNReal.ofReal_le_ofReal
        ((add_le_add (le_refl 1) hsq).trans hfirstD))
  · let := hμ
    let (N : ℕ) := hνF N
    have h := tendsto_physical_tilt_charge_moments_of_reserve L hL m r J a.1 a.2 ht
      k hmk hJ ε hε νF μ (fun H => (hweak k H).1)
      (fun N => (hbound (νF N) (Or.inr (Or.inl ⟨N, rfl⟩))).2.1)
      T.toReal ENNReal.toReal_nonneg
      (fun N => (hbound (νF N) (Or.inr (Or.inl ⟨N, rfl⟩))).2.2)
    exact h.2.2.2.2
  · intro Λs hmono hex
    let := hμ
    let (n : ℕ) := hνG (Λs n)
    have h := tendsto_physical_tilt_charge_moments_of_reserve L hL m r J a.1 a.2 ht
      k hmk hJ ε hε (fun n => νG (Λs n)) μ (fun H => (hweak k H).2 Λs hmono hex)
      (fun n => (hbound (νG (Λs n)) (Or.inr (Or.inr ⟨Λs n, rfl⟩))).2.1)
      T.toReal ENNReal.toReal_nonneg
      (fun n => (hbound (νG (Λs n)) (Or.inr (Or.inr ⟨Λs n, rfl⟩))).2.2)
    exact h.2.2.2.2

end NlsGge.Signed.Periodic
