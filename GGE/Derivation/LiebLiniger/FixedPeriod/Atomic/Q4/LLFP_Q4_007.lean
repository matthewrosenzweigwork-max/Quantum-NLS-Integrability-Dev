import LiebLiniger.FixedPeriod.Atomic.Q4.LLFP_Q4_007Sum

/-! LLFP-Q4-007: the Wick expectation of the Poisson-bracket series `{τ_ζ,b}` converges along the
Wigner subsequence to `∫ {τ_ζ,b} dν`, for every finite-mode polynomial `b`.

Source: frozen TeX Proposition `fld:prop:stationarity`, equation `fld:eq:stationarity` and the first
paragraph of its proof (lines 1130-1140): "Each of its kernels is compact, and the estimate in that
lemma [Lemma `fld:lem:commutator`] uniformly controls its tail on the quantum sectors and on the
classical mass ball. Applying (`fld:eq:compactWick`) to finitely many terms and then summing ..."

Route (as in the source): for each transfer degree `r` the Poisson kernel `K_r` (first contraction of
the transfer coefficient with `B`) is compact (Q2-027 / `q4001FirstPoissonKernel_isCompact`); Q2-018
gives `⟨ψ_{φ(l)}, Wick_{ε_{φ(l)}}(K_r) ψ_{φ(l)}⟩ → ∫ b_{K_r} dν` for the SAME `φ, ν`; Q4-004 supplies
one summable majorant `m` for the quantum sector blocks (uniformly in `ε ≤ 1`, `ε n ≤ M + 1`) and for
the classical symbols on the mass ball, so the termwise limits sum (Tannery) and the classical sum is
exchanged with `∫ ·dν` (the cutoff `r ≤ R` is removed by the uniform summable tail, equivalent to the
source's `ε/3` argument).

Objects: the finite-mode polynomial `b` is the kernel polynomial of `B = finiteModeKernel L e p q B0`
(Q4-004); `Wick_ε({τ_ζ,b})` restricted to sector `n` is `transferPoissonWickSectorSeries` (Q4-005);
`{τ_ζ,b}` is the canonical real Poisson bracket of the full symbol series `transferSymbolSeries`
with `b`.  Polynomials that change the particle number (`p ≠ q`) are not special-cased. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

namespace LLFPQ4007

variable (L : ℝ) [Fact (0 < L)]

/-- **LLFP-Q4-007, abstract Wigner-limit form.**  Let `ε_l > 0`, `ε_l → 0`, `ε_l N_l → M`, unit
`ψ_l ∈ Sym^{N_l}`, a strictly increasing `φ` and a Borel probability `ν` supported in `{‖u‖² ≤ M}`
for which the compact-kernel Wick limit of Q2-018 holds.  Then for every finite-mode polynomial `b`,
`{τ_ζ,b}` is `ν`-integrable and `⟨ψ_{φ(l)}, Wick_{ε_{φ(l)}}({τ_ζ,b}) ψ_{φ(l)}⟩ → ∫ {τ_ζ,b} dν`. -/
theorem llfpQ4007_of_wickLimit (ε : ℕ → ℝ) (hε : ∀ l, 0 < ε l) (hε0 : Tendsto ε atTop (𝓝 0))
    (N : ℕ → ℕ) (M : ℝ) (hM : Tendsto (fun l => ε l * (N l : ℝ)) atTop (𝓝 M))
    (ψ : ∀ l, SymmetricSector (volume : Measure (AddCircle L)) (N l)) (hψ : ∀ l, ‖ψ l‖ = 1)
    (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (ν : ProbabilityMeasure (Lp ℂ 2 (volume : Measure (AddCircle L))))
    (hsupp : (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))
      {u | ‖u‖ ^ 2 ≤ M} = 1)
    (hcompact : ∀ (p q : ℕ) (A : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
        SymmetricSector (volume : Measure (AddCircle L)) q), IsCompactOperator A →
      Integrable (wickKernelPolynomial (volume : Measure (AddCircle L)) A)
          (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
        Tendsto (fun l => fixedNSectorWickExpectation (volume : Measure (AddCircle L))
            (ε (φ l)) A (N (φ l)) (ψ (φ l))) atTop
          (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L)) A u
            ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))))
    (ζ : ℂ) {d : ℕ} (e : Fin d → Lp ℂ 2 (volume : Measure (AddCircle L)))
    (he : Orthonormal ℂ e) (p q : ℕ)
    (B0 : SymmetricSector (volume : Measure (AddCircle L)) p →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) q) :
    Integrable (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolSeries L ζ)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) (finiteModeKernel L e p q B0)) u)
      (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) ∧
    Tendsto (fun l => transferPoissonWickExpectation L (ε (φ l)) ζ (finiteModeKernel L e p q B0)
        (N (φ l)) (ψ (φ l))) atTop
      (𝓝 (∫ u, q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
        (transferSymbolSeries L ζ)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) (finiteModeKernel L e p q B0)) u
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
  set B := finiteModeKernel L e p q B0 with hBdef
  have hB : IsCompactOperator B := finiteModeKernelCompression_isCompact _ e he p q B0
  have hM0 : 0 ≤ M :=
    ge_of_tendsto hM (Eventually.of_forall fun l => mul_nonneg (hε l).le (Nat.cast_nonneg _))
  have h4 := finiteModeTransferPoisson_remainder_arbitrary_mass L ζ (M + 1) e he p q B0
  dsimp only at h4
  obtain ⟨⟨m, hm, hm0, hq, hcl⟩, -, -⟩ := h4
  -- compactness of every transfer-degree Poisson kernel
  have hK : ∀ r : ℕ, IsCompactOperator (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
      (transferCoefficientOperator L ζ r) B) := fun r =>
    q4001FirstPoissonKernel_isCompact L _ _ (transferCoefficientOperator_isCompact L ζ r) hB
  have hφtop : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hε1 : ∀ᶠ l in atTop, ε (φ l) ≤ 1 :=
    ((hε0.comp hφtop).eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono
      (fun l h => h.le)
  have hmass : ∀ᶠ l in atTop, ε (φ l) * (N (φ l) : ℝ) ≤ M + 1 :=
    ((hM.comp hφtop).eventually (gt_mem_nhds (lt_add_one M))).mono (fun l h => h.le)
  -- the sector-block terms
  set f : ℕ → ℕ → ℂ := fun l r => fockSectorPairing L
    (sourceWickSectorBlock (volume : Measure (AddCircle L)) (ε (φ l))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) (N (φ l)) (N (φ l) + q - p)) (ψ (φ l)) with hf
  have hquant : ∀ᶠ l in atTop, Summable (fun r : ℕ => sourceWickSectorBlock
      (volume : Measure (AddCircle L)) (ε (φ l))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) (N (φ l)) (N (φ l) + q - p)) ∧
      ∀ r, ‖sourceWickSectorBlock (volume : Measure (AddCircle L)) (ε (φ l))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) (N (φ l)) (N (φ l) + q - p)‖ ≤ m r := by
    filter_upwards [hε1, hmass] with l h1 h2
    obtain ⟨hb, hs, -, -⟩ := hq (ε (φ l)) (N (φ l)) (hε (φ l)) h1 h2
    exact ⟨hs, fun r => (hb r).1⟩
  -- expectation = sum of termwise expectations
  have hexp : ∀ᶠ l in atTop, transferPoissonWickExpectation L (ε (φ l)) ζ B (N (φ l)) (ψ (φ l)) =
      ∑' r : ℕ, f l r := by
    filter_upwards [hquant] with l hl
    exact transferPoissonWickExpectation_eq_tsum L _ ζ B _ _ hl.1
  -- uniform termwise bound
  have hbound : ∀ᶠ l in atTop, ∀ r, ‖f l r‖ ≤ m r := by
    filter_upwards [hquant] with l hl r
    exact (norm_fockSectorPairing_le L _ _ (hψ _)).trans (hl.2 r)
  -- termwise limit (Q2-018 for the compact kernel K_r)
  have hlim : ∀ r : ℕ, Tendsto (fun l => f l r) atTop
      (𝓝 (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L))
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) B) u
        ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))))) := by
    intro r
    by_cases hr : r = 0
    · subst hr
      have h0 := q4001FirstPoissonKernel_transferCoefficient_zero L ζ B
      have hf0 : ∀ l, f l 0 = 0 := by
        intro l
        simp only [hf, h0, sourceWickSectorBlock_zero]
        simp [fockSectorPairing]
      have hint0 : (∫ u, wickKernelPolynomial (volume : Measure (AddCircle L))
          (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L ζ 0) B) u
          ∂(ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))))) = 0 := by
        rw [h0]
        simp [wickKernelPolynomial]
      rw [hint0]
      simpa only [hf0] using tendsto_const_nhds
    · have hcongr : ∀ l, f l r = fixedNSectorWickExpectation (volume : Measure (AddCircle L))
          (ε (φ l)) (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
            (transferCoefficientOperator L ζ r) B) (N (φ l)) (ψ (φ l)) := by
        intro l
        exact fockSectorPairing_sourceWickSectorBlock L _ _ _ _ (by omega) _
      simp only [hcongr]
      exact (hcompact _ _ _ (hK r)).2
  -- Tannery: sum the termwise limits
  have htann := tendsto_tsum_of_dominated_convergence hm hlim hbound
  -- exchange the classical sum with the integral
  set μ : Measure (Lp ℂ 2 (volume : Measure (AddCircle L))) := (ν : Measure (Lp ℂ 2 (volume : Measure (AddCircle L)))) with hμ
  have hae : ∀ᵐ u ∂μ, ‖u‖ ^ 2 ≤ M := by
    have hS : MeasurableSet {u : Lp ℂ 2 (volume : Measure (AddCircle L)) | ‖u‖ ^ 2 ≤ M} :=
      measurableSet_le (continuous_norm.pow 2).measurable measurable_const
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff hS).mpr hsupp
  have hFint : ∀ r : ℕ, Integrable (wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B)) μ := fun r => (hcompact _ _ _ (hK r)).1
  have hbd : ∀ r : ℕ, ∀ᵐ u ∂μ, ‖wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) u‖ ≤ m r := by
    intro r
    filter_upwards [hae] with u hu
    have h := (hcl u (hu.trans (by linarith))).1 r
    rwa [← q4005_transferSymbolCoefficient_firstPoissonKernel L ζ B r u] at h
  have hnorm_int : ∀ r : ℕ, ∫ u, ‖wickKernelPolynomial (volume : Measure (AddCircle L))
      (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) u‖ ∂μ ≤ m r := by
    intro r
    calc
      _ ≤ ∫ _u, m r ∂μ := integral_mono_ae (hFint r).norm (integrable_const _) (hbd r)
      _ = m r := by simp
  have hsum_int : Summable (fun r : ℕ => ∫ u, ‖wickKernelPolynomial
      (volume : Measure (AddCircle L)) (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) u‖ ∂μ) :=
    Summable.of_nonneg_of_le (fun r => integral_nonneg fun u => norm_nonneg _) hnorm_int hm
  have hexch := integral_tsum_of_summable_integral_norm hFint hsum_int
  have hident : ∀ u : Lp ℂ 2 (volume : Measure (AddCircle L)),
      (∑' r : ℕ, wickKernelPolynomial (volume : Measure (AddCircle L))
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) B) u) =
      q4001CanonicalRealPoisson (volume : Measure (AddCircle L)) (transferSymbolSeries L ζ)
        (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u :=
    fun u => transferPoissonKernelSeries_symbol L ζ B u
  have hint : Integrable (fun u => ∑' r : ℕ, wickKernelPolynomial
      (volume : Measure (AddCircle L)) (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
        (transferCoefficientOperator L ζ r) B) u) μ := by
    refine Integrable.of_bound ?_ (∑' r, m r) ?_
    · refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun R u => ∑ r ∈ Finset.range R, wickKernelPolynomial
          (volume : Measure (AddCircle L)) (q4001FirstPoissonKernel
            (volume : Measure (AddCircle L)) (transferCoefficientOperator L ζ r) B) u)
        (fun R => (integrable_finsetSum (Finset.range R) (fun r _ => hFint r)).1) ?_
      refine Eventually.of_forall fun u => ?_
      exact (summable_transferPoissonKernelPolynomial L ζ B u).of_norm.hasSum.tendsto_sum_nat
    · filter_upwards [hae] with u hu
      exact tsum_of_norm_bounded hm.hasSum (fun r => by
        have h := (hcl u (hu.trans (by linarith))).1 r
        rwa [← q4005_transferSymbolCoefficient_firstPoissonKernel L ζ B r u] at h)
  have hfun : (fun u => q4001CanonicalRealPoisson (volume : Measure (AddCircle L))
      (transferSymbolSeries L ζ) (wickKernelPolynomial (volume : Measure (AddCircle L)) B) u) =
      fun u => ∑' r : ℕ, wickKernelPolynomial (volume : Measure (AddCircle L))
        (q4001FirstPoissonKernel (volume : Measure (AddCircle L))
          (transferCoefficientOperator L ζ r) B) u := funext fun u => (hident u).symm
  refine ⟨?_, ?_⟩
  · rw [hfun]; exact hint
  · rw [hfun]
    rw [← hexch]
    exact htann.congr' (hexp.mono fun l h => h.symm)

end LLFPQ4007
end LiebLiniger.FixedPeriod.Quantum
end
