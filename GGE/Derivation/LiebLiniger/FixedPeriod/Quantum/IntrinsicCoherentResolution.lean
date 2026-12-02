import LiebLiniger.FixedPeriod.Quantum.IntrinsicCoherentCore
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Weak coherent resolution on the ACTUAL intrinsic finite-mode Fock factor.
The occupation Hilbert basis below is constructed from the actual spatial sector
bases; the Gaussian L2 synthesis is then an isometry, not an assumed resolution.
SOURCE-ONLY / UNCOMPILED author candidate. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace LiebLiniger.FixedPeriod.Quantum

abbrev AllModeOccupation (d : ℕ) := Σ n : ℕ, RealizedOccupation n d

/-- Forgetting the sector does not identify distinct occupations: the count is
recovered from the sum of the literal occupation numbers. -/
theorem allModeOccupation_val_injective (d : ℕ) :
    Function.Injective (fun a : AllModeOccupation d => a.2.val) := by
  rintro ⟨n, α⟩ ⟨m, β⟩ h
  have hn : ∑ j, α.val j = n := by
    obtain ⟨f, hf⟩ := α.property
    rw [← hf]
    exact occupationWordCount_sum f
  have hm : ∑ j, β.val j = m := by
    obtain ⟨f, hf⟩ := β.property
    rw [← hf]
    exact occupationWordCount_sum f
  have hnm : n = m := hn.symm.trans ((congrArg (fun a : Fin d → ℕ => ∑ j, a j) h).trans hm)
  subst m
  exact congrArg (Sigma.mk n) (Subtype.ext h)

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]

/-- The full, untruncated occupation family in the actual spatial PH Fock. -/
def intrinsicAllOccupationVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (a : AllModeOccupation d) : IntrinsicFiniteModeFock μ e :=
  lp.single 2 a.1 (modeFactorOccupationBasis (n := a.1) μ e he a.2)

theorem intrinsicAllOccupationVector_orthonormal {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    Orthonormal ℂ (intrinsicAllOccupationVector μ e he) := by
  classical
  apply orthonormal_iff_ite.mpr
  rintro ⟨m, α⟩ ⟨n, β⟩
  by_cases hmn : m = n
  · subst n
    rw [intrinsicAllOccupationVector, intrinsicAllOccupationVector,
      lp.inner_single_left, lp.single_apply_self]
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using
      orthonormal_iff_ite.mp (modeFactorOccupationBasis (n := m) μ e he).orthonormal α β
  · have hab : (⟨m, α⟩ : AllModeOccupation d) ≠ ⟨n, β⟩ :=
      fun h => hmn (congrArg Sigma.fst h)
    rw [if_neg hab, intrinsicAllOccupationVector, intrinsicAllOccupationVector,
      lp.inner_single_left, lp.single_apply_ne 2 n _ hmn, inner_zero_right]

/-- Completeness is earned separately in every actual symmetric sector. -/
theorem intrinsicAllOccupationVector_orthogonal_eq_bot {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) :
    (Submodule.span ℂ (Set.range (intrinsicAllOccupationVector μ e he)))ᗮ = ⊥ := by
  apply le_antisymm
  · intro ψ hψ
    have hcoeff : ∀ a : AllModeOccupation d,
        inner ℂ (intrinsicAllOccupationVector μ e he a) ψ = 0 := by
      intro a
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (Set.mem_range_self a)) hψ
    have hzero : ψ = 0 := by
      apply lp.ext
      funext n
      change ψ n = 0
      have hs := (modeFactorOccupationBasis (n := n) μ e he).sum_repr' (ψ n)
      have hc : ∀ α : RealizedOccupation n d,
          inner ℂ (modeFactorOccupationBasis (n := n) μ e he α) (ψ n) = 0 := by
        intro α
        simpa only [intrinsicAllOccupationVector, lp.inner_single_left] using hcoeff ⟨n, α⟩
      simpa only [hc, zero_smul, Finset.sum_const_zero, lp.coeFn_zero, Pi.zero_apply] using hs.symm
    simpa only [Submodule.mem_bot] using hzero
  · exact bot_le

/-- The actual Fock/occupation-l2 identification is a proved unitary. -/
def intrinsicAllOccupationBasis {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) : HilbertBasis (AllModeOccupation d) ℂ (IntrinsicFiniteModeFock μ e) :=
  HilbertBasis.mkOfOrthogonalEqBot (intrinsicAllOccupationVector_orthonormal μ e he)
    (intrinsicAllOccupationVector_orthogonal_eq_bot μ e he)

@[simp] theorem intrinsicAllOccupationBasis_apply {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (a : AllModeOccupation d) :
    intrinsicAllOccupationBasis μ e he a = intrinsicAllOccupationVector μ e he a := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) a

/-- Exact coefficient of the independently constructed coherent exponential. -/
theorem intrinsicAllOccupation_inner_coherent {d : ℕ}
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
    (a : AllModeOccupation d) (z : Fin d → ℂ) :
    inner ℂ (intrinsicAllOccupationBasis μ e he a)
      (intrinsicScaledCoherentVector μ e ε z) = occupationWave ε a.2.val z := by
  rw [intrinsicAllOccupationBasis_apply, intrinsicScaledCoherentVector, inner_smul_right,
    intrinsicAllOccupationVector, lp.inner_single_left, intrinsicModeExponentialVector_apply,
    modeFactorOccupationBasis_inner_exponential]
  simp_rw [scaledFiniteModePoint_inner μ e he]
  rw [occupationWave_scaled_factor ε hε]
  ring

/-- Actual complex-valued occupation wave lies in L2; polynomial Gaussian
integrability precedes its Lp class. Conjugation matches inner(coherent,psi). -/
theorem occupationWave_conj_memLp {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (α : Fin d → ℕ) : MemLp (fun z => conj (occupationWave ε α z)) 2 volume := by
  have hc : Continuous (fun z : Fin d → ℂ => conj (occupationWave ε α z)) := by
    unfold occupationWave coherentModeWave
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr
  have hi := (integrable_occupationCrossKernel_radial ε hε α α 0).re
  convert hi using 1
  ext z
  simp only [pow_zero, Complex.ofReal_one, one_mul]
  rw [occupationCrossKernel_factor ε hε]
  simp [Complex.mul_conj', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

def occupationWaveL2 {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (a : AllModeOccupation d) : Lp ℂ 2 (volume : Measure (Fin d → ℂ)) :=
  (occupationWave_conj_memLp ε hε a.2.val).toLp (fun z => conj (occupationWave ε a.2.val z))

theorem occupationWaveL2_coe {d : ℕ} (ε : ℝ) (hε : 0 < ε)
    (a : AllModeOccupation d) :
    occupationWaveL2 ε hε a =ᵐ[volume] fun z => conj (occupationWave ε a.2.val z) :=
  MemLp.coeFn_toLp _

/-- Gaussian angular/radial orthogonality is reused at r=0, with every
all-sector occupation distinct by its literal multiindex. -/
theorem occupationWaveL2_orthonormal (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    Orthonormal ℂ (occupationWaveL2 (d := d) ε hε) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro a b
  rw [MeasureTheory.L2.inner_def]
  have heq : (fun z => inner ℂ (occupationWaveL2 ε hε a z) (occupationWaveL2 ε hε b z))
      =ᵐ[volume] fun z => occupationCrossKernel ε a.2.val b.2.val z := by
    filter_upwards [occupationWaveL2_coe ε hε a, occupationWaveL2_coe ε hε b] with z ha hb
    rw [ha, hb, occupationCrossKernel_factor ε hε]
    simp only [RCLike.inner_apply', Complex.conj_conj]
  rw [integral_congr_ae heq]
  have hi := occupation_cross_radial_moment ε hε a.2.val b.2.val 0
  simp only [pow_zero, Complex.ofReal_one, one_mul, Nat.ascFactorial_zero, Nat.cast_one, mul_one] at hi
  by_cases hab : a = b
  · simpa only [(allModeOccupation_val_injective d).eq_iff, hab,
      ite_true, Complex.ofReal_one] using hi
  · simpa only [(allModeOccupation_val_injective d).eq_iff, if_neg hab,
      Complex.ofReal_zero] using hi

/-- The Gaussian synthesis is a genuine isometry of the proved occupation
coordinates, constructed using orthogonal sums in L2. -/
def intrinsicBargmannIsometry {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) :
    IntrinsicFiniteModeFock μ e →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (Fin d → ℂ)) :=
  (occupationWaveL2_orthonormal d ε hε).orthogonalFamily.linearIsometry.comp
    (intrinsicAllOccupationBasis μ e he).repr.toLinearIsometry

/-- Finite polynomial synthesis converges in L2 by the earned isometry. -/
theorem intrinsicBargmann_hasSum {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (ψ : IntrinsicFiniteModeFock μ e) :
    HasSum (fun a : AllModeOccupation d =>
      ((intrinsicAllOccupationBasis μ e he).repr ψ a) • occupationWaveL2 ε hε a)
      (intrinsicBargmannIsometry μ e he ε hε ψ) := by
  have h := (occupationWaveL2_orthonormal d ε hε).orthogonalFamily.hasSum_linearIsometry
    ((intrinsicAllOccupationBasis μ e he).repr ψ)
  simp only [LinearIsometry.toSpanSingleton_apply] at h
  simp only [intrinsicBargmannIsometry, LinearIsometry.comp_apply]
  unfold HasSum at h ⊢
  convert h using 1
  rfl

/-- The L2 extension is identified with the ACTUAL pointwise coherent pairing,
using the same finite Fock truncations, a cofinal AE-convergent subsequence,
and uniqueness of the pointwise norm limit. No resolution is a premise. -/
theorem intrinsicBargmannIsometry_coe {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (ψ : IntrinsicFiniteModeFock μ e) :
    intrinsicBargmannIsometry μ e he ε hε ψ =ᵐ[volume]
      fun z => inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ := by
  classical
  let b := intrinsicAllOccupationBasis μ e he
  let c : AllModeOccupation d → ℂ := fun a => b.repr ψ a
  let W := occupationWaveL2 (d := d) ε hε
  let T := intrinsicBargmannIsometry μ e he ε hε ψ
  have hL : Tendsto (fun s : Finset (AllModeOccupation d) => ∑ a ∈ s, c a • W a)
      atTop (𝓝 T) := intrinsicBargmann_hasSum μ e he ε hε ψ
  obtain ⟨s, hs, hsae⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae'
  have hW : ∀ᵐ z ∂volume, ∀ a : AllModeOccupation d,
      W a z = conj (occupationWave ε a.2.val z) := by
    rw [ae_all_iff]
    intro a
    exact occupationWaveL2_coe ε hε a
  have hfinite : ∀ᵐ z ∂volume, ∀ k : ℕ,
      (∑ a ∈ s k, c a • W a : Lp ℂ 2 volume) z =
        ∑ a ∈ s k, c a * W a z := by
    rw [ae_all_iff]
    intro k
    have hsum := Lp.coeFn_fun_finsetSum (s k) (fun a => c a • W a)
    have hsmul : ∀ᵐ z ∂volume, ∀ a : AllModeOccupation d,
        (c a • W a : Lp ℂ 2 volume) z = c a * W a z := by
      rw [ae_all_iff]
      intro a
      filter_upwards [Lp.coeFn_smul (c a) (W a)] with z hz
      simpa only [Pi.smul_apply, smul_eq_mul] using hz
    filter_upwards [hsum, hsmul] with z hz hsz
    simpa only [hz, hsz]
  filter_upwards [hsae, hW, hfinite] with z hz hWz hfin
  have hpoint : Tendsto (fun k => ∑ a ∈ s k,
      c a * conj (occupationWave ε a.2.val z)) atTop
      (𝓝 (inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ)) := by
    have hrepr : Tendsto
        (fun k => ∑ a ∈ s k, c a • b a) atTop (𝓝 ψ) :=
      (b.hasSum_repr ψ).comp hs
    have hinner : Continuous (fun v : IntrinsicFiniteModeFock μ e =>
        inner ℂ (intrinsicScaledCoherentVector μ e ε z) v) :=
      continuous_const.inner continuous_id
    have hp := hinner.continuousAt.tendsto.comp hrepr
    convert hp using 1
    funext k
    change (∑ a ∈ s k, c a * conj (occupationWave ε a.2.val z)) =
      inner ℂ (intrinsicScaledCoherentVector μ e ε z) (∑ a ∈ s k, c a • b a)
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [inner_smul_right]
    have hcoeff : inner ℂ (b a) (intrinsicScaledCoherentVector μ e ε z) =
        occupationWave ε a.2.val z :=
      intrinsicAllOccupation_inner_coherent μ e he ε hε a z
    have hreverse : conj (occupationWave ε a.2.val z) =
        inner ℂ (intrinsicScaledCoherentVector μ e ε z) (b a) :=
      (congrArg (fun w : ℂ => conj w) hcoeff).symm.trans
        (inner_conj_symm (𝕜 := ℂ) (intrinsicScaledCoherentVector μ e ε z) (b a))
    exact congrArg (fun w : ℂ => c a * w) hreverse
  apply tendsto_nhds_unique hz
  simpa only [hfin, hWz] using hpoint

/-- Arbitrary-vector integrability is EARNED from the actual L2 extension. -/
theorem intrinsicCoherentPairing_memLp {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (ψ : IntrinsicFiniteModeFock μ e) :
    MemLp (fun z => inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ) 2 volume :=
  (memLp_congr_ae (intrinsicBargmannIsometry_coe μ e he ε hε ψ)).mp
    (Lp.memLp (intrinsicBargmannIsometry μ e he ε hε ψ))

/-- Weak coherent resolution on the full actual finite-mode spatial Fock.
The existing coherent Gaussian absorbs (pi*epsilon)^(-d/2); therefore the
Lebesgue integral below has NO additional pi or epsilon factor. -/
theorem intrinsicCoherent_resolution {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε) (ψ : IntrinsicFiniteModeFock μ e) :
    Integrable (fun z => ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2) volume ∧
    (∫ z : Fin d → ℂ, ‖inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ‖ ^ 2) = ‖ψ‖ ^ 2 := by
  have hm := intrinsicCoherentPairing_memLp μ e he ε hε ψ
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm, ?_⟩
  let T := intrinsicBargmannIsometry μ e he ε hε ψ
  have hrep := intrinsicBargmannIsometry_coe μ e he ε hε ψ
  calc
    _ = ∫ z : Fin d → ℂ, ‖T z‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [hrep] with z hz
      rw [hz]
    _ = Complex.re (inner ℂ T T) := by
      rw [MeasureTheory.L2.inner_def]
      have hR : (∫ z : Fin d → ℂ, (inner ℂ (T z) (T z)).re) =
          (∫ z : Fin d → ℂ, inner ℂ (T z) (T z)).re :=
        integral_re (𝕜 := ℂ) (MeasureTheory.L2.integrable_inner (𝕜 := ℂ) T T)
      calc
        _ = ∫ z : Fin d → ℂ, (inner ℂ (T z) (T z)).re :=
          integral_congr_ae (ae_of_all _ fun z => norm_sq_eq_re_inner (𝕜 := ℂ) (T z))
        _ = _ := hR
    _ = ‖T‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) T).symm
    _ = ‖ψ‖ ^ 2 := congrArg (fun r : ℝ => r ^ 2)
      ((intrinsicBargmannIsometry μ e he ε hε).norm_map ψ)

/-- Full weak resolution, with all cross pairings integrable before their
integral is used. This is the matrix-element form of the identity operator. -/
theorem intrinsicCoherent_weak_resolution {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (he : Orthonormal ℂ e) (ε : ℝ) (hε : 0 < ε)
    (ψ χ : IntrinsicFiniteModeFock μ e) :
    Integrable (fun z => conj (inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ) *
      inner ℂ (intrinsicScaledCoherentVector μ e ε z) χ) volume ∧
    (∫ z : Fin d → ℂ, conj (inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ) *
      inner ℂ (intrinsicScaledCoherentVector μ e ε z) χ) = inner ℂ ψ χ := by
  let B := intrinsicBargmannIsometry μ e he ε hε
  have hψ := intrinsicBargmannIsometry_coe μ e he ε hε ψ
  have hχ := intrinsicBargmannIsometry_coe μ e he ε hε χ
  have heq : (fun z => inner ℂ (B ψ z) (B χ z)) =ᵐ[volume]
      fun z => conj (inner ℂ (intrinsicScaledCoherentVector μ e ε z) ψ) *
        inner ℂ (intrinsicScaledCoherentVector μ e ε z) χ := by
    filter_upwards [hψ, hχ] with z hzψ hzχ
    rw [hzψ, hzχ, RCLike.inner_apply']
  refine ⟨(MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (B ψ) (B χ)).congr heq, ?_⟩
  rw [← integral_congr_ae heq, ← MeasureTheory.L2.inner_def]
  exact B.inner_map_map ψ χ

end LiebLiniger.FixedPeriod.Quantum
