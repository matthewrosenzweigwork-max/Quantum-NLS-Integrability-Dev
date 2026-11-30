import NlsGge.InfiniteVolume.PositiveEnergy.Periodization

/-!
# MO-15 (A3b): truncation limit of the periodized multiplier

Proof-internal helper of `thm:MO-15`.  For a smooth multiplier `ψ` with `tsupport ψ ⊆ [0,L]` whose
lattice Fourier coefficients `d_n = L⁻¹ ψ̂(2πn/L)` are absolutely summable, the symmetric real
trigonometric truncations `φ_N = Re ∑_{|n|≤N} d_n e^{iξ_n x}` converge uniformly on `[0,L]` to `ψ`
(Poisson summation, `periodization_poisson`).  Since `localizedRemainder` is linear in the multiplier
and only sees the multiplier on `[0,L]`, the finite-plane word majorant passes to the limit.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff FourierTransform

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.DerivativePlacement

noncomputable section

/-- the lattice Fourier coefficient `L⁻¹ ψ̂(2πn/L)` -/
def latticeCoeff (ψ : ℝ → ℝ) (L : ℝ) (n : ℤ) : ℂ :=
  (L : ℂ)⁻¹ * multiplierFT ψ (2 * Real.pi * n / L)

/-- the symmetric truncation `∑_{|n| ≤ N} d_n e^{iξ_n x}` -/
def truncSeries (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc (-(N : ℤ)) N, latticeCoeff ψ L n * planeWave (2 * Real.pi * n / L) x

theorem norm_planeWave (q x : ℝ) : ‖planeWave q x‖ = 1 := by
  unfold planeWave
  rw [Complex.norm_exp]
  simp

theorem tendsto_Icc_sum {f : ℤ → ℝ} (hf : Summable f) :
    Filter.Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc (-(N : ℤ)) N, f n) Filter.atTop
      (nhds (∑' n, f n)) := by
  have h := hf.hasSum
  refine h.comp ?_
  refine Filter.tendsto_atTop_finset_of_monotone ?_ ?_
  · intro a b hab
    intro x hx
    simp only [Finset.mem_Icc] at hx ⊢
    have : (a : ℤ) ≤ b := by exact_mod_cast hab
    omega
  · intro x
    refine ⟨x.natAbs, ?_⟩
    simp only [Finset.mem_Icc]
    omega

theorem truncSeries_tail {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {L : ℝ} (hL : 0 < L)
    (hs : tsupport ψ ⊆ Set.Icc 0 L)
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff ψ L n‖)) (N : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc 0 L) :
    ‖(ψ x : ℂ) - truncSeries ψ L N x‖ ≤
      (∑' n : ℤ, ‖latticeCoeff ψ L n‖) - ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖latticeCoeff ψ L n‖ := by
  have hc : HasCompactSupport ψ := by
    refine HasCompactSupport.intro (isCompact_Icc (a := 0) (b := L)) fun y hy => ?_
    exact eq_zero_of_nmem_Icc hs hy
  have hpoi := periodization_poisson hψ hc hL x
  have hcell := periodization_eq_on_cell hL hψ.continuous hs hx
  set f : ℤ → ℂ := fun n => latticeCoeff ψ L n * planeWave (2 * Real.pi * n / L) x with hf
  have hfn : ∀ n, ‖f n‖ = ‖latticeCoeff ψ L n‖ := fun n => by
    simp [hf, norm_planeWave]
  have hfs : Summable f := Summable.of_norm (by simpa [hfn] using hsum)
  have hψx : (ψ x : ℂ) = ∑' n, f n := by
    rw [← hcell, hpoi]; rfl
  set s := Finset.Icc (-(N : ℤ)) N with hsdef
  have h1 := hfs.sum_add_tsum_compl (s := s)
  have h2 := hsum.sum_add_tsum_compl (s := s)
  have h3 : (ψ x : ℂ) - truncSeries ψ L N x = ∑' n : (↑(sᶜ : Set ℤ)), f n := by
    have : truncSeries ψ L N x = ∑ n ∈ s, f n := rfl
    rw [this, hψx, ← h1]; ring
  rw [h3]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact (hsum.subtype _).congr fun n => (hfn n).symm
  · have : ∑' n : (↑(sᶜ : Set ℤ)), ‖f n‖ = ∑' n : (↑(sᶜ : Set ℤ)), ‖latticeCoeff ψ L n‖ :=
      tsum_congr fun n => hfn n
    rw [this]
    linarith

theorem truncSeries_tail_tendsto {ψ : ℝ → ℝ} {L : ℝ}
    (hsum : Summable (fun n : ℤ => ‖latticeCoeff ψ L n‖)) :
    Filter.Tendsto (fun N : ℕ => (∑' n : ℤ, ‖latticeCoeff ψ L n‖) -
      ∑ n ∈ Finset.Icc (-(N : ℤ)) N, ‖latticeCoeff ψ L n‖) Filter.atTop (nhds 0) := by
  have := (tendsto_Icc_sum hsum).const_sub (∑' n : ℤ, ‖latticeCoeff ψ L n‖)
  simpa using this


/-- the off-diagonal majorant as a function of the multiplier mode `q` and the (real) weight `w = ‖d‖` -/
def offB {ι : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (q w : ℝ) (j : ℕ) (n0 : ι) : ℝ :=
  offBound L c ξ (fun _ : Unit => (w : ℂ)) (fun _ => q) j n0 ()

theorem offBound_eq_offB {ι κ : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) :
    offBound L c ξ d qφ j n0 b = offB L c ξ (qφ b) ‖d b‖ j n0 := by
  unfold offB; unfold offBound
  beta_reduce
  simp only [Complex.norm_real, norm_norm]

/-- the real trigonometric truncation -/
def truncReal (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) : ℝ := (truncSeries ψ L N x).re

/-- index set of the real truncation (two signs times the frequency window) -/
abbrev TruncIdx (N : ℕ) := Bool × (Finset.Icc (-(N : ℤ)) N)

def truncD (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) (b : TruncIdx N) : ℂ :=
  if b.1 then latticeCoeff ψ L b.2 / 2 else conj (latticeCoeff ψ L b.2) / 2

def truncQ (L : ℝ) (N : ℕ) (b : TruncIdx N) : ℝ :=
  if b.1 then 2 * Real.pi * (b.2 : ℤ) / L else -(2 * Real.pi * (b.2 : ℤ) / L)

theorem truncReal_eq (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) :
    (truncReal ψ L N x : ℂ) = ∑ b : TruncIdx N, truncD ψ L N b * planeWave (truncQ L N b) x := by
  unfold truncReal
  rw [Complex.re_eq_add_conj, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [truncD, truncQ, if_true, Bool.false_eq_true, if_false]
  have e1 : ∑ n : (Finset.Icc (-(N : ℤ)) N), latticeCoeff ψ L n / 2 *
      planeWave (2 * Real.pi * (n : ℤ) / L) x = truncSeries ψ L N x / 2 := by
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
      (fun n : ℤ => latticeCoeff ψ L n / 2 * planeWave (2 * Real.pi * (n : ℝ) / L) x)]
    rw [truncSeries, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ => by ring
  have e2 : ∑ n : (Finset.Icc (-(N : ℤ)) N), conj (latticeCoeff ψ L n) / 2 *
      planeWave (-(2 * Real.pi * (n : ℤ) / L)) x = conj (truncSeries ψ L N x) / 2 := by
    rw [Finset.sum_coe_sort (Finset.Icc (-(N : ℤ)) N)
      (fun n : ℤ => conj (latticeCoeff ψ L n) / 2 * planeWave (-(2 * Real.pi * (n : ℝ) / L)) x)]
    rw [truncSeries, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_mul, conj_planeWave]; ring
  rw [e1, e2]; ring

theorem truncReal_contDiff (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) : ContDiff ℝ ∞ (truncReal ψ L N) := by
  have : ContDiff ℝ ∞ (truncSeries ψ L N) := by
    unfold truncSeries
    exact ContDiff.sum fun n _ => contDiff_const.mul (contDiff_planeWave _)
  exact Complex.reCLM.contDiff.comp this

theorem truncQ_onLattice {L : ℝ} (N : ℕ) (b : TruncIdx N) : OnLattice L (truncQ L N b) := by
  unfold truncQ
  split_ifs
  · exact ⟨b.2, rfl⟩
  · exact ⟨-(b.2 : ℤ), by push_cast; ring⟩

theorem truncReal_periodic {L : ℝ} (hL : 0 < L) (ψ : ℝ → ℝ) (N : ℕ) :
    Function.Periodic (truncReal ψ L N) L := by
  intro x
  unfold truncReal truncSeries
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [planeWave_periodic hL ⟨n, rfl⟩ x]

theorem norm_truncD (ψ : ℝ → ℝ) (L : ℝ) (N : ℕ) (b : TruncIdx N) :
    ‖truncD ψ L N b‖ = ‖latticeCoeff ψ L b.2‖ / 2 := by
  unfold truncD
  split_ifs <;> simp

theorem localizedRemainder_sub {j : ℕ} {φ₁ φ₂ : ℝ → ℝ} {L : ℝ} {u : ℝ → ℂ}
    (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hcont : Continuous (fun x => NlsGge.Hierarchy.Positive.density j u x -
      ‖iteratedDeriv j u x‖ ^ 2)) :
    localizedRemainder j φ₁ L u - localizedRemainder j φ₂ L u =
      ∫ x in (0 : ℝ)..L, (φ₁ x - φ₂ x) * (NlsGge.Hierarchy.Positive.density j u x -
        ‖iteratedDeriv j u x‖ ^ 2) := by
  unfold localizedRemainder
  rw [← intervalIntegral.integral_sub]
  · congr 1; funext x; ring
  · exact (hφ₁.mul hcont).intervalIntegrable _ _
  · exact (hφ₂.mul hcont).intervalIntegrable _ _

end

end NlsGge.InfiniteVolume.PositiveEnergy
