import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002TorusSym
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorMain

/-! LLFP-A-002, torus layer (part 2): the closed repulsive delta form on the symmetric `H¹`
torus space, written in the physical Fourier basis, and its Kato domain.

* `IsH1 u`: `Σ_p (k_{p₁}²+k_{p₂}²) |û(p)|² < ∞` (the `H¹(𝕋_L²)` condition).
* `trace u M = Σ_n û(M-n,n)`: the `M`-th Fourier coefficient (times `L`) of the diagonal restriction
  `s ↦ u(s,s)`; for `u = Σ û(p) e_p`, `e_p = L⁻¹ e^{i(k₁x₁+k₂x₂)}`, one has
  `u(s,s) = L⁻¹ Σ_M trace u M · e^{iK_M s}` and hence `∫₀^L u(s,s) conj v(s,s) ds =
  L⁻¹ Σ_M trace u M · conj(trace v M)`.
* `formQ ε u v = ⟨∇u,∇v⟩ + 2ε ∫₀^L u(s,s) conj v(s,s) ds`, i.e. the form of
  `-Δ + 2ε δ(x₁-x₂)`.
* `InKatoDomain`: `u ∈ H¹_sym` and some symmetric `f ∈ L²` has `formQ u v = ⟨v,f⟩` for every
  `v ∈ H¹_sym`.  This is the Kato (form) representation; the theorem `kato_iff_mode` proves it
  equivalent to the Fourier mode equation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

variable (L : ℝ) [Fact (0 < L)]

/-- Symbol `k_{p₁}² + k_{p₂}²` of `-Δ` at the mode `p`. -/
def w2 (p : ℤ × ℤ) : ℝ := freq L p.1 ^ 2 + freq L p.2 ^ 2

/-- Form domain condition `u ∈ H¹(𝕋_L²)`. -/
def IsH1 (u : PhysicalTwoParticleL2 L) : Prop := Summable fun p => w2 L p * ‖coef L u p‖ ^ 2

/-- Diagonal trace coefficient `Σ_n û(M-n,n)`. -/
def trace (u : PhysicalTwoParticleL2 L) (M : ℤ) : ℂ := ∑' n : ℤ, coef L u (M - n, n)

/-- The quadratic (sesquilinear) form of `-Δ + 2ε δ(x₁-x₂)` in Fourier variables. -/
def formQ (ε : ℝ) (u v : PhysicalTwoParticleL2 L) : ℂ :=
  ∑' p, (w2 L p : ℂ) * (conj (coef L v p) * coef L u p) +
    (2 * ε / L : ℂ) * ∑' M : ℤ, conj (trace L v M) * trace L u M

/-- Kato domain: the form representation by a symmetric `L²` vector. -/
def InKatoDomain (ε : ℝ) (u : PhysicalTwoParticleL2 L) : Prop :=
  IsSymmetric L u ∧ IsH1 L u ∧ ∃ f : PhysicalTwoParticleL2 L, IsSymmetric L f ∧
    ∀ v, IsSymmetric L v → IsH1 L v → formQ L ε u v = ⟪v, f⟫_ℂ

/-- The Fourier mode equation of `-Δ u + 2ε u|_diag δ_diag = f`. -/
def ModeEq (ε : ℝ) (u f : PhysicalTwoParticleL2 L) : Prop :=
  ∀ p, coef L f p = (w2 L p : ℂ) * coef L u p + (2 * ε / L : ℂ) * trace L u (p.1 + p.2)

/-- The reindexing `(M,n) ↦ (M-n,n)` of the mode lattice into total momentum and relative index. -/
def sectorEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun q := (q.1 - q.2, q.2)
  invFun p := (p.1 + p.2, p.2)
  left_inv q := by simp
  right_inv p := by simp

theorem coef_add (u v : PhysicalTwoParticleL2 L) (p : ℤ × ℤ) :
    coef L (u + v) p = coef L u p + coef L v p := by
  unfold coef; exact inner_add_right _ _ _

theorem coef_smul (a : ℂ) (u : PhysicalTwoParticleL2 L) (p : ℤ × ℤ) :
    coef L (a • u) p = a * coef L u p := by
  unfold coef; exact inner_smul_right _ _ _

theorem coef_mode (p q : ℤ × ℤ) :
    coef L (physicalTwoParticleFourierModeLp L q) p = if p = q then 1 else 0 := by
  unfold coef; exact physicalTwoParticleFourierModeLp_inner L p q

theorem hasSum_inner_coef (x y : PhysicalTwoParticleL2 L) :
    HasSum (fun p => conj (coef L x p) * coef L y p) ⟪x, y⟫_ℂ := by
  have := (physicalTwoParticleFourierBasis L).hasSum_inner_mul_inner x y
  refine this.congr_fun (fun p => ?_)
  simp only [physicalTwoParticleFourierBasis_apply, coef, inner_conj_symm]

theorem summable_sq_coef (x : PhysicalTwoParticleL2 L) : Summable fun p => ‖coef L x p‖ ^ 2 := by
  have h := (hasSum_inner_coef L x x).summable
  have h2 : Summable fun p => ((‖coef L x p‖ ^ 2 : ℝ) : ℂ) := by
    refine h.congr fun p => ?_
    rw [Complex.conj_mul']
    push_cast; ring
  exact Complex.summable_ofReal.mp h2

theorem w2_nonneg (p : ℤ × ℤ) : 0 ≤ w2 L p := by unfold w2; positivity

theorem w2_swap (p : ℤ × ℤ) : w2 L p.swap = w2 L p := by
  unfold w2; simp [add_comm]

theorem freq_sq_le_w2 (p : ℤ × ℤ) : freq L p.2 ^ 2 ≤ w2 L p := by
  unfold w2; nlinarith [sq_nonneg (freq L p.1)]

theorem w2_sector (M n : ℤ) : w2 L (M - n, n) = wt L M n := by
  unfold w2 wt
  simp only [freq_sub]

theorem isH1_add {u v : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (hv : IsH1 L v) :
    IsH1 L (u + v) := by
  have hb : Summable fun p => 2 * (w2 L p * ‖coef L u p‖ ^ 2) + 2 * (w2 L p * ‖coef L v p‖ ^ 2) :=
    (hu.mul_left 2).add (hv.mul_left 2)
  refine Summable.of_nonneg_of_le (fun p => mul_nonneg (w2_nonneg L p) (sq_nonneg _))
    (fun p => ?_) hb
  rw [coef_add]
  have := norm_sq_add_le' (coef L u p) (coef L v p)
  nlinarith [w2_nonneg L p]

theorem isH1_smul (a : ℂ) {u : PhysicalTwoParticleL2 L} (hu : IsH1 L u) : IsH1 L (a • u) := by
  refine (hu.mul_left (‖a‖ ^ 2)).congr fun p => ?_
  rw [coef_smul, norm_mul, mul_pow]; ring

theorem summable_sec_freq_sq {u : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (M : ℤ) :
    Summable fun n : ℤ => freq L n ^ 2 * ‖coef L u (M - n, n)‖ ^ 2 := by
  have hinj : Function.Injective (fun n : ℤ => ((M - n, n) : ℤ × ℤ)) := by
    intro a b h
    exact congrArg Prod.snd h
  have h1 := hu.comp_injective hinj
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) h1
  exact mul_le_mul_of_nonneg_right (freq_sq_le_w2 L (M - n, n)) (sq_nonneg _)

theorem summable_sec_norm {u : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (M : ℤ) :
    Summable fun n : ℤ => ‖coef L u (M - n, n)‖ :=
  summable_norm_of_freq (Fact.out : 0 < L) (summable_sec_freq_sq L hu M)

theorem trace_add {u v : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (hv : IsH1 L v) (M : ℤ) :
    trace L (u + v) M = trace L u M + trace L v M := by
  unfold trace
  simp only [coef_add]
  exact (summable_sec_norm L hu M).of_norm.tsum_add (summable_sec_norm L hv M).of_norm

theorem trace_smul (a : ℂ) (u : PhysicalTwoParticleL2 L) (M : ℤ) :
    trace L (a • u) M = a * trace L u M := by
  unfold trace
  simp only [coef_smul]
  exact tsum_mul_left

theorem summable_form_integrand {u v : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (hv : IsH1 L v) :
    Summable fun p => (w2 L p : ℂ) * (conj (coef L v p) * coef L u p) := by
  have hb : Summable fun p => (1 / 2 : ℝ) *
      (w2 L p * ‖coef L v p‖ ^ 2 + w2 L p * ‖coef L u p‖ ^ 2) :=
    (Summable.add hv hu).mul_left _
  refine Summable.of_norm_bounded hb fun p => ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (w2_nonneg L p)]
  nlinarith [w2_nonneg L p, sq_nonneg (‖coef L v p‖ - ‖coef L u p‖),
    mul_nonneg (w2_nonneg L p) (sq_nonneg (‖coef L v p‖ - ‖coef L u p‖))]

theorem kato_of_mode (ε : ℝ) {u f v : PhysicalTwoParticleL2 L} (hu : IsH1 L u) (hv : IsH1 L v)
    (hmode : ModeEq L ε u f) : formQ L ε u v = ⟪v, f⟫_ℂ := by
  have hP := hasSum_inner_coef L v f
  have hA := summable_form_integrand L hu hv
  set B : ℤ × ℤ → ℂ := fun p =>
    conj (coef L v p) * ((2 * ε / L : ℂ) * trace L u (p.1 + p.2)) with hB
  have hsplit : ∀ p, conj (coef L v p) * coef L f p =
      (w2 L p : ℂ) * (conj (coef L v p) * coef L u p) + B p := by
    intro p; rw [hmode p]; simp only [hB]; ring
  have hBsum : Summable B := by
    have := hP.summable.sub hA
    refine this.congr fun p => ?_
    rw [hsplit]; ring
  have hval : ⟪v, f⟫_ℂ = ∑' p, (w2 L p : ℂ) * (conj (coef L v p) * coef L u p) + ∑' p, B p := by
    rw [← hA.tsum_add hBsum, ← hP.tsum_eq]
    exact tsum_congr hsplit
  have hBt : ∑' p, B p = (2 * ε / L : ℂ) * ∑' M : ℤ, conj (trace L v M) * trace L u M := by
    have hB' : Summable (fun c => B (sectorEquiv c)) :=
      (Equiv.summable_iff sectorEquiv).mpr hBsum
    rw [← sectorEquiv.tsum_eq B, hB'.tsum_prod, ← tsum_mul_left]
    refine tsum_congr fun M => ?_
    have : ∀ n : ℤ, B (sectorEquiv (M, n)) =
        conj (coef L v (M - n, n)) * ((2 * ε / L : ℂ) * trace L u M) := by
      intro n
      simp only [hB, sectorEquiv, Equiv.coe_fn_mk, sub_add_cancel]
    simp_rw [this]
    rw [tsum_mul_right, ← Complex.conj_tsum]
    unfold trace
    ring
  rw [hval, hBt]
  rfl

end LiebLiniger.FixedPeriod.A002
