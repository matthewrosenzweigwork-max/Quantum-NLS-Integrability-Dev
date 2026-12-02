import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002Operator
import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_002SectorEnergy

/-! LLFP-A-002, global assembly tools: reindexing the mode lattice into sectors, the sector
Parseval triple of an `H²(0,L)` profile, and construction of `L²` vectors from square summable
coefficient arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set intervalIntegral
open scoped InnerProductSpace ComplexConjugate Real

namespace LiebLiniger.FixedPeriod.A002
open LLFP.A009Reuse LiebLiniger.FixedPeriod.A009

/-- Sector sums of a summable nonnegative family on the mode lattice are summable. -/
theorem summable_sector_sum {g : ℤ × ℤ → ℝ} (hg : Summable g) :
    Summable fun M : ℤ => ∑' n : ℤ, g (M - n, n) := by
  have h : Summable fun q : ℤ × ℤ => g (sectorEquiv q) := (Equiv.summable_iff sectorEquiv).mpr hg
  exact h.prod

theorem summable_sector_fiber {g : ℤ × ℤ → ℝ} (hg : Summable g) (M : ℤ) :
    Summable fun n : ℤ => g (M - n, n) := by
  have h : Summable fun q : ℤ × ℤ => g (sectorEquiv q) := (Equiv.summable_iff sectorEquiv).mpr hg
  exact h.prod_factor M

/-- A nonnegative family on the mode lattice is summable once its sector sums are. -/
theorem summable_of_sector {g : ℤ × ℤ → ℝ} (hg0 : ∀ p, 0 ≤ g p)
    (h1 : ∀ M, Summable fun n : ℤ => g (M - n, n))
    (h2 : Summable fun M : ℤ => ∑' n : ℤ, g (M - n, n)) : Summable g := by
  have h : Summable fun q : ℤ × ℤ => g (sectorEquiv q) :=
    (summable_prod_of_nonneg (fun q => hg0 _)).mpr ⟨h1, h2⟩
  exact (Equiv.summable_iff sectorEquiv).mp h

variable (L : ℝ) [Fact (0 < L)]

/-- Every square summable coefficient array is the coefficient array of an `L²` vector. -/
theorem exists_vec_of_summable_sq {a : ℤ × ℤ → ℂ} (ha : Summable fun p => ‖a p‖ ^ 2) :
    ∃ f : PhysicalTwoParticleL2 L, ∀ p, coef L f p = a p := by
  have hmem : Memℓp a 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using ha
  refine ⟨(physicalTwoParticleFourierBasis L).repr.symm ⟨a, hmem⟩, fun p => ?_⟩
  have h := (physicalTwoParticleFourierBasis L).repr_apply_apply
    ((physicalTwoParticleFourierBasis L).repr.symm ⟨a, hmem⟩) p
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  simp only [physicalTwoParticleFourierBasis_apply] at h
  exact h.symm

theorem summable_sec_sq (u : PhysicalTwoParticleL2 L) (M : ℤ) :
    Summable fun n : ℤ => ‖coef L u (M - n, n)‖ ^ 2 :=
  summable_sector_fiber (summable_sq_coef L u) M

omit [Fact (0 < L)] in
theorem sc_lap_lin {β s h : ℝ → ℂ} (hβ : IntervalIntegrable β volume 0 L)
    (hs : IntervalIntegrable s volume 0 L) (hh : IntervalIntegrable h volume 0 L) (M n : ℤ) :
    sc L (lap L M β s h) n = -2 * sc L h n + (2 * Complex.I * (freq L M : ℂ)) * sc L s n +
      ((freq L M : ℂ) ^ 2) * sc L β n := by
  have hA : sc L (fun r => -2 * h r + (2 * Complex.I * (freq L M : ℂ)) * s r) n =
      -2 * sc L h n + (2 * Complex.I * (freq L M : ℂ)) * sc L s n := by
    rw [sc_add (hh.const_mul _) (hs.const_mul _), sc_const_mul, sc_const_mul]
  have e1 : lap L M β s h = fun r => (-2 * h r + (2 * Complex.I * (freq L M : ℂ)) * s r) +
      ((freq L M : ℂ) ^ 2) * β r := rfl
  rw [e1, sc_add ((hh.const_mul _).add (hs.const_mul _)) (hβ.const_mul _), hA, sc_const_mul]

/-- The sector Parseval triple of an `H²(0,L)` profile with matching endpoint values. -/
theorem sector_parseval (hL : 0 < L) {β s h : ℝ → ℂ} (H : IsH2Rep L β s h) (hb : β L = β 0) :
    HasSum (fun n => ‖sc L β n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖β x‖ ^ 2) ∧
    HasSum (fun n => (freq L n) ^ 2 * ‖sc L β n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖s x‖ ^ 2) ∧
    HasSum (fun n => ‖sc L h n‖ ^ 2) (L⁻¹ * ∫ x in (0 : ℝ)..L, ‖h x‖ ^ 2) := by
  refine ⟨sc_hasSum_sq hL (memLp_two_of_continuousOn hL (H.β_cont hL)), ?_,
    sc_hasSum_sq hL H.memLp⟩
  have := sc_hasSum_sq hL (memLp_two_of_continuousOn hL (H.s_cont hL))
  simpa only [sc_s hL H hb, norm_sq_I_mul] using this

end LiebLiniger.FixedPeriod.A002
