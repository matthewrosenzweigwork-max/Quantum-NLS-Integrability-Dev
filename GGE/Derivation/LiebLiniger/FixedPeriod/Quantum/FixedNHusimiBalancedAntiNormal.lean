import LiebLiniger.FixedPeriod.Quantum.Q2014BalancedLpGram
import LiebLiniger.FixedPeriod.Quantum.FixedNPhysicalSynthesisBinomial
import LiebLiniger.FixedPeriod.Quantum.WickAntiNormalWordEnvironmentMatrix
import LiebLiniger.FixedPeriod.Quantum.HusimiAntiNormalCoefficient

/-! SAME original fixed-N state's balanced monomial Husimi moment equals the
ACTUAL anti-normal source operator expectation. Complete physical mode counts
and complement vectors are retained; no reduced-state moment/intertwiner or
anti-normal identity is an assumption. SOURCE ONLY / UNCOMPILED. -/
noncomputable section
open MeasureTheory
open scoped TensorProduct InnerProductSpace BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local instance : Fact ((1 : ENNReal) ≤ 2) := ⟨by norm_num⟩

/-- Literal complete-sector source anti-normal word: all creations act first,
then the independently specified annihilations, with no occupation substitution. -/
def sourceWickBalancedAntiNormalSector (ε : ℝ) (N r : ℕ)
    (gs hs : Fin r → Lp ℂ 2 μ) : SymmetricSector μ N →L[ℂ] SymmetricSector μ N :=
  (sourceWickAnnihilationWord μ ε N r gs).comp
    (sourceWickCreationWord μ ε N r hs)

private theorem husimi_anti_cast_pairing {n N : ℕ} (hN : n = N)
    (ε : ℝ) (r : ℕ) (gs hs : Fin r → Lp ℂ 2 μ)
    (x y : SymmetricSector μ n) :
    inner ℂ (symmetricSectorCast μ hN x)
      (sourceWickBalancedAntiNormalSector μ ε N r gs hs (symmetricSectorCast μ hN y)) =
      inner ℂ x (sourceWickBalancedAntiNormalSector μ ε n r gs hs y) := by
  subst N
  rfl

private theorem husimi_cast_count_mem (K : Submodule ℂ (Lp ℂ 2 μ))
    {n N c : ℕ} (hN : n = N) (x : SymmetricSector μ n)
    (hx : x ∈ modeCountSector μ K n c) :
    symmetricSectorCast μ hN x ∈ modeCountSector μ K N c := by
  subst N
  exact hx

private theorem husimi_cast_inverse {a b : ℕ} (hab : a = b) (x : SymmetricSector μ a) :
    symmetricSectorCast μ hab.symm (symmetricSectorCast μ hab x) = x := by
  subst b
  rfl

private theorem husimi_Cword_mode_mem {m r d : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f : Fin m → Fin d) (g : Fin r → Fin d) :
    sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f) ∈
        symmetricSubspace μ (oneParticleModeSpace μ e) (m + r) := by
  rw [sourceWickCreationWord_normalizedOccupationWord_closed μ ε hε]
  apply (symmetricSubspace μ (oneParticleModeSpace μ e) (m + r)).smul_mem
  rw [symmetricSubspace_oneParticleModeSpace, finiteModeSymmetricSpace_eq_wordSpace μ e he]
  unfold normalizedOccupationWordVector
  exact (finiteModeWordSpace μ e (m + r)).smul_mem _
    (Submodule.subset_span ⟨Fin.append f g, rfl⟩)

private theorem husimi_Cword_cast_join_mem_count {m k N r d : ℕ}
    (hN : m + k = N) (ε : ℝ) (hε : 0 < ε)
    (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f : Fin m → Fin d) (g : Fin r → Fin d)
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
    sourceWickCreationWord μ ε N r (fun i => e (g i))
      (symmetricSectorCast μ hN
        (binomialSymmetricSectorMultiplication μ m k
          (((normalizedOccupationWordVector μ e f) ⊗ₜ[ℂ] (y : SymmetricSector μ k) :
            SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
              UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k)))) ∈
      modeCountSector μ (oneParticleModeSpace μ e) (N + r) (m + r) := by
  subst N
  change sourceWickCreationWord μ ε (m + k) r (fun i => e (g i))
    (binomialSymmetricSectorMultiplication μ m k
      (((normalizedOccupationWordVector μ e f) ⊗ₜ[ℂ] (y : SymmetricSector μ k) :
        SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k) :
          UniformSpace.Completion (SymmetricSector μ m ⊗[ℂ] SymmetricSector μ k))) ∈
      modeCountSector μ (oneParticleModeSpace μ e) (m + k + r) (m + r)
  let z : symmetricSubspace μ (oneParticleModeSpace μ e) (m + r) :=
    ⟨sourceWickCreationWord μ ε m r (fun i => e (g i))
      (normalizedOccupationWordVector μ e f), husimi_Cword_mode_mem μ ε hε e he f g⟩
  have hmem := modeComplementMultiplication_mem_count μ (oneParticleModeSpace μ e) (m + r) k
    ((z ⊗ₜ[ℂ] y : symmetricSubspace μ (oneParticleModeSpace μ e) (m + r) ⊗[ℂ]
      symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ k) :
        ModeComplementTensorSpace μ (oneParticleModeSpace μ e) (m + r) k)
  rw [modeComplementMultiplication_tmul] at hmem
  have ht := husimi_cast_count_mem μ (oneParticleModeSpace μ e)
    (show (m + r) + k = m + k + r by omega) _ hmem
  have hf := sourceWickCreationWord_binomial_tmul μ ε hε m k r
    (fun i => e (g i)) (normalizedOccupationWordVector μ e f) (y : SymmetricSector μ k)
  change symmetricSectorCast μ (show m + k + r = (m + r) + k by omega)
    (sourceWickCreationWord μ ε (m + k) r (fun i => e (g i)) _) = _ at hf
  rw [← hf] at ht
  simpa only [husimi_cast_inverse] using ht

/-- Literal source binomial occupation and its complete physical complement,
with only the actual degree-equality cast. -/
private def husimiDirectJoin {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (N : ℕ) (a : FixedNModeOccupationIndex N d)
    (x : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
    SymmetricSector μ N :=
  symmetricSectorCast μ (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt))
    (binomialSymmetricSectorMultiplication μ a.1.val (N - a.1.val)
      (((occupationBasisVector μ e a.2) ⊗ₜ[ℂ] (x : SymmetricSector μ (N - a.1.val)) :
        SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val)) :
          UniformSpace.Completion (SymmetricSector μ a.1.val ⊗[ℂ] SymmetricSector μ (N - a.1.val))))

/-- Literal joined vectors lie in their actual creation-shifted count block. -/
private theorem husimi_Cword_direct_join_mem_count {d r : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (a : FixedNModeOccupationIndex N d) (g : Fin r → Fin d)
    (x : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val)) :
    sourceWickCreationWord μ ε N r (fun i => e (g i))
      (husimiDirectJoin μ e N a x) ∈
        modeCountSector μ (oneParticleModeSpace μ e) (N + r) (a.1.val + r) := by
  simpa only [husimiDirectJoin, occupationBasisVector] using
    (husimi_Cword_cast_join_mem_count μ
      (Nat.add_sub_of_le (Nat.le_of_lt_succ a.1.isLt)) ε hε e he
      (occupationRepresentative a.2) g x)

/-- Actual anti-normal pairing on literal source binomial joins, including
orthogonality of distinct physical mode counts and arbitrary full complement. -/
private theorem husimi_direct_join_pairing {d r : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (a b : FixedNModeOccupationIndex N d) (g h : Fin r → Fin d)
    (x : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - a.1.val))
    (y : symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - b.1.val)) :
    inner ℂ (husimiDirectJoin μ e N a x)
      (sourceWickBalancedAntiNormalSector μ ε N r (fun i => e (g i)) (fun i => e (h i))
        (husimiDirectJoin μ e N b y)) =
      inner ℂ
        (lp.single (E := fun c : Fin (N + 1) =>
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - c.val)) 2 a.1 x)
        (lp.single (E := fun c : Fin (N + 1) =>
          symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - c.val)) 2 b.1 y) *
        ∏ j : Fin d, coherentAntiNormalMatrixCoefficient ε
          (fixedNModeOccupation a j) (fixedNModeOccupation b j)
          (occupationWordCount g j) (occupationWordCount h j) := by
  classical
  rcases a with ⟨ma, α⟩
  rcases b with ⟨mb, β⟩
  by_cases hm : ma = mb
  · subst mb
    have hsingle := q2014LpSingleInnerSame
      (fun c : Fin (N + 1) => symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - c.val))
      ma x y
    have hp := sourceWickAntiNormalWord_environment_matrix_eq_husimi μ ε hε e he
      (occupationRepresentative α) (occupationRepresentative β) g h x y
    have hp' : inner ℂ
        (binomialSymmetricSectorMultiplication μ ma.val (N - ma.val)
          (((occupationBasisVector μ e α) ⊗ₜ[ℂ] (x : SymmetricSector μ (N - ma.val)) :
            SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val)) :
              UniformSpace.Completion
                (SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val))))
        (sourceWickBalancedAntiNormalSector μ ε (ma.val + (N - ma.val)) r
          (fun i => e (g i)) (fun i => e (h i))
          (binomialSymmetricSectorMultiplication μ ma.val (N - ma.val)
            (((occupationBasisVector μ e β) ⊗ₜ[ℂ] (y : SymmetricSector μ (N - ma.val)) :
              SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val)) :
                UniformSpace.Completion
                  (SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val))))) =
        (∏ j : Fin d, coherentAntiNormalMatrixCoefficient ε (α.val j) (β.val j)
          (occupationWordCount g j) (occupationWordCount h j)) * inner ℂ x y := by
      simpa only [occupationBasisVector, occupationRepresentative_count,
        sourceWickBalancedAntiNormalSector, ContinuousLinearMap.comp_apply] using hp
    have hcast := husimi_anti_cast_pairing μ
      (Nat.add_sub_of_le (Nat.le_of_lt_succ ma.isLt)) ε r
      (fun i => e (g i)) (fun i => e (h i))
      (binomialSymmetricSectorMultiplication μ ma.val (N - ma.val)
        (((occupationBasisVector μ e α) ⊗ₜ[ℂ] (x : SymmetricSector μ (N - ma.val)) :
          SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val)) :
            UniformSpace.Completion (SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val))))
      (binomialSymmetricSectorMultiplication μ ma.val (N - ma.val)
        (((occupationBasisVector μ e β) ⊗ₜ[ℂ] (y : SymmetricSector μ (N - ma.val)) :
          SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val)) :
            UniformSpace.Completion (SymmetricSector μ ma.val ⊗[ℂ] SymmetricSector μ (N - ma.val))))
    have hmul := congrArg (fun z : ℂ => z * ∏ j : Fin d,
      coherentAntiNormalMatrixCoefficient ε (α.val j) (β.val j)
        (occupationWordCount g j) (occupationWordCount h j)) hsingle.symm
    simpa only [husimiDirectJoin, fixedNModeOccupation] using
      (hcast.trans (hp'.trans (mul_comm _ _))).trans hmul
  · have hoff := q2014LpSingleInnerNe
      (fun c : Fin (N + 1) => symmetricSubspace μ (oneParticleModeSpace μ e)ᗮ (N - c.val))
      ma mb x y hm
    rw [hoff, zero_mul]
    change inner ℂ (husimiDirectJoin μ e N ⟨ma, α⟩ x)
      (sourceWickAnnihilationWord μ ε N r (fun i => e (g i))
        (sourceWickCreationWord μ ε N r (fun i => e (h i))
          (husimiDirectJoin μ e N ⟨mb, β⟩ y))) = 0
    have hadj := (sourceWickAnnihilationWord μ ε N r (fun i => e (g i))).adjoint_inner_left
      (sourceWickCreationWord μ ε N r (fun i => e (h i))
        (husimiDirectJoin μ e N ⟨mb, β⟩ y))
      (husimiDirectJoin μ e N ⟨ma, α⟩ x)
    let ia : Fin (N + r + 1) := ⟨ma.val + r, by omega⟩
    let ib : Fin (N + r + 1) := ⟨mb.val + r, by omega⟩
    have hi : ia ≠ ib := by
      intro hi
      apply hm
      apply Fin.ext
      have hv := congrArg Fin.val hi
      dsimp only [ia, ib] at hv
      omega
    have horth := (modeCountSector_orthogonal μ (oneParticleModeSpace μ e) (N + r)) hi
      ⟨_, husimi_Cword_direct_join_mem_count μ ε hε e he N ⟨ma, α⟩ g x⟩
      ⟨_, husimi_Cword_direct_join_mem_count μ ε hε e he N ⟨mb, β⟩ h y⟩
    exact hadj.symm.trans horth

/-- SAME original psi, all count blocks and all coherences: actual anti-normal
expectation equals the exact finite reduced-matrix moment coefficient. -/
theorem fixedNState_balancedAntiNormal_expectation {d r : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (g h : Fin r → Fin d) :
    inner ℂ ψ (sourceWickBalancedAntiNormalSector μ ε N r
      (fun i => e (g i)) (fun i => e (h i)) ψ) =
      ∑ i : FixedNModeOccupationIndex N d, ∑ j : FixedNModeOccupationIndex N d,
        fixedNReducedMatrix μ e he N ψ i j *
          ∏ k : Fin d, coherentAntiNormalMatrixCoefficient ε
            (fixedNModeOccupation j k) (fixedNModeOccupation i k)
            (occupationWordCount g k) (occupationWordCount h k) := by
  classical
  let s : FixedNModeOccupationIndex N d → SymmetricSector μ N := fun a =>
    husimiDirectJoin μ e N a (fixedNModeCoefficients μ e he N ψ a.1 a.2)
  have hs : (∑ a, s a) = ψ := by
    simpa only [s, husimiDirectJoin] using
      (fixedNState_eq_sum_binomial_occupations μ e he N ψ).symm
  calc
    _ = inner ℂ (∑ a, s a)
        (sourceWickBalancedAntiNormalSector μ ε N r
          (fun i => e (g i)) (fun i => e (h i)) (∑ b, s b)) := by rw [hs]
    _ = ∑ a, ∑ b, inner ℂ (s a)
        (sourceWickBalancedAntiNormalSector μ ε N r
          (fun i => e (g i)) (fun i => e (h i)) (s b)) := by
      rw [map_sum, sum_inner]
      simp_rw [inner_sum]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [s]
      rw [husimi_direct_join_pairing μ ε hε e he]
      rfl

/-- Actual balanced Q2-014 anti-normal moment identity on SAME original psi.
No normalized-state, phase-invariance, occupation-operator or moment premise. -/
theorem fixedNStateHusimiMeasure_balanced_antiNormal_moment {d r : ℕ}
    (ε : ℝ) (hε : 0 < ε) (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (N : ℕ) (ψ : SymmetricSector μ N) (g h : Fin r → Fin d) :
    Integrable (husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h))
        (fixedNStateHusimiMeasure μ e he ε N ψ) ∧
      (∫ z : Fin d → ℂ,
        husimiCoordinateMonomial (occupationWordCount g) (occupationWordCount h) z
        ∂fixedNStateHusimiMeasure μ e he ε N ψ) =
      inner ℂ ψ (sourceWickBalancedAntiNormalSector μ ε N r
        (fun i => e (g i)) (fun i => e (h i)) ψ) := by
  refine ⟨(fixedNStateHusimiMeasure_monomial_moment μ e he ε hε N ψ _ _).1, ?_⟩
  rw [fixedNStateHusimiMeasure_antiNormalMatrixMoment μ e he ε hε N ψ,
    fixedNState_balancedAntiNormal_expectation μ ε hε e he]

end LiebLiniger.FixedPeriod.Quantum
