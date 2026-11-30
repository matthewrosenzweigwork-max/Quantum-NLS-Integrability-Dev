import NlsGge.InfiniteVolume.PositiveEnergy.WordExpansionBound

/-!
# MO-15 adapters (A2, k = 0 sector): the all-diagonal words give `∫₀ᴸ φ |u^{(j)}|²`
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

theorem iteratedDeriv_fourierSeries {ι : Type*} [Fintype ι] (c : ι → ℂ) (ξ : ι → ℝ) (j : ℕ) :
    iteratedDeriv j (fourierSeries c ξ) =
      fun x => ∑ n, c n * (Complex.I * (ξ n : ℂ)) ^ j * planeWave (ξ n) x := by
  induction j with
  | zero => funext x; simp [fourierSeries]
  | succ j ih =>
      rw [iteratedDeriv_succ, ih]
      funext x
      have h : HasDerivAt (fun x => ∑ n, c n * (Complex.I * (ξ n : ℂ)) ^ j * planeWave (ξ n) x)
          (∑ n, c n * (Complex.I * (ξ n : ℂ)) ^ j *
            (Complex.I * (ξ n : ℂ) * planeWave (ξ n) x)) x :=
        HasDerivAt.fun_sum fun n _ => (hasDerivAt_planeWave (ξ n) x).const_mul _
      rw [h.deriv]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring

theorem evalL_replicate_none {ι : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (m : ℕ) (g : ℕ) (a : ℂ) (q : ℝ) :
    evalL c ξ (List.replicate m none) (some (g, a, q)) =
      some (g, (((-(q / ((g : ℝ) + 1)) : ℝ) : ℂ)) ^ m * a, q) := by
  induction m generalizing a with
  | zero => simp [evalL]
  | succ m ih =>
      rw [List.replicate_succ, evalL_cons]
      show evalL c ξ (List.replicate m none) (some (g, _, q)) = _
      rw [ih]
      simp only [pow_succ]
      congr 2
      ring

/-- term of the all-diagonal word pair -/
theorem wordTerm_allNone {ι κ : Type*} [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) :
    wordTerm L c ξ d qφ j n0 b ((fun _ => none), (fun _ => none)) =
      (L : ℂ) * (((-(ξ n0 + qφ b) : ℝ) : ℂ) ^ j * (d b * (((-ξ n0 : ℝ) : ℂ) ^ j * c n0))) *
        ∑ n, (if ξ n0 + qφ b = ξ n then conj (c n) else 0) := by
  unfold wordTerm
  simp only [List.ofFn_const]
  rw [evalL_replicate_none]
  simp only [mulState, Option.map_some]
  rw [evalL_replicate_none]
  simp [statePair]

theorem integral_sum_planeWave {α : Type*} (s : Finset α) (a : α → ℂ) (θ : α → ℝ) {L : ℝ}
    (hL : 0 < L) (hθ : ∀ i, OnLattice L (θ i)) :
    ∫ x in (0 : ℝ)..L, ∑ i ∈ s, a i * planeWave (θ i) x =
      ∑ i ∈ s, a i * (if θ i = 0 then (L : ℂ) else 0) := by
  rw [intervalIntegral.integral_finset_sum (f := fun i x => a i * planeWave (θ i) x) (fun i _ =>
    (continuous_const.mul (contDiff_planeWave _).continuous).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_planeWave_lattice hL (hθ i)]

theorem normSq_cast (z : ℂ) : (((‖z‖ ^ 2 : ℝ)) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.sq_norm]

/-- the diagonal sector, as an integral; the index is `(conj index, field index, b)` -/
theorem integral_phi_sq_fourier {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ι → ℂ) (ξ : ι → ℝ)
    (d : κ → ℂ) (qφ : κ → ℝ) {L : ℝ} (hL : 0 < L) (hξ : ∀ n, OnLattice L (ξ n))
    (hq : ∀ b, OnLattice L (qφ b)) {φ : ℝ → ℝ}
    (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) :
    ((∫ x in (0 : ℝ)..L, φ x * ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ t : ι × ι × κ,
        (d t.2.2 * (c t.2.1 * (Complex.I * (ξ t.2.1 : ℂ)) ^ j) *
          (conj (c t.1) * conj ((Complex.I * (ξ t.1 : ℂ)) ^ j))) *
          (if qφ t.2.2 + ξ t.2.1 + -ξ t.1 = 0 then (L : ℂ) else 0) := by
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ x : ℝ, (((φ x * ‖iteratedDeriv j (fourierSeries c ξ) x‖ ^ 2 : ℝ)) : ℂ) =
      ∑ t : ι × ι × κ,
        (d t.2.2 * (c t.2.1 * (Complex.I * (ξ t.2.1 : ℂ)) ^ j) *
          (conj (c t.1) * conj ((Complex.I * (ξ t.1 : ℂ)) ^ j))) *
          planeWave (qφ t.2.2 + ξ t.2.1 + -ξ t.1) x := by
    intro x
    rw [Complex.ofReal_mul, hφd, normSq_cast, iteratedDeriv_fourierSeries]
    simp only [map_sum, map_mul, conj_planeWave, Fintype.sum_prod_type, Finset.sum_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
      Finset.sum_congr rfl fun b _ => ?_
    simp only [planeWave_add]
    ring
  simp_rw [hpt]
  exact integral_sum_planeWave (Finset.univ : Finset (ι × ι × κ))
    (fun t => d t.2.2 * (c t.2.1 * (Complex.I * (ξ t.2.1 : ℂ)) ^ j) *
          (conj (c t.1) * conj ((Complex.I * (ξ t.1 : ℂ)) ^ j)))
    (fun t : ι × ι × κ => qφ t.2.2 + ξ t.2.1 + -ξ t.1) hL
    (fun t => ((hq _).add (hξ _)).add (hξ _).neg)

end

end FourierWords
end NlsGge.Hierarchy.Positive
