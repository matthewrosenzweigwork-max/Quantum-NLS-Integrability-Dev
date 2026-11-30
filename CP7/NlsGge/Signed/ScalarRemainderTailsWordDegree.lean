import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedWord
import Mathlib.Algebra.Polynomial.Roots

/-!
# FP-10 clause (3), entire series: degree structure of the certified word expansion (hard-chain, round 39)

* `wordTerm_smul`: a word term of off-diagonal length `ℓ` is homogeneous of degree `ℓ + 2` under real scaling
  of the coefficient family (certified triple representation `wordTerm_eq_tripleTerm'`; a word without a
  certified triple has zero term for every family, `triple_of_ne_zero`).
* `wordDeg`: the degree-`n` part `A_n = Σ_{x : offLen x + 2 = n, offLen x > 0} wordTerm`.
* `wordSum_smul`: `Σ_{x, offLen > 0} wordTerm(t c) = Σ_{n < 2j+3} t^n A_n(c)`.
* `coeff_eq_of_poly_eq`: real polynomial identity in `t` gives equal coefficients.
-/

set_option autoImplicit false
open scoped ComplexConjugate Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι κ : Type*}

theorem coefR_smul (t : ℝ) (e : ι → ℂ) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (r : Fin (2 * k)) :
    coefR (fun n => (t : ℂ) * e n) p lab r = (t : ℂ) * coefR e p lab r := by
  unfold coefR; split_ifs <;> simp [map_mul, Complex.conj_ofReal]

theorem tripleTerm'_smul [Fintype ι] (L : ℝ) (t : ℝ) (e : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ)
    (b : κ) (n0 : ι) {j k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (v : Fin (2 * j) → Option (Fin (2 * k))) :
    tripleTerm' L (fun n => (t : ℂ) * e n) ξ d qφ b n0 p lab v =
      (t : ℂ) ^ (2 * k + 2) * tripleTerm' L e ξ d qφ b n0 p lab v := by
  unfold tripleTerm'
  simp_rw [coefR_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs : (∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then
      conj ((t : ℂ) * e n) else 0)) = (t : ℂ) *
      ∑ n, (if suffixFrequency (xiOf ξ n0 p lab) (2 * k) + qφ b = ξ n then conj (e n) else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp [map_mul, Complex.conj_ofReal]
  rw [hs]
  ring

theorem wordTerm_smul [Fintype ι] (L : ℝ) (t : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ)
    (j : ℕ) (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι)) :
    wordTerm L (fun n => (t : ℂ) * c n) ξ d qφ j n0 b x =
      (t : ℂ) ^ (offLen x + 2) * wordTerm L c ξ d qφ j n0 b x := by
  have key : ∀ k, offLen x = 2 * k → ∀ (p : Paths k) (lab : Fin (2 * k) → ι)
      (v : Fin (2 * j) → Option (Fin (2 * k))), v ∈ words j k →
      ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1 →
      ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2 →
      wordTerm L (fun n => (t : ℂ) * c n) ξ d qφ j n0 b x =
        (t : ℂ) ^ (offLen x + 2) * wordTerm L c ξ d qφ j n0 b x := by
    intro k hk p lab v hv e1 e2
    rw [wordTerm_eq_tripleTerm' L _ ξ d qφ b n0 p lab v hv x e1 e2,
      wordTerm_eq_tripleTerm' L c ξ d qφ b n0 p lab v hv x e1 e2, tripleTerm'_smul, hk]
  by_cases h1 : wordTerm L (fun n => (t : ℂ) * c n) ξ d qφ j n0 b x = 0
  · by_cases h2 : wordTerm L c ξ d qφ j n0 b x = 0
    · rw [h1, h2, mul_zero]
    · obtain ⟨⟨k, hk⟩, h3⟩ := triple_of_ne_zero L c ξ d qφ j n0 b x h2
      obtain ⟨p, lab, v, hv, e1, e2⟩ := h3 k hk
      exact key k hk p lab v hv e1 e2
  · obtain ⟨⟨k, hk⟩, h3⟩ := triple_of_ne_zero L _ ξ d qφ j n0 b x h1
    obtain ⟨p, lab, v, hv, e1, e2⟩ := h3 k hk
    exact key k hk p lab v hv e1 e2

/-- the degree-`n` part of the off-diagonal word sum for fixed `(n0, b)` -/
def wordDeg [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ)
    (n : ℕ) : ℂ :=
  ∑ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) =>
    0 < offLen x ∧ offLen x + 2 = n), wordTerm L c ξ d qφ j n0 b x

theorem wordSum_smul [Fintype ι] (L : ℝ) (t : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ)
    (j : ℕ) (n0 : ι) (b : κ) :
    ∑ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
        wordTerm L (fun n => (t : ℂ) * c n) ξ d qφ j n0 b x =
      ∑ n ∈ Finset.range (2 * j + 3), (t : ℂ) ^ n * wordDeg L c ξ d qφ j n0 b n := by
  simp_rw [wordTerm_smul]
  have hmaps : ∀ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) =>
      0 < offLen x), offLen x + 2 ∈ Finset.range (2 * j + 3) := fun x _ => by
    have := offLen_le x; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold wordDeg
  rw [Finset.mul_sum, Finset.filter_filter]
  exact Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2.2]

/-- a word of odd or out-of-range degree contributes nothing -/
theorem wordDeg_eq_zero [Fintype ι] (L : ℝ) (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ)
    (j : ℕ) (n0 : ι) (b : κ) (n : ℕ) (hn : ∀ k, 1 ≤ k → k ≤ j → n ≠ 2 * k + 2) :
    wordDeg L c ξ d qφ j n0 b n = 0 := by
  unfold wordDeg
  refine Finset.sum_eq_zero fun x hx => ?_
  obtain ⟨hpos, hlen⟩ := (Finset.mem_filter.1 hx).2
  by_contra h
  obtain ⟨⟨k, hk⟩, -⟩ := triple_of_ne_zero L c ξ d qφ j n0 b x h
  have hle := offLen_le x
  exact hn k (by omega) (by omega) (by omega)

end

end FourierWords
end NlsGge.Hierarchy.Positive

namespace NlsGge.Signed.Periodic.ScalarTails

open Polynomial in
/-- equal real polynomial functions have equal coefficients -/
theorem coeff_eq_of_poly_eq {N : ℕ} (a b : ℕ → ℝ)
    (h : ∀ t : ℝ, ∑ n ∈ Finset.range N, a n * t ^ n = ∑ n ∈ Finset.range N, b n * t ^ n)
    (n : ℕ) (hn : n < N) : a n = b n := by
  set P : ℝ[X] := ∑ m ∈ Finset.range N, C (a m - b m) * X ^ m with hP
  have hP0 : P = 0 := by
    apply Polynomial.funext
    intro t
    simp only [hP, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X, eval_zero, sub_mul,
      Finset.sum_sub_distrib, h t, sub_self]
  have hc := congrArg (fun Q : ℝ[X] => Q.coeff n) hP0
  simp only [hP, finset_sum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero,
    coeff_zero] at hc
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hn)] at hc
  linarith

end NlsGge.Signed.Periodic.ScalarTails
