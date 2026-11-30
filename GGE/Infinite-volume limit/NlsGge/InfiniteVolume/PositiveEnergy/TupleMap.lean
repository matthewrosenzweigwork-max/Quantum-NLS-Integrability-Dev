import NlsGge.InfiniteVolume.PositiveEnergy.TruncationBound
import NlsGge.InfiniteVolume.Fields.Weighted

/-!
# MO-15 (adapter G1, part 1): the reflected integer tuple of a labelled path

Proof-internal helper of `thm:MO-15`.  A labelled path `(n0, p, lab, e)` over a finite set of integer
modes is sent to the integer tuple `(n0, ±lab_0, …, ±lab_{2k-1}, -e) : Fin (2k+2) → ℤ`, the sign
being `+` on up-steps; the map is injective and respects sums, products and absolute frequencies.
-/

set_option autoImplicit false
open scoped ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.Hierarchy.Positive NlsGge.Hierarchy.Positive.FourierWords
open NlsGge.Hierarchy.Positive.WordSymbol

noncomputable section

/-- signed label of path step `r` -/
def sgnLab {S : Finset ℤ} {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → S) (r : Fin (2 * k)) : ℤ :=
  if upAt p r.1 then (lab r : ℤ) else -(lab r : ℤ)

/-- the reflected tuple `(n0, ±lab, -e)` -/
def tup {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) (e : S) :
    Fin (2 * k + 2) → ℤ :=
  Fin.snoc (Fin.cons (n0 : ℤ) (sgnLab p lab) : Fin (2 * k + 1) → ℤ) (-(e : ℤ))

theorem sum_tup {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) (e : S)
    {M : Type*} [AddCommMonoid M] (g : ℤ → M) :
    ∑ i, g (tup p n0 lab e i) = g n0 + ∑ r, g (sgnLab p lab r) + g (-(e : ℤ)) := by
  unfold tup
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]

theorem prod_tup {S : Finset ℤ} {k : ℕ} (p : Paths k) (n0 : S) (lab : Fin (2 * k) → S) (e : S)
    {M : Type*} [CommMonoid M] (g : ℤ → M) :
    ∏ i, g (tup p n0 lab e i) = g n0 * (∏ r, g (sgnLab p lab r)) * g (-(e : ℤ)) := by
  unfold tup
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ]

theorem tup_injective {S : Finset ℤ} {k : ℕ} (p : Paths k) :
    Function.Injective (fun x : S × (Fin (2 * k) → S) × S => tup p x.1 x.2.1 x.2.2) := by
  rintro ⟨n0, lab, e⟩ ⟨n0', lab', e'⟩ h
  simp only at h
  have h0 : (n0 : ℤ) = n0' := by
    have := congrFun h 0
    simpa [tup] using this
  have hl : (e : ℤ) = e' := by
    have := congrFun h (Fin.last _)
    simpa [tup] using this
  have hr : ∀ r : Fin (2 * k), sgnLab p lab r = sgnLab p lab' r := by
    intro r
    have := congrFun h (Fin.castSucc (Fin.succ r))
    simp only [tup, Fin.snoc_castSucc, Fin.cons_succ] at this
    exact this
  refine Prod.ext (Subtype.ext h0) (Prod.ext (funext fun r => Subtype.ext ?_) (Subtype.ext hl))
  show (lab r : ℤ) = lab' r
  have := hr r
  unfold sgnLab at this
  split_ifs at this <;> omega

open NlsGge.InfiniteVolume in
/-- `H(m,n) = (|ξ_m| + ∑_i |ξ_{n_i}|)/2` -/
def tupleH (L : ℝ) (m : ℤ) {N : ℕ} (n : Fin N → ℤ) : ℝ :=
  (|freq L m| + ∑ i, |freq L (n i)|) / 2

theorem tupleH_nonneg (L : ℝ) (m : ℤ) {N : ℕ} (n : Fin N → ℤ) : 0 ≤ tupleH L m n := by
  unfold tupleH; positivity

/-- the momentum-constrained tuple term of the sector sum (path constant `4^k`) -/
def tupleTerm (L : ℝ) (j k : ℕ) (m : ℤ) (β : ℤ → ℝ) (n : Fin (2 * k + 2) → ℤ) : ℝ≥0∞ :=
  if ∑ i, n i = -m then
    ENNReal.ofReal ((4 : ℝ) ^ k * ((2 * j - k).choose k : ℝ) * tupleH L m n ^ (2 * j - 2 * k)) *
      ∏ i, ENNReal.ofReal (β (n i))
  else 0

open NlsGge.InfiniteVolume in
theorem freq_mul (L : ℝ) (a : ℤ) : freq L a = (2 * Real.pi / L) * a := by
  unfold freq; ring

open NlsGge.InfiniteVolume in
theorem freq_neg (L : ℝ) (a : ℤ) : freq L (-a) = -freq L a := by
  unfold freq; push_cast; ring

end

end NlsGge.InfiniteVolume.PositiveEnergy
