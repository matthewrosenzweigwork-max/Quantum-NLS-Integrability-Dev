import LiebLiniger.FixedPeriod.Quantum.WeylUnitary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # LLFP-G-005: the Weyl product phase

Source: `fld:eq:Weyl` (`B_ε(f) = exp(i√ε[a†(f)+a(f)])`, frozen manuscript lines 130-132) and the
display following `fld:eq:traceidentity` (lines 1226-1230): in the source's convention
`B_ε(f)B_ε(g) = exp(-iε Im⟨f,g⟩) B_ε(f+g)`, and iterating this gives the finite product law.

`B_ε(f)` is the accepted bounded Weyl operator `exponentialWeyl μ ε f = weylOperator μ (√ε) f`
(Q0-003), and its two-factor law is the accepted Q0-004 theorem `exponentialWeyl_mul`. That theorem
carries the phase `exp(-I t² Im⟨f,g⟩)` at `t = √ε`. Since `(√ε)² = ε` for `ε ≥ 0`, the phase is
exactly `exp(-I ε Im⟨f,g⟩)`, which is the source phase. No sign or factor bridge is needed.
The inner product is conjugate-linear in its first slot, as in the source's `a(f)` convention.

Scope: `0 ≤ ε` is the domain of the accepted definition, since `√ε` is only meaningful there. The
source's coupling is positive, so the statement covers it. For `ε < 0`, `√ε = 0` and the definition
gives the identity, so no claim is made there.

Main results (all for an arbitrary finite σ-finite measure μ on `X`, `H = Lp ℂ 2 μ`):
* `llfpG005_pair`: the two-factor law.
* `llfpG005_list_product`: for `f : Fin r → H`, the ordered product of the `r` Weyl operators equals
  `exp(-iε Σ_{a<b} Im⟨f_a,f_b⟩) • B_ε(Σ_a f_a)`.
* `llfpG005_physicalCircle_list`: the same on the physical circle with its length measure. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace LiebLiniger.FixedPeriod.Quantum

variable {X : Type} [MeasurableSpace X] (μ : Measure X)
  [SigmaFinite μ] [IsFiniteMeasure μ]
local notation "H" => Lp ℂ 2 μ

/-- **Pair law (G-005, two factors).** `B_ε(f)B_ε(g) = exp(-iε Im⟨f,g⟩) B_ε(f+g)`. -/
theorem llfpG005_pair (ε : ℝ) (hε : 0 ≤ ε) (f g : H) :
    exponentialWeyl μ ε f * exponentialWeyl μ ε g =
      Complex.exp (-Complex.I * (ε : ℂ) * ((inner ℂ f g).im : ℂ)) •
        exponentialWeyl μ ε (f + g) :=
  exponentialWeyl_mul μ ε hε f g

/-- The empty-sum Weyl operator is the identity: `B_ε(0) = 1`. -/
theorem llfpG005_zero (ε : ℝ) : exponentialWeyl μ ε (0 : H) = 1 := by
  unfold exponentialWeyl
  exact weylOperator_zero μ (Real.sqrt ε)

/-- Scalars pull out of a product of bounded operators on the right factor. -/
theorem llfpG005_mul_smul_comm (c : ℂ) (A B : FockSpace μ →L[ℂ] FockSpace μ) :
    A * (c • B) = c • (A * B) := by
  ext ψ
  simp

/-- Two nested scalar multiples of a bounded operator, with the exponent known to add. -/
theorem llfpG005_scalar_comb (x y z : ℂ) (T T' : FockSpace μ →L[ℂ] FockSpace μ)
    (h : z = x + y) (hT : T = T') :
    Complex.exp x • (Complex.exp y • T) = Complex.exp z • T' := by
  have e : Complex.exp x * Complex.exp y = Complex.exp z := by
    rw [← Complex.exp_add, h]
  subst hT
  exact (smul_smul _ _ _).trans (congrArg (fun c : ℂ => c • T) e)

/-- Peeling off the first index: the ordered phase of `f_0, ..., f_r` splits as the phase of
`f_0` against the later vectors plus the ordered phase of the tail. -/
theorem llfpG005_phase_cons {r : ℕ} (f : Fin (r + 1) → H) :
    (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a < b then (inner ℂ (f a) (f b)).im else 0) =
      (∑ b : Fin r, (inner ℂ (f 0) (f b.succ)).im) +
        ∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a.succ) (f b.succ)).im else 0 := by
  simp [Fin.sum_univ_succ, Fin.succ_lt_succ_iff]

/-- Bilinearity of `Im⟨·,·⟩` in the second slot, for a finite sum. -/
theorem llfpG005_im_inner_sum {r : ℕ} (f : H) (g : Fin r → H) :
    (inner ℂ f (∑ b : Fin r, g b)).im = ∑ b : Fin r, (inner ℂ f (g b)).im := by
  rw [inner_sum, Complex.im_sum]

/-- The exponent of the full phase, written as a sum of the head term and the tail term, in `ℂ`. -/
theorem llfpG005_phase_arg {r : ℕ} (ε : ℝ) (f : Fin (r + 1) → H) :
    -Complex.I * (ε : ℂ) * ((∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ) =
      -Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a.succ) (f b.succ)).im else 0 : ℝ) : ℂ) +
      -Complex.I * (ε : ℂ) * ((inner ℂ (f 0) (∑ b : Fin r, f b.succ)).im : ℂ) := by
  rw [llfpG005_phase_cons μ f,
    llfpG005_im_inner_sum μ (f 0) (fun b : Fin r => f b.succ), ← mul_add, Complex.ofReal_add]
  ring

/-- **G-005 (finite products).** For `f : Fin r → H` and `ε ≥ 0`, the ordered product of the Weyl
operators satisfies `B_ε(f_0) ⋯ B_ε(f_{r-1}) = exp(-iε Σ_{a<b} Im⟨f_a,f_b⟩) B_ε(Σ_a f_a)`. -/
theorem llfpG005_list_product (ε : ℝ) (hε : 0 ≤ ε) (r : ℕ) (f : Fin r → H) :
    (List.ofFn fun a => exponentialWeyl μ ε (f a)).prod =
      Complex.exp (-Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ)) •
        exponentialWeyl μ ε (∑ a : Fin r, f a) := by
  induction r with
  | zero => simp [llfpG005_zero]
  | succ r ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    have hB : exponentialWeyl μ ε (∑ a : Fin (r + 1), f a) =
        exponentialWeyl μ ε (f 0 + ∑ b : Fin r, f b.succ) :=
      congrArg (exponentialWeyl μ ε) (Fin.sum_univ_succ f)
    rw [ih fun a => f a.succ, llfpG005_mul_smul_comm,
      llfpG005_pair μ ε hε (f 0) (∑ b : Fin r, f b.succ)]
    exact llfpG005_scalar_comb μ _ _ _ _ _ (llfpG005_phase_arg μ ε f) hB.symm

/-- The two-factor law as the statement `B_ε(f)B_ε(g) = e^{-iε Im⟨f,g⟩} B_ε(f+g)` on the physical
circle `ℝ/Lℤ` with its unnormalised length measure. -/
theorem llfpG005_physicalCircle_pair (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 ≤ ε)
    (f g : Lp ℂ 2 (volume : Measure (AddCircle L))) :
    exponentialWeyl (volume : Measure (AddCircle L)) ε f *
        exponentialWeyl (volume : Measure (AddCircle L)) ε g =
      Complex.exp (-Complex.I * (ε : ℂ) * ((inner ℂ f g).im : ℂ)) •
        exponentialWeyl (volume : Measure (AddCircle L)) ε (f + g) :=
  llfpG005_pair (volume : Measure (AddCircle L)) ε hε f g

/-- The finite-product law on the physical circle `ℝ/Lℤ`. -/
theorem llfpG005_physicalCircle_list (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 ≤ ε) (r : ℕ)
    (f : Fin r → Lp ℂ 2 (volume : Measure (AddCircle L))) :
    (List.ofFn fun a => exponentialWeyl (volume : Measure (AddCircle L)) ε (f a)).prod =
      Complex.exp (-Complex.I * (ε : ℂ) * ((∑ a : Fin r, ∑ b : Fin r,
          if a < b then (inner ℂ (f a) (f b)).im else 0 : ℝ) : ℂ)) •
        exponentialWeyl (volume : Measure (AddCircle L)) ε (∑ a : Fin r, f a) :=
  llfpG005_list_product (volume : Measure (AddCircle L)) ε hε r f

end LiebLiniger.FixedPeriod.Quantum
