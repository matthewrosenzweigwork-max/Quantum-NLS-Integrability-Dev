import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Embed
import LiebLiniger.FixedPeriod.Atomic.Q2.LLFP_Q2_004Gauss

/-! LLFP-Q2-004, step 3: frame coordinates and the pointwise coherent pairing of the
character with a pair of d-mode exponential vectors. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace LiebLiniger.FixedPeriod.Quantum
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] [IsFiniteMeasure μ]

private instance q2004PairNormedSpace {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    NormedSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

private instance q2004PairInnerProduct {d : ℕ} (e : Fin d → Lp ℂ 2 μ) :
    InnerProductSpace ℂ (IntrinsicFiniteModeFock μ e) := inferInstance

/-- The embedding C^d -> PH, z -> sum_j z_j e_j. -/
def q2004ModeVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (z : Fin d → ℂ) : oneParticleModeSpace μ e :=
  ⟨∑ j, z j • e j, by
    apply Submodule.sum_mem
    intro j hj
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))⟩

/-- The character e^{2 i Re <f, z>} of the source (z read in PH through the frame). -/
def q2004Character {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (f : Lp ℂ 2 μ) (z : Fin d → ℂ) : ℂ :=
  Complex.exp (2 * Complex.I *
    (((inner ℂ f (q2004ModeVector μ e z : Lp ℂ 2 μ)).re : ℝ) : ℂ))

omit [IsFiniteMeasure μ] in
theorem q2004_expand {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (u : oneParticleModeSpace μ e) :
    (u : Lp ℂ 2 μ) = ∑ j, inner ℂ (e j) (u : Lp ℂ 2 μ) • e j := by
  obtain ⟨u, hu⟩ := u
  change u = ∑ j, inner ℂ (e j) u • e j
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    have hi : ∀ j, inner ℂ (e j) (e i) = if j = i then (1 : ℂ) else 0 := by
      intro j
      exact orthonormal_iff_ite.mp he j i
    simp only [hi, ite_smul, one_smul, zero_smul]
    simp
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
    rw [← hx, ← hy]
  | smul c x _ hx =>
    simp only [inner_smul_right, mul_smul, ← Finset.smul_sum]
    rw [← hx]

omit [IsFiniteMeasure μ] in
theorem q2004_inner_expand {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (u w : oneParticleModeSpace μ e) :
    inner ℂ (u : Lp ℂ 2 μ) (w : Lp ℂ 2 μ) =
      ∑ j, (starRingEnd ℂ) (inner ℂ (e j) (u : Lp ℂ 2 μ)) * inner ℂ (e j) (w : Lp ℂ 2 μ) := by
  conv_lhs => rw [q2004_expand μ e he w]
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, ← inner_conj_symm (u : Lp ℂ 2 μ) (e j)]
  ring

omit [IsFiniteMeasure μ] in
theorem q2004_inner_modeVector {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (u : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    inner ℂ u (q2004ModeVector μ e z : Lp ℂ 2 μ) =
      ∑ j, z j * (starRingEnd ℂ) (inner ℂ (e j) u) := by
  change inner ℂ u (∑ j, z j • e j) = _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right, ← inner_conj_symm u (e j)]

omit [IsFiniteMeasure μ] in
theorem q2004_inner_modeVector_left {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (u : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    inner ℂ (q2004ModeVector μ e z : Lp ℂ 2 μ) u =
      ∑ j, (starRingEnd ℂ) (z j) * inner ℂ (e j) u := by
  change inner ℂ (∑ j, z j • e j) u = _
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_left]

omit [IsFiniteMeasure μ] in
theorem q2004Character_eq {d : ℕ} (e : Fin d → Lp ℂ 2 μ) (he : Orthonormal ℂ e)
    (f : Lp ℂ 2 μ) (z : Fin d → ℂ) :
    q2004Character μ e f z = Complex.exp (∑ j, Complex.I *
      ((starRingEnd ℂ) (inner ℂ (e j) f) * z j + inner ℂ (e j) f * (starRingEnd ℂ) (z j))) := by
  unfold q2004Character
  congr 1
  set a : ℂ := inner ℂ f (q2004ModeVector μ e z : Lp ℂ 2 μ) with ha
  have h1 : a = ∑ j, z j * (starRingEnd ℂ) (inner ℂ (e j) f) := q2004_inner_modeVector μ e he f z
  have h2 : (a.re : ℂ) = (a + (starRingEnd ℂ) a) / 2 := by
    rw [Complex.add_conj]; push_cast; ring
  have key : ∀ A B : ℂ, 2 * Complex.I * ((A + B) / 2) = Complex.I * (A + B) := by
    intro A B; ring
  rw [h2, h1, map_sum, key, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, Complex.conj_conj]
  ring

theorem q2004_inclusion_inner_exponential {d : ℕ} (e : Fin d → Lp ℂ 2 μ)
    (u w : oneParticleModeSpace μ e) :
    inner ℂ (intrinsicModeExponentialVector μ e u) (intrinsicModeExponentialVector μ e w) =
      Complex.exp (inner ℂ (u : Lp ℂ 2 μ) (w : Lp ℂ 2 μ)) := by
  rw [← (q2004Inclusion μ e).inner_map_map, q2004Inclusion_exponential,
    q2004Inclusion_exponential, exponentialVector_inner]

end LiebLiniger.FixedPeriod.Quantum
end
