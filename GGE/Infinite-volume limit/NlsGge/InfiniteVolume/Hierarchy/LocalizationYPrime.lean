import Mathlib

/-! CP7 HI-14 (static): the generic modified-energy identity.  In a real inner product space `E` (in the application: smooth
compactly supported complex functions with the real `L²` pairing `Re ∫ ḡ f`), let `A t` be symmetric, `J` skew, and
`f_t = J (A f) + F`.  Then `y = ⟨A f, f⟩ + M ‖f‖²` satisfies
`y' = ⟨A' f, f⟩ + M ⟨f, (J A − A J) f⟩ + 2 ⟨(A + M) f, F⟩`  (source: proof of `lemma:HI-14`; the term `2⟨A f, J A f⟩` vanishes). -/
set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
namespace NlsGge.InfiniteVolume.Hierarchy

theorem modified_energy_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A A' : ℝ → E → E) (J : E → E) (f F : ℝ → E) (M : ℝ) (t : ℝ)
    (hAsymm : ∀ u v : E, ⟪A t u, v⟫ = ⟪u, A t v⟫)
    (hJskew : ∀ u v : E, ⟪J u, v⟫ = -⟪u, J v⟫)
    (hf : HasDerivAt f (J (A t (f t)) + F t) t)
    (hAf : HasDerivAt (fun s => A s (f s)) (A' t (f t) + A t (J (A t (f t)) + F t)) t) :
    HasDerivAt (fun s => ⟪A s (f s), f s⟫ + M * ⟪f s, f s⟫)
      (⟪A' t (f t), f t⟫ + M * ⟪f t, J (A t (f t)) - A t (J (f t))⟫ +
        2 * ⟪A t (f t) + M • f t, F t⟫) t := by
  have h1 := hAf.inner ℝ hf
  have h2 := (hf.inner ℝ hf).const_mul M
  have h3 := h1.add h2
  refine h3.congr_deriv ?_
  set v := f t with hv
  set Av := A t v with hAv
  set Fv := F t with hFv
  -- symmetric: ⟪A (JAv + F), v⟫ = ⟪JAv + F, Av⟫
  have e1 : ⟪A t (J Av + Fv), v⟫ = ⟪J Av + Fv, Av⟫ := hAsymm _ _
  have e2 : ⟪Av, J Av⟫ = 0 := by
    have := hJskew Av Av
    rw [real_inner_comm] at this
    linarith
  have e3 : ⟪v, J Av⟫ = -⟪v, A t (J v)⟫ := by
    have h1 := hJskew v Av
    have h2 := hAsymm (J v) v
    have h3 := real_inner_comm (A t (J v)) v
    linarith
  rw [inner_add_left (A' t v) (A t (J Av + Fv)) v, e1]
  simp only [inner_add_left, inner_add_right, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  have c4 : ⟪J Av, Av⟫ = 0 := by rw [real_inner_comm]; exact e2
  have c5 : ⟪Fv, Av⟫ = ⟪Av, Fv⟫ := real_inner_comm _ _
  have c6 : ⟪Fv, v⟫ = ⟪v, Fv⟫ := real_inner_comm _ _
  have c9 : ⟪J Av, v⟫ = ⟪v, J Av⟫ := real_inner_comm _ _
  have e3' : ⟪v, A t (J v)⟫ = -⟪v, J Av⟫ := by linarith
  rw [c9, c6, c5, c4, e2, e3']
  ring

#print axioms modified_energy_deriv

end NlsGge.InfiniteVolume.Hierarchy
