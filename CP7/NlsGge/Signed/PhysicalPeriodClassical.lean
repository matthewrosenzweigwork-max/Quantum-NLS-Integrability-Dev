import NlsGge.NLS38.ClassicalSolution38

/-! Physical-period scaling of the literal classical-solution conclusion of NLS38.
All four joint continuities, all three derivative identities, the cubic PDE,
and periodicity of both the field and its first spatial derivative are retained. -/
set_option autoImplicit false
noncomputable section
namespace NlsGge.Signed.Periodic

/-- Scalar chain rule used for space and time scaling. -/
theorem hasDerivAt_const_mul_comp_div (f : ℝ → ℂ) (f' a : ℂ) (b x : ℝ)
    (hf : HasDerivAt f f' (x / b)) :
    HasDerivAt (fun y => a * f (y / b)) (a * ((b : ℂ)⁻¹ * f')) x := by
  have hd := (hf.scomp x ((hasDerivAt_id x).div_const b)).const_mul a
  simpa only [Function.comp_def, id_eq, one_div, Complex.real_smul, Complex.ofReal_inv] using hd

/-- Transport any unit-period classical cubic NLS solution to physical period `L`.
This is a generic implication between the explicit classical-solution conditions,
not an assumption that the NLS38 flow solves the equation. -/
theorem classical_period_scaling (L : ℝ) (hL : 0 < L)
    (U Ux Uxx Ut : ℝ → ℝ → ℂ)
    (hU : Continuous (Function.uncurry U))
    (hUx : Continuous (Function.uncurry Ux))
    (hUxx : Continuous (Function.uncurry Uxx))
    (hUt : Continuous (Function.uncurry Ut))
    (hdx : ∀ t x, HasDerivAt (U t) (Ux t x) x)
    (hdxx : ∀ t x, HasDerivAt (Ux t) (Uxx t x) x)
    (hdt : ∀ t x, HasDerivAt (fun s => U s x) (Ut t x) t)
    (hpde : ∀ t x, Complex.I * Ut t x =
      -Uxx t x + 2 * ((‖U t x‖ ^ 2 : ℝ) : ℂ) * U t x)
    (hper : ∀ t x, U t (x + 1) = U t x ∧ Ux t (x + 1) = Ux t x) :
    let V : ℝ → ℝ → ℂ := fun t x => (L : ℂ)⁻¹ * U (t / L ^ 2) (x / L)
    ∃ Vx Vxx Vt : ℝ → ℝ → ℂ,
      Continuous (Function.uncurry V) ∧ Continuous (Function.uncurry Vx) ∧
      Continuous (Function.uncurry Vxx) ∧ Continuous (Function.uncurry Vt) ∧
      (∀ t x, HasDerivAt (V t) (Vx t x) x) ∧
      (∀ t x, HasDerivAt (Vx t) (Vxx t x) x) ∧
      (∀ t x, HasDerivAt (fun s => V s x) (Vt t x) t) ∧
      (∀ t x, Complex.I * Vt t x =
        -Vxx t x + 2 * ((‖V t x‖ ^ 2 : ℝ) : ℂ) * V t x) ∧
      (∀ t x, V t (x + L) = V t x ∧ Vx t (x + L) = Vx t x) := by
  dsimp only
  let Vx : ℝ → ℝ → ℂ := fun t x => (L : ℂ)⁻¹ ^ 2 * Ux (t / L ^ 2) (x / L)
  let Vxx : ℝ → ℝ → ℂ := fun t x => (L : ℂ)⁻¹ ^ 3 * Uxx (t / L ^ 2) (x / L)
  let Vt : ℝ → ℝ → ℂ := fun t x => (L : ℂ)⁻¹ ^ 3 * Ut (t / L ^ 2) (x / L)
  have hc (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F)) (a : ℂ) :
      Continuous (Function.uncurry (fun t x => a * F (t / L ^ 2) (x / L))) :=
    continuous_const.mul (hF.comp ((continuous_fst.div_const _).prodMk
      (continuous_snd.div_const _)))
  refine ⟨Vx, Vxx, Vt, hc U hU _, hc Ux hUx _, hc Uxx hUxx _, hc Ut hUt _, ?_, ?_, ?_, ?_, ?_⟩
  · intro t x
    have hd := hasDerivAt_const_mul_comp_div (U (t / L ^ 2)) _ (L : ℂ)⁻¹ L x
      (hdx (t / L ^ 2) (x / L))
    convert hd using 1
    dsimp only [Vx]
    ring
  · intro t x
    have hd := hasDerivAt_const_mul_comp_div (Ux (t / L ^ 2)) _ ((L : ℂ)⁻¹ ^ 2) L x
      (hdxx (t / L ^ 2) (x / L))
    convert hd using 1
    dsimp only [Vx, Vxx]
    ring
  · intro t x
    have hd := hasDerivAt_const_mul_comp_div (fun s => U s (x / L)) _ (L : ℂ)⁻¹ (L ^ 2) t
      (hdt (t / L ^ 2) (x / L))
    convert hd using 1
    dsimp only [Vt]
    rw [Complex.ofReal_pow, inv_pow]
    ring
  · intro t x
    dsimp only [Vt, Vxx]
    have hn : ‖(L : ℂ)⁻¹ * U (t / L ^ 2) (x / L)‖ ^ 2 =
        L⁻¹ ^ 2 * ‖U (t / L ^ 2) (x / L)‖ ^ 2 := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, mul_pow]
    rw [hn]
    have hp := hpde (t / L ^ 2) (x / L)
    push_cast at hp ⊢
    linear_combination (L : ℂ)⁻¹ ^ 3 * hp
  · intro t x
    have hx : (x + L) / L = x / L + 1 := by rw [add_div, div_self hL.ne']
    dsimp only [Vx]
    rw [hx, (hper (t / L ^ 2) (x / L)).1, (hper (t / L ^ 2) (x / L)).2]
    exact ⟨rfl, rfl⟩

/-- The actual NLS38 classical flow, scaled to any positive physical period.
The only data hypothesis is the original `h³` membership from NLS38. -/
theorem classical_solution_physical_period (L : ℝ) (hL : 0 < L) (z : ℤ → ℂ)
    (hz : z ∈ NlsGge.Birkhoff.seqSobolev38 ((3 : ℕ) : ℝ)) :
    let V : ℝ → ℝ → ℂ := fun t x => (L : ℂ)⁻¹ *
      NlsGge.NLS38.serU (NlsGge.NLS38.nlsFlowSeq (t / L ^ 2) z) (x / L)
    ∃ Vx Vxx Vt : ℝ → ℝ → ℂ,
      Continuous (Function.uncurry V) ∧ Continuous (Function.uncurry Vx) ∧
      Continuous (Function.uncurry Vxx) ∧ Continuous (Function.uncurry Vt) ∧
      (∀ t x, HasDerivAt (V t) (Vx t x) x) ∧
      (∀ t x, HasDerivAt (Vx t) (Vxx t x) x) ∧
      (∀ t x, HasDerivAt (fun s => V s x) (Vt t x) t) ∧
      (∀ t x, Complex.I * Vt t x =
        -Vxx t x + 2 * ((‖V t x‖ ^ 2 : ℝ) : ℂ) * V t x) ∧
      (∀ t x, V t (x + L) = V t x ∧ Vx t (x + L) = Vx t x) := by
  obtain ⟨Ux, Uxx, Ut, hU, hUx, hUxx, hUt, hdx, hdxx, hdt, hpde, hper⟩ :=
    NlsGge.NLS38.classical_solution z hz
  exact classical_period_scaling L hL _ Ux Uxx Ut hU hUx hUxx hUt hdx hdxx hdt hpde hper

end NlsGge.Signed.Periodic
