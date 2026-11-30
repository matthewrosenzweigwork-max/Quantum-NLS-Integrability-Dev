import NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgCoef
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint
import NlsGge.InfiniteVolume.Hierarchy.LocalizationModelOps

/-!
# HI-14: formal self-adjointness of the averaged linearization (hard-chain, round 65)

`avg_selfAdjoint`: for smooth `q, r` and smooth compactly supported `f, g`,
`Re ∫ ḡ · L_{q,r} f = Re ∫ f̄ · L_{q,r} g`, `L_{q,r} = ∫₀¹ D(iP_j)(r + θ(q−r)) dθ` (`avgLinearization`).
Proof: θ-Fubini (static's `fubini_unit`) reduces to the single linearizations along `baseθ q r θ`, which are formally
self-adjoint by static's `linearized_selfAdjoint_unconditional` (on an interval containing both supports).

`opSC_Cbar_symm` is the `hAsymm` hypothesis of `modified_energy_deriv` on the model space for
`A_L = hiOperator j (Cbar (Ncanon j) q r)` (= `avgLinearization j q r`, static's `avgLinearization_eq_hiOperator_Cbar`).
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ContDiff ComplexConjugate RealInnerProductSpace

namespace NlsGge.InfiniteVolume.Hierarchy

open LocalizationModel

theorem exists_support_radius {f g : ℝ → ℂ} (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 < R ∧ tsupport f ⊆ Ioo (-R) R ∧ tsupport g ⊆ Ioo (-R) R := by
  obtain ⟨R, hR⟩ := (hf.isCompact.union hg.isCompact).isBounded.subset_closedBall 0
  have key : ∀ x, x ∈ tsupport f ∪ tsupport g → x ∈ Ioo (-(|R| + 1)) (|R| + 1) := fun x hx => by
    have h1 := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    have h2 := le_abs_self R
    rw [mem_Ioo, ← abs_lt]; linarith
  exact ⟨|R| + 1, by positivity, fun x hx => key x (Or.inl hx), fun x hx => key x (Or.inr hx)⟩

theorem integral_eq_intervalIntegral_of_vanish {h : ℝ → ℂ} {R : ℝ} (hR : 0 < R)
    (hv : ∀ x, x ∉ Ioo (-R) R → h x = 0) : ∫ x, h x = ∫ x in (-R)..R, h x := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    hv x fun h' => hx (Ioo_subset_Ioc_self h')).symm

/-- the averaged pairing is the `θ`-average of the single pairings -/
theorem avg_pairing_eq (j : ℕ) {q r f g : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) :
    (∫ x, conj (g x) * avgLinearization j q r f x).re =
      ∫ θ in (0 : ℝ)..1, (∫ x, conj (g x) * linearizedGenerator j (baseθ q r θ) f x).re := by
  obtain ⟨-, -, hsm, hbr⟩ := Ncanon_spec j
  set N := Ncanon j with hNdef
  set Φ : ℝ → ℝ → ℝ := fun θ x => (conj (g x) * hiOperator j (linCoef N (baseθ q r θ)) f x).re with hΦ
  have hΦc : Continuous (fun p : ℝ × ℝ => Φ p.1 p.2) :=
    Complex.continuous_re.comp ((Complex.continuous_conj.comp (hg.continuous.comp continuous_snd)).mul
      (continuous_hiOperator_baseθ j N hq hr hf))
  have hsupp : ∀ θ x, x ∉ tsupport g → Φ θ x = 0 := by
    intro θ x hx
    simp [hΦ, image_eq_zero_of_notMem_tsupport hx]
  -- integrability of the averaged integrand
  have hAc : Continuous (fun x => avgLinearization j q r f x) := by
    have : (fun x => avgLinearization j q r f x) = hiOperator j (Cbar (Ncanon j) q r) f :=
      funext fun x => avgLinearization_eq_hiOperator_Cbar j hq hr hf x
    rw [this]
    exact (LocalizationModel.hiOperator_smooth j (Cbar_smooth (Ncanon j) hq hr) hf).continuous
  have hint : Integrable (fun x => conj (g x) * avgLinearization j q r f x) :=
    ((Complex.continuous_conj.comp hg.continuous).mul hAc).integrable_of_hasCompactSupport (μ := volume)
      ((hgc.comp_left (g := fun z : ℂ => conj z) (map_zero _)).mul_right)
  -- pointwise identity
  have hid : ∀ x, (conj (g x) * avgLinearization j q r f x).re = ∫ θ in (0 : ℝ)..1, Φ θ x := by
    intro x
    have hAθ : Continuous (fun θ : ℝ => hiOperator j (linCoef N (baseθ q r θ)) f x) :=
      (continuous_hiOperator_baseθ j N hq hr hf).comp (continuous_id.prodMk continuous_const)
    have hav : avgLinearization j q r f x = ∫ θ in (0 : ℝ)..1, hiOperator j (linCoef N (baseθ q r θ)) f x := by
      unfold avgLinearization
      refine intervalIntegral.integral_congr fun θ _ => ?_
      exact hbr (baseθ q r θ) f (baseθ_smooth hq hr θ) hf x
    set T : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) (conj (g x))) with hT
    have hTapply : ∀ z, T z = (conj (g x) * z).re := fun z => rfl
    have h1 := ContinuousLinearMap.intervalIntegral_comp_comm T (hAθ.intervalIntegrable (μ := volume) 0 1)
    simp only [hTapply] at h1
    rw [hav]; exact h1.symm
  have hre : (∫ x, conj (g x) * avgLinearization j q r f x).re = ∫ x, (conj (g x) * avgLinearization j q r f x).re := by
    have := integral_re hint
    simpa using this.symm
  rw [hre]
  simp_rw [hid]
  rw [fubini_unit Φ hΦc (tsupport g) hgc hsupp]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  -- `∫ Φ θ = Re ∫ ḡ L_θ f`
  have hθc : Continuous (fun x => conj (g x) * hiOperator j (linCoef N (baseθ q r θ)) f x) :=
    (Complex.continuous_conj.comp hg.continuous).mul
      ((continuous_hiOperator_baseθ j N hq hr hf).comp (continuous_const.prodMk continuous_id))
  have hθi : Integrable (fun x => conj (g x) * hiOperator j (linCoef N (baseθ q r θ)) f x) :=
    hθc.integrable_of_hasCompactSupport (μ := volume) ((hgc.comp_left (g := fun z : ℂ => conj z) (map_zero _)).mul_right)
  have e1 : (fun x => conj (g x) * linearizedGenerator j (baseθ q r θ) f x) =
      fun x => conj (g x) * hiOperator j (linCoef N (baseθ q r θ)) f x :=
    funext fun x => by rw [hbr (baseθ q r θ) f (baseθ_smooth hq hr θ) hf x]
  show ∫ x, Φ θ x = (∫ x, conj (g x) * linearizedGenerator j (baseθ q r θ) f x).re
  rw [e1]
  have := integral_re hθi
  simpa [hΦ] using this

/-- **formal self-adjointness of the averaged linearization** -/
theorem avg_selfAdjoint (j : ℕ) {q r f g : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, conj (g x) * avgLinearization j q r f x).re = (∫ x, conj (f x) * avgLinearization j q r g x).re := by
  rw [avg_pairing_eq j hq hr hf hg hgc, avg_pairing_eq j hq hr hg hf hfc]
  obtain ⟨R, hR, hfR, hgR⟩ := exists_support_radius hfc hgc
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hu := baseθ_smooth hq hr θ
  have hsa := linearized_selfAdjoint_unconditional j (baseθ q r θ) f g hu hf hg (-R) R (by linarith) hfR hgR
  rw [integral_eq_intervalIntegral_of_vanish hR (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hgR h))]),
    integral_eq_intervalIntegral_of_vanish hR (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hfR h))])]
  exact hsa.symm

/-- `hAsymm` on the model space for `A_L = hiOperator j (Cbar (Ncanon j) q r)` -/
theorem opSC_Cbar_symm (j : ℕ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (f g : SCSpace) :
    ⟪opSC j (Cbar (Ncanon j) q r) (Cbar_smooth (Ncanon j) hq hr) f, g⟫ =
      ⟪f, opSC j (Cbar (Ncanon j) q r) (Cbar_smooth (Ncanon j) hq hr) g⟫ := by
  rw [inner_eq, inner_eq, fn_opSC, fn_opSC]
  have hA : ∀ h : ℝ → ℂ, ContDiff ℝ ∞ h → hiOperator j (Cbar (Ncanon j) q r) h = avgLinearization j q r h :=
    fun h hh => funext fun x => (avgLinearization_eq_hiOperator_Cbar j hq hr hh x).symm
  rw [hA _ (fn_smooth f), hA _ (fn_smooth g)]
  have hsym := avg_selfAdjoint j hq hr (fn_smooth f) (fn_smooth g) (fn_cpt f) (fn_cpt g)
  -- `Re ∫ conj(A f) g = Re ∫ conj g · A f`
  have e : (∫ x, conj (avgLinearization j q r (fn f) x) * fn g x).re =
      (∫ x, conj (fn g x) * avgLinearization j q r (fn f) x).re := by
    have : (fun x => conj (avgLinearization j q r (fn f) x) * fn g x) =
        fun x => conj (conj (fn g x) * avgLinearization j q r (fn f) x) := by
      funext x; simp [mul_comm]
    rw [this, integral_conj, Complex.conj_re]
  rw [e, hsym]

end NlsGge.InfiniteVolume.Hierarchy
