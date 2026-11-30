import NlsGge.InfiniteVolume.Hierarchy.LocalizationLocal
import NlsGge.InfiniteVolume.Hierarchy.LocalizationCommMul
import NlsGge.InfiniteVolume.Hierarchy.LocalizationJoint

/-! CP7 HI-14 (static): the forcing `F` of the localized difference `f = a_S χ(x/L) (u − v)`.
`f_t = J₀ A_L f + F` with `F = i [L_{u,v}, a_S χ_L] w = i ( a_S [L, χ_L] w + [L, a_S](χ_L w) )` (`F_out`, `F_in` of the source):
`w_t = J₀ L_{u,v} w`, `A_L f = L_{u,v} f` by locality (`f` is supported in `|x| ≤ 2L`, `ϑ = 1` on `[−3L,3L]`),
and the product rule for commutators. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- the commutator `[L_{q,r}, m] g = L(m g) − m L g` of the averaged linearization with a real multiplier -/
def commAvg (j : ℕ) (q r : ℝ → ℂ) (m : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  avgLinearization j q r (mulR m g) x - ((m x : ℝ) : ℂ) * avgLinearization j q r g x

theorem linearizedGenerator_zero_germ (j : ℕ) {u g : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hg : ContDiff ℝ ∞ g) {x : ℝ}
    (h : g =ᶠ[nhds x] fun _ => 0) : linearizedGenerator j u g x = 0 := by
  unfold linearizedGenerator
  have : (fun ε : ℝ => Complex.I * hiGenerator j (fun y => u y + (ε : ℂ) * g y) x) =
      fun _ : ℝ => Complex.I * hiGenerator j u x := by
    funext ε
    have hev : (fun y => u y + (ε : ℂ) * g y) =ᶠ[nhds x] u := h.mono fun y hy => by simp [hy]
    rw [hiGenerator_local (hu.add (contDiff_const.mul hg)) hu hev]
  rw [this]
  simp

theorem avgLinearization_zero_germ (j : ℕ) {q r g : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hg : ContDiff ℝ ∞ g) {x : ℝ} (h : g =ᶠ[nhds x] fun _ => 0) : avgLinearization j q r g x = 0 := by
  unfold avgLinearization
  have : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, linearizedGenerator j (fun y => r y + (θ : ℂ) * (q y - r y)) g x = 0 :=
    fun θ _ => linearizedGenerator_zero_germ j (baseθ_smooth hq hr θ) hg h
  rw [intervalIntegral.integral_congr this]
  simp

/-- `A_L f = L_{u,v} f` for `f` supported in `|y| ≤ 2L` -/
theorem avgLinearization_trunc_eq_of_support (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ)
    (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1) {L : ℝ} (hL : 0 < L) {u v f : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) (hsupp : ∀ y, 2 * L < |y| → f y = 0) (x : ℝ) :
    avgLinearization j (truncL ϑ L u) (truncL ϑ L v) f x = avgLinearization j u v f x := by
  by_cases hx : |x| < 3 * L
  · exact avgLinearization_trunc_eq j ϑ hϑ h1 hL hu hv hf hx
  · push_neg at hx
    have hz : f =ᶠ[nhds x] fun _ => 0 := by
      have : {y : ℝ | 2 * L < |y|} ∈ nhds x := (isOpen_lt continuous_const continuous_abs).mem_nhds (show 2 * L < |x| by linarith)
      filter_upwards [this] with y hy using hsupp y hy
    rw [avgLinearization_zero_germ j (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv) hf hz,
      avgLinearization_zero_germ j hu hv hf hz]

/-- **The split `F = F_in + F_out`.**  With `m = a·χ_L`, `f = mulR m w`, `w = u(t) − v(t)`:
`f_t = −i A_L f + F`, `F = i (a [L,χ_L] w + [L,a](χ_L w))`. -/
theorem F_split (j : ℕ) (ϑ χ a : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (hχ : ContDiff ℝ ∞ χ) (ha : ContDiff ℝ ∞ a)
    (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L)
    (u v : ℝ → ℝ → ℂ) (t : ℝ) (hut : ContDiff ℝ ∞ (u t)) (hvt : ContDiff ℝ ∞ (v t))
    (hdu : ∀ x, HasDerivAt (fun s => u s x) (hiGenerator j (u t) x) t)
    (hdv : ∀ x, HasDerivAt (fun s => v s x) (hiGenerator j (v t) x) t) (x : ℝ) :
    let χL : ℝ → ℝ := fun y => χ (y / L)
    let m : ℝ → ℝ := fun y => a y * χL y
    let w : ℝ → ℂ := fun y => u t y - v t y
    HasDerivAt (fun s => mulR m (fun y => u s y - v s y) x)
      (-Complex.I * avgLinearization j (truncL ϑ L (u t)) (truncL ϑ L (v t)) (mulR m w) x +
        Complex.I * (((a x : ℝ) : ℂ) * commAvg j (u t) (v t) χL w x +
          commAvg j (u t) (v t) a (mulR χL w) x)) t := by
  intro χL m w
  have hχL : ContDiff ℝ ∞ χL := hχ.comp (contDiff_id.div_const L)
  have hm : ContDiff ℝ ∞ m := ha.mul hχL
  have hw : ContDiff ℝ ∞ w := hut.sub hvt
  have hcR : ∀ {p : ℝ → ℝ}, ContDiff ℝ ∞ p → ∀ {g : ℝ → ℂ}, ContDiff ℝ ∞ g → ContDiff ℝ ∞ (mulR p g) :=
    fun {p} hp {g} hg => (Complex.ofRealCLM.contDiff.comp hp).mul hg
  have hf : ContDiff ℝ ∞ (mulR m w) := hcR hm hw
  have hsupp : ∀ y, 2 * L < |y| → mulR m w y = 0 := by
    intro y hy
    have : χL y = 0 := by
      have : y / L ∉ tsupport χ := by
        intro hmem
        have h2 : |y / L| ≤ 2 := abs_le.mpr (Set.mem_Icc.mp (hχs hmem))
        rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
        linarith
      have h0 : χ (y / L) = 0 := image_eq_zero_of_notMem_tsupport this
      simpa [χL] using h0
    simp [mulR, m, this]
  -- time derivative of f
  have hwt : HasDerivAt (fun s => u s x - v s x) (-Complex.I * avgLinearization j (u t) (v t) w x) t := by
    have := difference_flow_eq j (u := u) (v := v) (t := t) hut hvt x (hdu x) (hdv x)
    exact this
  have hft : HasDerivAt (fun s => mulR m (fun y => u s y - v s y) x)
      (((m x : ℝ) : ℂ) * (-Complex.I * avgLinearization j (u t) (v t) w x)) t := by
    have := hwt.const_mul ((m x : ℝ) : ℂ)
    simpa [mulR] using this
  have hAL := avgLinearization_trunc_eq_of_support j ϑ hϑ h1 hL hut hvt hf hsupp x
  rw [hAL]
  have hprod : commAvg j (u t) (v t) m w x = ((a x : ℝ) : ℂ) * commAvg j (u t) (v t) χL w x +
      commAvg j (u t) (v t) a (mulR χL w) x := by
    have := comm_mul_mul (Lop := fun g y => avgLinearization j (u t) (v t) g y) a χL w x
    simpa [commAvg, m] using this
  have e : ((m x : ℝ) : ℂ) * (-Complex.I * avgLinearization j (u t) (v t) w x) =
      -Complex.I * avgLinearization j (u t) (v t) (mulR m w) x +
        Complex.I * (((a x : ℝ) : ℂ) * commAvg j (u t) (v t) χL w x + commAvg j (u t) (v t) a (mulR χL w) x) := by
    rw [← hprod]
    unfold commAvg
    ring
  rw [← e]
  exact hft

#print axioms F_split

end NlsGge.InfiniteVolume.Hierarchy
