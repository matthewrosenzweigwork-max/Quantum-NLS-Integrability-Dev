import NlsGge.InfiniteVolume.Hierarchy.LocalizationSplit
import NlsGge.InfiniteVolume.Hierarchy.LocalizationAvgCoef

/-! CP7 HI-14 (static): the explicit form of `F_out`.  For the truncated backgrounds `q = ϑ_L u(t)`, `r = ϑ_L v(t)`,
`F_out = i a [L_{u,v}, χ_L] w = i a Y`, `Y = (−1)^j T_{2j}(χ_L, w_L) + ∑_ν C̄_ν T_ν(χ_L, w_L)` with
`T_n(m,g) = leibTail n m g` and `w_L = ϑ_L w`; `Y` and all its derivatives vanish where `χ_L'` does. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

/-- `Y = (−1)^j T_{2j} + ∑_ν C_ν(T_ν)` -/
def YT (j : ℕ) (Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ) (m : ℝ → ℝ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((-1 : ℝ) ^ j : ℝ) : ℂ) * leibTail (2 * j) m g x + ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (leibTail ν m g x)

theorem commAvg_zero_far (j : ℕ) (q r : ℝ → ℂ) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (χ : ℝ → ℝ) (L : ℝ)
    (hL : 0 < L) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) (hχ : ContDiff ℝ ∞ χ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    {x : ℝ} (hx : 2 * L < |x|) :
    commAvg j q r (fun y => χ (y / L)) w x = 0 := by
  have hχ0 : ∀ y, 2 * L < |y| → χ (y / L) = 0 := by
    intro y hy
    have : y / L ∉ tsupport χ := by
      intro hmem
      have h2 : |y / L| ≤ 2 := abs_le.mpr (Set.mem_Icc.mp (hχs hmem))
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
      linarith
    exact image_eq_zero_of_notMem_tsupport this
  have hz : mulR (fun y => χ (y / L)) w =ᶠ[nhds x] fun _ => 0 := by
    have : {y : ℝ | 2 * L < |y|} ∈ nhds x := (isOpen_lt continuous_const continuous_abs).mem_nhds hx
    filter_upwards [this] with y hy
    simp [mulR, hχ0 y hy]
  have hcR : ContDiff ℝ ∞ (mulR (fun y => χ (y / L)) w) :=
    (Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.div_const L))).mul hw
  unfold commAvg
  rw [avgLinearization_zero_germ j hq hr hcR hz]
  beta_reduce
  rw [hχ0 x hx]
  simp

/-- the commutator with the truncated backgrounds equals the untruncated one, for all `x` -/
theorem commAvg_trunc_eq (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L)
    {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    commAvg j (truncL ϑ L u) (truncL ϑ L v) (fun y => χ (y / L)) (fun y => u y - v y) x =
      commAvg j u v (fun y => χ (y / L)) (fun y => u y - v y) x := by
  have hw : ContDiff ℝ ∞ (fun y => u y - v y) := hu.sub hv
  have hcR : ContDiff ℝ ∞ (mulR (fun y => χ (y / L)) (fun y => u y - v y)) :=
    (Complex.ofRealCLM.contDiff.comp (hχ.comp (contDiff_id.div_const L))).mul hw
  by_cases hx : |x| < 3 * L
  · unfold commAvg
    rw [avgLinearization_trunc_eq j ϑ hϑ h1 hL hu hv hcR hx, avgLinearization_trunc_eq j ϑ hϑ h1 hL hu hv hw hx]
  · push_neg at hx
    rw [commAvg_zero_far j _ _ (truncL_smooth hϑ L hu) (truncL_smooth hϑ L hv) χ L hL hχs hχ _ hw (by linarith),
      commAvg_zero_far j _ _ hu hv χ L hL hχs hχ _ hw (by linarith)]

/-- `[L, m] g = YT` with the averaged coefficients (any smooth `m`, `g`) -/
theorem commAvg_eq_YT (j : ℕ) {q r : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) {m : ℝ → ℝ}
    (hm : ContDiff ℝ ∞ m) {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (x : ℝ) :
    commAvg j q r m g x = YT j (Cbar (Ncanon j) q r) m g x := by
  have hcR : ContDiff ℝ ∞ (mulR m g) := (Complex.ofRealCLM.contDiff.comp hm).mul hg
  unfold commAvg
  rw [avgLinearization_eq_hiOperator_Cbar j hq hr hcR, avgLinearization_eq_hiOperator_Cbar j hq hr hg]
  exact hiOperator_comm_mul j (Cbar (Ncanon j) q r) hm hg x

#print axioms commAvg_trunc_eq

end NlsGge.InfiniteVolume.Hierarchy
