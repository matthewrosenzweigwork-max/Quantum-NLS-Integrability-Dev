import NlsGge.InfiniteVolume.Hierarchy.LocalizationFoutAbs
import NlsGge.InfiniteVolume.Hierarchy.LocalizationInvWeight

/-! CP7 HI-14 (static, r71): the explicit form of `F_in = i [L, a_S] (χ_L w)`.  With `f = a_S χ_L w`, `g = χ_L w = (1/a_S) f`:
`[L,a] g = L f − a L g`, and `f^{(n)} − a g^{(n)} = −∑_{c<n} C(n,c+1) (a (1/a)^{(c+1)}) f^{(n−c−1)}`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem iwA_smooth (S : ℝ) : ContDiff ℝ ∞ (iwA S) := by
  have h : iwA S = fun x => Real.exp (nbS S x) := rfl
  rw [h]; exact Real.contDiff_exp.comp (nbS_smooth S)

/-- `f^{(n)} − a (iw f)^{(n)}` -/
theorem D_formula (S : ℝ) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    iteratedDeriv n f x - ((weightA S x : ℝ) : ℂ) * iteratedDeriv n (fun y => ((iwA S y : ℝ) : ℂ) * f y) x =
      -∑ c ∈ Finset.range n, (n.choose (c + 1) : ℂ) * (((weightA S x * iteratedDeriv (c + 1) (iwA S) x : ℝ)) : ℂ) *
        iteratedDeriv (n - (c + 1)) f x := by
  have hiw : ContDiff ℝ ∞ (fun y => ((iwA S y : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (iwA_smooth S)
  have hm := iteratedDeriv_mul (n := n) (x := x) (f := fun y => ((iwA S y : ℝ) : ℂ)) (g := f)
    (hiw.contDiffAt.of_le (by exact_mod_cast le_top)) (hf.contDiffAt.of_le (by exact_mod_cast le_top))
  have hm' : iteratedDeriv n (fun y => ((iwA S y : ℝ) : ℂ) * f y) x = ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℂ) * iteratedDeriv i (fun y => ((iwA S y : ℝ) : ℂ)) x * iteratedDeriv (n - i) f x := hm
  rw [hm', Finset.sum_range_succ']
  simp only [iteratedDeriv_ofReal (iwA_smooth S), iteratedDeriv_zero, Nat.choose_zero_right, Nat.cast_one,
    one_mul, Nat.sub_zero]
  have h1 : ((weightA S x : ℝ) : ℂ) * ((iwA S x : ℝ) : ℂ) * iteratedDeriv n f x = iteratedDeriv n f x := by
    rw [← Complex.ofReal_mul, mul_comm (weightA S x), iwA_mul_weightA]; simp
  have hs : ((weightA S x : ℝ) : ℂ) * ∑ k ∈ Finset.range n,
      (n.choose (k + 1) : ℂ) * ((iteratedDeriv (k + 1) (iwA S) x : ℝ) : ℂ) * iteratedDeriv (n - (k + 1)) f x =
      ∑ c ∈ Finset.range n, (n.choose (c + 1) : ℂ) * (((weightA S x * iteratedDeriv (c + 1) (iwA S) x : ℝ)) : ℂ) *
        iteratedDeriv (n - (c + 1)) f x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    push_cast; ring
  rw [mul_add, hs, ← mul_assoc, h1]
  ring


theorem clm_real_mul (Cf : ℂ →L[ℝ] ℂ) (r : ℝ) (z : ℂ) : ((r : ℝ) : ℂ) * Cf z = Cf (((r : ℝ) : ℂ) * z) := by
  have h : ((r : ℝ) : ℂ) * z = r • z := by simp [Complex.real_smul]
  rw [h, map_smul, Complex.real_smul]

/-- the multipliers `a_S (1/a_S)^{(c+1)}` -/
def Thm (S : ℝ) (c : ℕ) (x : ℝ) : ℝ := weightA S x * iteratedDeriv (c + 1) (iwA S) x

/-- `T_n f = ∑_{c<n} C(n,c+1) Θ_c f^{(n-c-1)}` -/
def Tm (S : ℝ) (f : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ c ∈ Finset.range n, (n.choose (c + 1) : ℂ) * ((Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x

theorem commAvg_in_trunc_eq (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L)
    {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (a : ℝ → ℝ) (ha : ContDiff ℝ ∞ a) (x : ℝ) :
    commAvg j (truncL ϑ L u) (truncL ϑ L v) a (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x =
      commAvg j u v a (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x := by
  have hw : ContDiff ℝ ∞ (fun y => u y - v y) := hu.sub hv
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  have hg : ContDiff ℝ ∞ (mulR (fun y => χ (y / L)) (fun y => u y - v y)) :=
    (Complex.ofRealCLM.contDiff.comp hχL).mul hw
  have hχ0 : ∀ y, 2 * L < |y| → χ (y / L) = 0 := by
    intro y hy
    have : y / L ∉ tsupport χ := by
      intro hmem
      have h2 : |y / L| ≤ 2 := abs_le.mpr (Set.mem_Icc.mp (hχs hmem))
      rw [abs_div, abs_of_pos hL, div_le_iff₀ hL] at h2
      linarith
    exact image_eq_zero_of_notMem_tsupport this
  have hs1 : ∀ y, 2 * L < |y| → mulR (fun y => χ (y / L)) (fun y => u y - v y) y = 0 := fun y hy => by
    simp [mulR, hχ0 y hy]
  have hs2 : ∀ y, 2 * L < |y| → mulR a (mulR (fun y => χ (y / L)) (fun y => u y - v y)) y = 0 := fun y hy => by
    have := hs1 y hy
    simp only [mulR] at this ⊢
    rw [this]; simp
  have hga : ContDiff ℝ ∞ (mulR a (mulR (fun y => χ (y / L)) (fun y => u y - v y))) :=
    (Complex.ofRealCLM.contDiff.comp ha).mul hg
  unfold commAvg
  rw [avgLinearization_trunc_eq_of_support j ϑ hϑ h1 hL hu hv hga hs2 x,
    avgLinearization_trunc_eq_of_support j ϑ hϑ h1 hL hu hv hg hs1 x]

theorem Fin_expand (j : ℕ) (ϑ : ℝ → ℝ) (hϑ : ContDiff ℝ ∞ ϑ) (h1 : ∀ x ∈ Set.Icc (-3 : ℝ) 3, ϑ x = 1)
    (χ : ℝ → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχs : tsupport χ ⊆ Set.Icc (-2 : ℝ) 2) {L : ℝ} (hL : 0 < L) (S : ℝ)
    {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (x : ℝ) :
    commAvg j u v (weightA S) (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x =
      -((((-1 : ℝ) ^ j : ℝ) : ℂ) * Tm S (mulR (fun y => weightA S y * χ (y / L)) (fun y => u y - v y)) (2 * j) x) -
        ∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x
          (Tm S (mulR (fun y => weightA S y * χ (y / L)) (fun y => u y - v y)) ν x) := by
  have hw : ContDiff ℝ ∞ (fun y => u y - v y) := hu.sub hv
  have hχL : ContDiff ℝ ∞ (fun y => χ (y / L)) := hχ.comp (contDiff_id.div_const L)
  have hg : ContDiff ℝ ∞ (mulR (fun y => χ (y / L)) (fun y => u y - v y)) :=
    (Complex.ofRealCLM.contDiff.comp hχL).mul hw
  have ha := weightA_smooth S
  have hf : ContDiff ℝ ∞ (mulR (weightA S) (mulR (fun y => χ (y / L)) (fun y => u y - v y))) :=
    (Complex.ofRealCLM.contDiff.comp ha).mul hg
  set F : ℝ → ℂ := mulR (fun y => weightA S y * χ (y / L)) (fun y => u y - v y) with hF
  have hFeq : mulR (weightA S) (mulR (fun y => χ (y / L)) (fun y => u y - v y)) = F := by
    funext y; simp only [hF, mulR]; push_cast; ring
  have hgeq : mulR (fun y => χ (y / L)) (fun y => u y - v y) = fun y => ((iwA S y : ℝ) : ℂ) * F y := by
    funext y
    have h := iwA_mul_weightA S y
    simp only [hF, mulR]
    push_cast
    have h' : ((iwA S y : ℝ) : ℂ) * ((weightA S y : ℝ) : ℂ) = 1 := by exact_mod_cast h
    calc _ = (((iwA S y : ℝ) : ℂ) * ((weightA S y : ℝ) : ℂ)) * (((χ (y / L) : ℝ) : ℂ) * (u y - v y)) := by rw [h', one_mul]
      _ = _ := by ring
  have hFs : ContDiff ℝ ∞ F := hFeq ▸ hf
  rw [← commAvg_in_trunc_eq j ϑ hϑ h1 χ hχ hχs hL hu hv (weightA S) ha x]
  unfold commAvg
  have hq := truncL_smooth hϑ L hu
  have hr := truncL_smooth hϑ L hv
  rw [avgLinearization_eq_hiOperator_Cbar j hq hr hf x, avgLinearization_eq_hiOperator_Cbar j hq hr hg x, hFeq]
  have hD : ∀ n, iteratedDeriv n F x - ((weightA S x : ℝ) : ℂ) *
      iteratedDeriv n (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x = -Tm S F n x := fun n => by
    rw [hgeq]; exact D_formula S hFs n x
  unfold hiOperator principalOp remainderOp
  have hrem : ((weightA S x : ℝ) : ℂ) * ∑ ν ∈ Finset.range (2 * j - 1),
      Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x
        (iteratedDeriv ν (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x) =
      ∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x
        (((weightA S x : ℝ) : ℂ) * iteratedDeriv ν (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ν _ => clm_real_mul _ _ _
  have hrem2 : ∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x (iteratedDeriv ν F x) -
      ∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x
        (((weightA S x : ℝ) : ℂ) * iteratedDeriv ν (mulR (fun y => χ (y / L)) (fun y => u y - v y)) x) =
      -∑ ν ∈ Finset.range (2 * j - 1), Cbar (Ncanon j) (truncL ϑ L u) (truncL ϑ L v) ν x (Tm S F ν x) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← map_sub, hD ν, map_neg]
  have h2j := hD (2 * j)
  linear_combination (((-1 : ℝ) ^ j : ℝ) : ℂ) * h2j + hrem2 - hrem

#print axioms D_formula
#print axioms commAvg_in_trunc_eq

end NlsGge.InfiniteVolume.Hierarchy
end
