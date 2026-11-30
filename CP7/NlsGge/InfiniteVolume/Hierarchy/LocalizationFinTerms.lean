import NlsGge.InfiniteVolume.Hierarchy.LocalizationFinMult
import NlsGge.InfiniteVolume.Hierarchy.LocalizationSobSum
import NlsGge.InfiniteVolume.Hierarchy.LocalizationDBu

/-! CP7 HI-14 (static, r71): `H^j` bounds for the terms of `F_in`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy
open CP7HI14Probe

theorem Tm_eq (S : ℝ) (f : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    Tm S f n x = ∑ c ∈ Finset.range n, ((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ)) : ℂ) * iteratedDeriv (n - (c + 1)) f x := by
  unfold Tm
  refine Finset.sum_congr rfl fun c _ => ?_
  push_cast; ring

theorem Thm_smooth (S : ℝ) (c : ℕ) : ContDiff ℝ ∞ (Thm S c) :=
  (weightA_smooth S).mul (iwA_smooth_iter S (c + 1))

theorem Thm_DBu (j : ℕ) {E : ℝ} (hE : ∀ S : ℝ, 1 ≤ S → ∀ c : ℕ, c + 1 ≤ 2 * j → ∀ i, i ≤ j → ∀ x : ℝ,
    |iteratedDeriv i (Thm S c) x| ≤ E / S) (S : ℝ) (hS : 1 ≤ S) (n c : ℕ) (hn : n ≤ 2 * j) (hc : c + 1 ≤ n) :
    DBu j (4 ^ j * (E / S)) (fun x => (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ)) := by
  intro i hi x
  have hsm : ContDiff ℝ ∞ (fun x => (n.choose (c + 1) : ℝ) * Thm S c x) := contDiff_const.mul (Thm_smooth S c)
  rw [iteratedDeriv_ofReal hsm i, Complex.norm_real, Real.norm_eq_abs,
    iteratedDeriv_const_mul (n := i) (x := x) (n.choose (c + 1) : ℝ) ((Thm_smooth S c).contDiffAt.of_le (by exact_mod_cast le_top)),
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
  have h1 : (n.choose (c + 1) : ℝ) ≤ 4 ^ j := by
    have : n.choose (c + 1) ≤ 2 ^ n := Nat.choose_le_two_pow n (c + 1)
    have h2 : (2 : ℝ) ^ n ≤ 4 ^ j := by
      calc (2 : ℝ) ^ n ≤ 2 ^ (2 * j) := pow_le_pow_right₀ (by norm_num) hn
        _ = 4 ^ j := by rw [pow_mul]; norm_num
    exact (by exact_mod_cast this : (n.choose (c + 1) : ℝ) ≤ 2 ^ n).trans h2
  exact mul_le_mul h1 (hE S hS c (by omega) i hi x) (abs_nonneg _) (by positivity)

theorem Tm_Bd (j : ℕ) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ S : ℝ, 1 ≤ S → ∀ c : ℕ, c + 1 ≤ 2 * j → ∀ i, i ≤ j → ∀ x : ℝ,
    |iteratedDeriv i (Thm S c) x| ≤ E / S) (S : ℝ) (hS : 1 ≤ S) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (n : ℕ) (hn : n ≤ 2 * j) {B : ℝ} (hB : 4 ^ j * (E / S) ≤ B) :
    Bd j (lineSobolevNormSq (3 * j - 1) f) (((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2) * ((2 * j : ℕ) * (2 * j : ℕ)))
      (fun x => Tm S f n x) := by
  have hB0 : 0 ≤ B := le_trans (by have := hE0; positivity) hB
  have hterm : ∀ c ∈ Finset.range n, Bd j (lineSobolevNormSq (3 * j - 1) f)
      ((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * 1)
      (fun x => (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have hh : Bd j (lineSobolevNormSq (3 * j - 1) f) 1 (iteratedDeriv (n - (c + 1)) f) := by
      refine ⟨iteratedDeriv_smooth hf _, hcs_iter hfc _, ?_⟩
      rw [one_mul]
      exact (lineSobolev_iter_le hf _ j).trans (lineSobolev_mono_k (by omega) f)
    have hΘ : ContDiff ℝ ∞ (fun x => (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Thm_smooth S c))
    have hD := Thm_DBu j hE S hS n c hn (by omega)
    exact Bd_mul hΘ hB0 (fun i hi x => (hD i hi x).trans hB) hh
  have hsum := Bd_sum (Finset.range n) _ hterm
  have hfe : (fun x => Tm S f n x) = fun x => ∑ c ∈ Finset.range n,
      (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x := funext fun x => Tm_eq S f n x
  rw [hfe]
  refine Bd_mono hsum (lineSobolev_nonneg _ f) ?_
  rw [Finset.card_range]
  have hn' : (n : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast hn
  have hM : 0 ≤ (((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * 1 := by positivity
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  calc (n : ℝ) * ((n : ℝ) * _) ≤ ((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * _) := by gcongr
    _ = _ := by ring

#print axioms Tm_Bd

theorem Bd_add2 {k : ℕ} {N C : ℝ} {F G : ℝ → ℂ} (h1 : Bd k N C F) (h2 : Bd k N C G) :
    Bd k N (2 * (2 * C)) (fun x => F x + G x) := by
  have := Bd_sum (Finset.univ : Finset Bool) (k := k) (N := N) (C := C) (fun b => if b then F else G)
    (fun b _ => by cases b <;> simpa using ‹_›)
  simpa [Fintype.sum_bool, add_comm] using this

theorem clm_split (Cf : ℂ →L[ℝ] ℂ) (r : ℝ) (z : ℂ) :
    Cf (((r : ℝ) : ℂ) * z) = (((r : ℝ) : ℂ) * Cf 1) * (((z.re : ℝ)) : ℂ) + (((r : ℝ) : ℂ) * Cf Complex.I) * (((z.im : ℝ)) : ℂ) := by
  have h : ((r : ℝ) : ℂ) * z = (r * z.re) • (1 : ℂ) + (r * z.im) • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  rw [h, map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  push_cast; ring

theorem reim_Bd {j : ℕ} {N : ℝ} {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hN : lineSobolevNormSq j g ≤ N) :
    Bd j N 1 (fun x => (((g x).re : ℝ) : ℂ)) ∧ Bd j N 1 (fun x => (((g x).im : ℝ) : ℂ)) := by
  refine ⟨⟨Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp hg), ?_, ?_⟩,
    ⟨Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp hg), ?_, ?_⟩⟩
  · exact hc.comp_left (g := fun z : ℂ => (((z.re : ℝ)) : ℂ)) (by simp)
  · rw [one_mul]; exact (lineSobolev_re_le hg hc j).trans hN
  · exact hc.comp_left (g := fun z : ℂ => (((z.im : ℝ)) : ℂ)) (by simp)
  · rw [one_mul]; exact (lineSobolev_im_le hg hc j).trans hN

theorem Gn_Bd (j : ℕ) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ S : ℝ, 1 ≤ S → ∀ c : ℕ, c + 1 ≤ 2 * j → ∀ i, i ≤ j → ∀ x : ℝ,
    |iteratedDeriv i (Thm S c) x| ≤ E / S) (S : ℝ) (hS : 1 ≤ S) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {Cf : ℝ → ℂ →L[ℝ] ℂ} (hC : ContDiff ℝ ∞ Cf) {K : ℝ}
    (hK : ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i Cf x‖ ≤ K) (n : ℕ) (hn : n ≤ 2 * j) {B : ℝ}
    (hB : 2 ^ j * (4 ^ j * (E / S)) * K ≤ B) :
    Bd j (lineSobolevNormSq (3 * j - 1) f)
      (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (2 * (2 * ((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * 1)))))
      (fun x => Cf x (Tm S f n x)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hB0 : 0 ≤ B := le_trans (by have := hE0; positivity) hB
  have hCs : ∀ z : ℂ, ContDiff ℝ ∞ (fun x => Cf x z) := fun z =>
    (ContinuousLinearMap.apply ℝ ℂ z).contDiff.comp hC
  have hterm : ∀ c ∈ Finset.range n, Bd j (lineSobolevNormSq (3 * j - 1) f)
      (2 * (2 * (((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * 1))))
      (fun x => Cf x ((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x)) := by
    intro c hc
    have hc' := Finset.mem_range.mp hc
    have hgs : ContDiff ℝ ∞ (iteratedDeriv (n - (c + 1)) f) := iteratedDeriv_smooth hf _
    have hN : lineSobolevNormSq j (iteratedDeriv (n - (c + 1)) f) ≤ lineSobolevNormSq (3 * j - 1) f :=
      (lineSobolev_iter_le hf _ j).trans (lineSobolev_mono_k (by omega) f)
    obtain ⟨hre, him⟩ := reim_Bd hgs (hcs_iter hfc _) hN
    have hΘ : ContDiff ℝ ∞ (fun x => (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Thm_smooth S c))
    have hD := Thm_DBu j hE S hS n c hn (by omega)
    have hΦ : ∀ z : ℂ, ‖z‖ = 1 → DBu j B (fun x => (((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * Cf x z) := by
      intro z hz
      have hE1 : DB j (fun _ => K * ‖z‖) (fun x => Cf x z) := DB_eval_vec hC z (fun i hi x => hK i hi x) |> fun h => h
      rw [hz, mul_one] at hE1
      have := DBu_mul hΘ (hCs z) hD hE1
      exact DBu_mono this (by nlinarith)
    have e : (fun x => Cf x ((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x)) =
        fun x => ((((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * Cf x 1) *
            (((iteratedDeriv (n - (c + 1)) f x).re : ℝ) : ℂ)) +
          (((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * Cf x Complex.I) *
            (((iteratedDeriv (n - (c + 1)) f x).im : ℝ) : ℂ))) := funext fun x => clm_split (Cf x) _ _
    rw [e]
    refine Bd_add2 ?_ ?_
    · exact Bd_mul ((hΘ.mul (hCs 1))) hB0 (fun i hi x => hΦ 1 (by simp) i hi x) hre
    · exact Bd_mul ((hΘ.mul (hCs Complex.I))) hB0 (fun i hi x => hΦ Complex.I (by simp) i hi x) him
  have hsum := Bd_sum (Finset.range n) _ hterm
  have hfe : (fun x => Cf x (Tm S f n x)) = fun x => ∑ c ∈ Finset.range n,
      Cf x ((((n.choose (c + 1) : ℝ) * Thm S c x : ℝ) : ℂ) * iteratedDeriv (n - (c + 1)) f x) := by
    funext x; rw [Tm_eq, map_sum]
  rw [hfe]
  refine Bd_mono hsum (lineSobolev_nonneg _ f) ?_
  rw [Finset.card_range]
  have hn' : (n : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hM : 0 ≤ 2 * (2 * ((((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2 * 1)) := by positivity
  gcongr

/-- `(j+1)^3 4^j ((j+1)B)^2` -/
def Mj0 (j : ℕ) (B : ℝ) : ℝ := (((j + 1) ^ 3 * 4 ^ j : ℕ) : ℝ) * (((j : ℝ) + 1) * B) ^ 2

/-- the constant in `Fin_abs` -/
def FinC (j : ℕ) (B : ℝ) : ℝ :=
  2 * (2 * (Mj0 j B * (((2 * j : ℕ) : ℝ) * ((2 * j : ℕ) : ℝ)) +
    ((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (2 * (2 * (Mj0 j B * 1))))))))

theorem Mj0_nonneg (j : ℕ) (B : ℝ) : 0 ≤ Mj0 j B := by unfold Mj0; positivity

theorem Fin_abs (j : ℕ) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ S : ℝ, 1 ≤ S → ∀ c : ℕ, c + 1 ≤ 2 * j → ∀ i, i ≤ j → ∀ x : ℝ,
    |iteratedDeriv i (Thm S c) x| ≤ E / S) (S : ℝ) (hS : 1 ≤ S) {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {Cf : ℕ → ℝ → ℂ →L[ℝ] ℂ} (hC : ∀ ν, ContDiff ℝ ∞ (Cf ν)) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ ν, ν < 2 * j - 1 → ∀ i, i ≤ j → ∀ x, ‖iteratedDeriv i (Cf ν) x‖ ≤ K) :
    Bd j (lineSobolevNormSq (3 * j - 1) f) (FinC j (2 ^ j * (4 ^ j * (E / S)) * (1 + K)))
      (fun x => Complex.I * (-((((-1 : ℝ) ^ j : ℝ) : ℂ) * Tm S f (2 * j) x) -
        ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (Tm S f ν x))) := by
  set B : ℝ := 2 ^ j * (4 ^ j * (E / S)) * (1 + K) with hBdef
  have hES : 0 ≤ E / S := div_nonneg hE0 (by linarith)
  have hB1 : 4 ^ j * (E / S) ≤ B := by
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ 4 ^ j * (E / S) := by positivity
    calc 4 ^ j * (E / S) = 1 * (4 ^ j * (E / S)) * 1 := by ring
      _ ≤ 2 ^ j * (4 ^ j * (E / S)) * (1 + K) :=
        mul_le_mul (mul_le_mul h2 le_rfl h0 (by positivity)) (by linarith) zero_le_one (by positivity)
  have hB2 : 2 ^ j * (4 ^ j * (E / S)) * K ≤ B := by
    have h0 : 0 ≤ 2 ^ j * (4 ^ j * (E / S)) := by positivity
    rw [hBdef]; nlinarith
  have hA := Tm_Bd j hE0 hE S hS hf hfc (2 * j) le_rfl hB1
  have hG : ∀ ν ∈ Finset.range (2 * j - 1), Bd j (lineSobolevNormSq (3 * j - 1) f)
      (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (2 * (2 * (Mj0 j B * 1))))) (fun x => Cf ν x (Tm S f ν x)) := by
    intro ν hν
    have hν' := Finset.mem_range.mp hν
    exact Gn_Bd j hE0 hE S hS hf hfc (hC ν) (hK ν hν') ν (by omega) hB2
  have hGs := Bd_sum (Finset.range (2 * j - 1)) _ hG
  have hN0 := lineSobolev_nonneg (3 * j - 1) f
  have hM0 := Mj0_nonneg j B
  set CA : ℝ := Mj0 j B * (((2 * j : ℕ) : ℝ) * ((2 * j : ℕ) : ℝ)) with hCA
  set CB : ℝ := ((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (2 * (2 * (Mj0 j B * 1)))))) with hCB
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  have hCB0 : 0 ≤ CB := by rw [hCB]; positivity
  have hTm : Bd j (lineSobolevNormSq (3 * j - 1) f) (CA + CB)
      (fun x => (-((((-1 : ℝ) ^ j : ℝ) : ℂ)) ) * Tm S f (2 * j) x) := by
    refine Bd_mono (Bd_const_mul hA _ (by simp)) hN0 (le_trans (le_of_eq rfl : _ ≤ CA) (by linarith))
  have hSum : Bd j (lineSobolevNormSq (3 * j - 1) f) (CA + CB)
      (fun x => (-1 : ℂ) * ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (Tm S f ν x)) := by
    refine Bd_mono (Bd_const_mul hGs (-1) (by simp)) hN0 ?_
    rw [Finset.card_range]
    have hc : ((2 * j - 1 : ℕ) : ℝ) ≤ ((2 * j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
    have hc0 : (0 : ℝ) ≤ ((2 * j - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hM : 0 ≤ 2 * (2 * (Mj0 j B * 1)) := by positivity
    have : ((2 * j - 1 : ℕ) : ℝ) * (((2 * j - 1 : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (((2 * j : ℕ) : ℝ) * (2 * (2 * (Mj0 j B * 1)))))) ≤ CB := by
      rw [hCB]; gcongr
    linarith
  have hadd := Bd_add2 hTm hSum
  have hI := Bd_const_mul hadd Complex.I (by simp)
  have e : (fun x => Complex.I * (-((((-1 : ℝ) ^ j : ℝ) : ℂ) * Tm S f (2 * j) x) -
        ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (Tm S f ν x))) =
      fun x => Complex.I * ((-((((-1 : ℝ) ^ j : ℝ) : ℂ))) * Tm S f (2 * j) x +
        (-1 : ℂ) * ∑ ν ∈ Finset.range (2 * j - 1), Cf ν x (Tm S f ν x)) := by
    funext x; ring
  rw [e]
  unfold FinC
  exact hI

#print axioms Bd_add2
#print axioms reim_Bd

end NlsGge.InfiniteVolume.Hierarchy
end
