import NlsGge.InfiniteVolume.Hierarchy.LocalizationClmApply

/-! CP7 HI-14 (static): uniform sup-derivative bounds `DBu k b φ` (`‖φ^{(i)}‖_∞ ≤ b`, `i ≤ k`) and their calculus with explicit
constants: products `2^k b b'`, sums, constant multiples, finite sums, and application of a coefficient `C` with
`‖C^{(i)}‖ ≤ K`: `2·2^k K b`. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff ComplexConjugate
namespace NlsGge.InfiniteVolume.Hierarchy

/-- uniform derivative bound -/
def DBu (k : ℕ) (b : ℝ) (φ : ℝ → ℂ) : Prop := DB k (fun _ => b) φ

theorem DBu_nonneg {k : ℕ} {b : ℝ} {φ : ℝ → ℂ} (h : DBu k b φ) : 0 ≤ b :=
  (norm_nonneg _).trans (h 0 (Nat.zero_le _) 0)

theorem DBu_mono {k : ℕ} {b b' : ℝ} {φ : ℝ → ℂ} (h : DBu k b φ) (hb : b ≤ b') : DBu k b' φ :=
  fun i hi x => (h i hi x).trans hb

theorem DBu_mul {k : ℕ} {b b' : ℝ} {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h : DBu k b φ) (h' : DBu k b' ψ) : DBu k (2 ^ k * b * b') (fun x => φ x * ψ x) := by
  have hb := DBu_nonneg h
  have hb' := DBu_nonneg h'
  intro p hp x
  have := DB_mul hφ hψ h h' p hp x
  beta_reduce at this ⊢
  refine this.trans ?_
  have hsum : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * b * b' = 2 ^ p * b * b' := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    congr 2
    exact_mod_cast Nat.sum_range_choose p
  rw [hsum]
  have : (2 : ℝ) ^ p ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hp
  have hbb : 0 ≤ b * b' := mul_nonneg hb hb'
  nlinarith [mul_le_mul_of_nonneg_right this hbb]

theorem DBu_add {k : ℕ} {b b' : ℝ} {φ ψ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (h : DBu k b φ) (h' : DBu k b' ψ) : DBu k (b + b') (fun x => φ x + ψ x) :=
  DB_add hφ hψ h h'

theorem DBu_zero (k : ℕ) : DBu k 0 (fun _ => 0) := by
  intro i hi x
  have : iteratedDeriv i (fun _ : ℝ => (0 : ℂ)) x = 0 := by
    rw [show (fun _ : ℝ => (0 : ℂ)) = 0 from rfl]; simp
  simp [this]

theorem DBu_const_mul {k : ℕ} {b : ℝ} {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) (h : DBu k b φ) (c : ℂ) :
    DBu k (‖c‖ * b) (fun x => c * φ x) := by
  intro i hi x
  have := iteratedDeriv_const_mul (n := i) (x := x) c (f := φ) (hφ.contDiffAt.of_le (by exact_mod_cast le_top))
  rw [this, norm_mul]
  exact mul_le_mul_of_nonneg_left (h i hi x) (norm_nonneg _)

theorem DBu_sum {ι : Type*} (s : Finset ι) {k : ℕ} (b : ι → ℝ) (φ : ι → ℝ → ℂ) (hφ : ∀ i ∈ s, ContDiff ℝ ∞ (φ i))
    (h : ∀ i ∈ s, DBu k (b i) (φ i)) : DBu k (∑ i ∈ s, b i) (fun x => ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using DBu_zero k
  | insert a s ha ih =>
    have h1 := ih (fun i hi => hφ i (Finset.mem_insert_of_mem hi)) (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h2 := DBu_add (hφ a (Finset.mem_insert_self _ _)) (ContDiff.sum fun i hi => hφ i (Finset.mem_insert_of_mem hi))
      (h a (Finset.mem_insert_self _ _)) h1
    simpa [Finset.sum_insert ha] using h2

theorem DBu_clm {k : ℕ} {K b : ℝ} {Cf : ℝ → ℂ →L[ℝ] ℂ} {z : ℝ → ℂ} (hC : ContDiff ℝ ∞ Cf) (hz : ContDiff ℝ ∞ z)
    (hK : ∀ i, i ≤ k → ∀ x, ‖iteratedDeriv i Cf x‖ ≤ K) (hZ : DBu k b z) :
    DBu k (2 * 2 ^ k * K * b) (fun x => Cf x (z x)) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hb := DBu_nonneg hZ
  intro p hp x
  have := DB_clm_apply (K := fun _ => K) (Z := fun _ => b) hC hz hK hZ p hp x
  beta_reduce at this ⊢
  refine this.trans ?_
  have hs : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (K * ‖(1 : ℂ)‖) * b = 2 ^ p * (K * b) := by
    simp only [norm_one, mul_one]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) = 2 ^ p := by exact_mod_cast Nat.sum_range_choose p
    rw [this]; ring
  have hs2 : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * (K * ‖(Complex.I : ℂ)‖) * b = 2 ^ p * (K * b) := by
    simp only [Complex.norm_I, mul_one]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have : ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) = 2 ^ p := by exact_mod_cast Nat.sum_range_choose p
    rw [this]; ring
  simp only [norm_one, Complex.norm_I, mul_one] at hs hs2 ⊢
  have hp2 : (2 : ℝ) ^ p ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hp
  have hKb : 0 ≤ K * b := mul_nonneg hK0 hb
  have : (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * K * b) +
      ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * K * b = 2 * 2 ^ p * (K * b) := by
    rw [show (∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * K * b) = 2 ^ p * (K * b) from hs]
    ring
  nlinarith [mul_le_mul_of_nonneg_right hp2 hKb]

#print axioms DBu_clm

end NlsGge.InfiniteVolume.Hierarchy
