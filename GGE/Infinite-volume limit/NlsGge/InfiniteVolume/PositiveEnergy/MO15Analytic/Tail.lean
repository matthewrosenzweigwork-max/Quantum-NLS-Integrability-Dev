import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.SectorBounds

set_option autoImplicit false

/-!
# MO-15, block W5: the uniform hierarchy tail (W3–W5 deliverable)


"W3-W5 interface (hard-chain)" and its Lean-form note (ENNReal tsums of `ENNReal.ofReal` terms).

* `sectorT j k L m β` is the interface's `T_{j,k,L}(m,β)`:
  `∑_{n : Fin (2k+2) → ℤ, Σ n = −m} 16^k C(2j−k,k) H(m,n)^{2j−2k} ∏_i β_i(n_i)`;
* `multMode φ τ L m = L⁻¹ ‖multiplierFT (φ(·−τ)) (ξ_m)‖` is `|φ_L(m)|`;
* the slots come in a finite family `x : ι k` per degree `k` with `card (ι k) ≤ D^{k+1}` (covers the
  sum over Dyck paths, `≤ 4^k`, and the derivative's slot choice `i₀ ∈ Fin (2k+2)`).

Route (= source): exchange of the `j`- and `k`-sums (`tailSum_eq`), the `j`-sum becomes the hierarchy
kernel `hierKernel a J k H`; per degree `k` the normalized-kernel/lattice/multiplier bound
(`sector_bound_pred`, static's `multiplier_lattice_bound`) gives `B_k` with `∑_k B_k < ∞`
(factorial in `k`); the `ε`-argument splits large `k`, `H > R` (gain `R^{−g₁}`) and the compact
part `H ≤ R` (`hierKernel_tail_small`).
-/

noncomputable section
open Finset NlsGge.Signed Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis

/-- `16^k C(2j−k,k) H^{2j−2k}`. -/
def hierCoeff (j k : ℕ) (H : ℝ) : ℝ :=
  16 ^ k * ((2 * j - k).choose k : ℝ) * H ^ (2 * j - 2 * k)

/-- The interface sector sum `T_{j,k,L}(m, β)`. -/
def sectorT (j k : ℕ) (L : ℝ) (m : ℤ) (β : Fin (2 * k + 2) → ℤ → ℝ) : ℝ≥0∞ :=
  ∑' n : Fin (2 * k + 2) → ℤ, if ∑ i, n i = -m then
    ENNReal.ofReal (hierCoeff j k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0

/-- The multiplier mode modulus `|φ_L(m)| = L⁻¹ ‖𝓕(φ(·−τ))(ξ_m)‖`. -/
def multMode (φ : ℝ → ℝ) (τ L : ℝ) (m : ℤ) : ℝ :=
  L⁻¹ * ‖multiplierFT (fun x => φ (x - τ)) (freq L m)‖

theorem multMode_nonneg (φ : ℝ → ℝ) (τ : ℝ) {L : ℝ} (hL : 0 ≤ L) (m : ℤ) :
    0 ≤ multMode φ τ L m :=
  mul_nonneg (inv_nonneg.2 hL) (norm_nonneg _)

theorem hierKernel_summable {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Summable (fun j : ℕ => if J < j ∧ k ≤ j then a j * hierCoeff j k H else 0) := by
  obtain ⟨hs, -⟩ := hierarchy_sum_le_deriv hp ha J k (show (0 : ℝ) < H + 1 by linarith)
  refine hs.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
  · unfold hierCoeff; exact hierKernel_term_nonneg (fun j => (ha j).1) J k hH j
  · unfold hierCoeff
    split_ifs
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hH (by linarith) _) (by positivity)) (ha j).1
    · exact le_rfl

/-- The `j`-sum of the hierarchy coefficients, in `ℝ≥0∞`, is the kernel `K_{J,k}(H)`. -/
theorem tsum_ofReal_hier {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J k : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∑' j : ℕ, (if J < j ∧ k ≤ j then ENNReal.ofReal (a j) else 0) *
        ENNReal.ofReal (hierCoeff j k H) = ENNReal.ofReal (hierKernel a J k H) := by
  have h : ∀ j, (if J < j ∧ k ≤ j then ENNReal.ofReal (a j) else 0) *
      ENNReal.ofReal (hierCoeff j k H) =
      ENNReal.ofReal (if J < j ∧ k ≤ j then a j * hierCoeff j k H else 0) := by
    intro j
    split_ifs
    · rw [ENNReal.ofReal_mul (ha j).1]
    · simp
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by
    unfold hierCoeff; exact hierKernel_term_nonneg (fun j => (ha j).1) J k hH j)
    (hierKernel_summable hp ha J k hH)]
  rfl

/-- Generic exchange: pull the outer `j`-sum to the innermost position. -/
theorem tsum_swap_inner {ι : Type*} [Fintype ι] {N : ℕ} (u : ℕ → ℝ≥0∞) (A : ℝ≥0∞)
    (d : ℤ → ℝ≥0∞) (X : ℕ → ℤ → ι → (Fin N → ℤ) → ℝ≥0∞) :
    ∑' j, u j * (A * ∑' m, d m * ∑ x, ∑' n, X j m x n) =
      A * ∑' m, d m * ∑ x, ∑' n, ∑' j, u j * X j m x n := by
  simp only [← ENNReal.tsum_mul_left, Finset.mul_sum]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun m => ?_
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine sum_congr rfl fun x _ => ?_
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun n => tsum_congr fun j => ?_
  ring

/-- The per-degree term after the exchange. -/
def kTerm (a : ℕ → ℝ) (J k : ℕ) (L : ℝ) (φ : ℝ → ℝ) (τ : ℝ) {ι : ℕ → Type*}
    [∀ k, Fintype (ι k)] (β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
    ∑ x : ι k, kernelSector a J k L m (β k x)

/-- The `j/k` exchange: the interface's `j`-outer tail equals the `k`-outer sum of `kTerm`. -/
theorem tailSum_eq {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J : ℕ) {L : ℝ} (φ : ℝ → ℝ) (τ : ℝ)
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ) :
    ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) * ∑ x : ι k, sectorT j k L m (β k x)
      else 0) =
      ∑' k : ℕ, if 1 ≤ k then kTerm a J k L φ τ β else 0 := by
  set F : ℕ → ℕ → ℝ≥0∞ := fun j k => ENNReal.ofReal ((L ^ k)⁻¹) *
    ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) * ∑ x : ι k, sectorT j k L m (β k x) with hF
  have h1 : ∀ j, (if J < j then ENNReal.ofReal (a j) * ∑ k ∈ Icc 1 j, F j k else 0) =
      ∑' k, if J < j ∧ 1 ≤ k ∧ k ≤ j then ENNReal.ofReal (a j) * F j k else 0 := by
    intro j
    rw [tsum_eq_sum (s := Icc 1 j) (fun k hk => by
      rw [mem_Icc] at hk
      rw [if_neg (fun h => hk ⟨h.2.1, h.2.2⟩)])]
    by_cases hj : J < j
    · rw [if_pos hj, Finset.mul_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [if_pos ⟨hj, mem_Icc.1 hk⟩]
    · rw [if_neg hj]
      exact (sum_eq_zero fun k _ => if_neg fun h => hj h.1).symm
  show ∑' j, (if J < j then ENNReal.ofReal (a j) * ∑ k ∈ Icc 1 j, F j k else 0) = _
  simp_rw [h1]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun k => ?_
  by_cases hk : 1 ≤ k
  · rw [if_pos hk]
    have h2 : ∀ j, (if J < j ∧ 1 ≤ k ∧ k ≤ j then ENNReal.ofReal (a j) * F j k else 0) =
        (if J < j ∧ k ≤ j then ENNReal.ofReal (a j) else 0) * F j k := by
      intro j
      by_cases h : J < j ∧ k ≤ j
      · rw [if_pos ⟨h.1, hk, h.2⟩, if_pos h]
      · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2⟩), if_neg h, zero_mul]
    simp_rw [h2, hF, sectorT]
    rw [tsum_swap_inner]
    unfold kTerm
    congr 1
    refine tsum_congr fun m => ?_
    congr 1
    refine sum_congr rfl fun x _ => ?_
    unfold kernelSector
    refine tsum_congr fun n => ?_
    by_cases hn : ∑ i, n i = -m
    · simp only [if_pos hn]
      rw [← tsum_ofReal_hier hp ha J k (show 0 ≤ Hfreq L m n by unfold Hfreq; positivity),
        ← ENNReal.tsum_mul_right]
      refine tsum_congr fun j => ?_
      ring
    · simp [hn]
  · rw [if_neg hk]
    exact ENNReal.tsum_eq_zero.2 fun j => if_neg fun h => hk h.2.1

/-! ### Per-degree bounds -/

/-- The summable per-degree majorant `B_k = (2k+2)² D^{k+1} Cs^{k+1}/k! M² K₁^{2k} Kφ`. -/
def degreeBound (D Cs M K₁ Kφ : ℝ) (k : ℕ) : ℝ :=
  (((2 * k + 2 : ℕ) : ℝ)) ^ 2 *
    (D ^ (k + 1) * (Cs ^ (k + 1) / (k.factorial : ℝ)) * M ^ 2 * K₁ ^ (2 * k) * Kφ)

theorem degreeBound_nonneg {D Cs M K₁ Kφ : ℝ} (hD : 0 ≤ D) (hCs : 0 ≤ Cs) (hK₁ : 0 ≤ K₁)
    (hKφ : 0 ≤ Kφ) (k : ℕ) : 0 ≤ degreeBound D Cs M K₁ Kφ k := by
  unfold degreeBound; positivity

theorem degreeBound_summable {D Cs M K₁ Kφ : ℝ} (hD : 0 ≤ D) (hCs : 0 ≤ Cs) (hK₁ : 0 ≤ K₁)
    (hKφ : 0 ≤ Kφ) : Summable (degreeBound D Cs M K₁ Kφ) := by
  refine Summable.of_nonneg_of_le (degreeBound_nonneg hD hCs hK₁ hKφ)
    (fun k => ?_) ((Real.summable_pow_div_factorial (4 * D * Cs * K₁ ^ 2)).mul_left
      (4 * D * Cs * M ^ 2 * Kφ))
  have hn : ((2 * k + 2 : ℕ) : ℝ) ^ 2 ≤ 4 * 4 ^ k := by
    have h1 : k + 1 ≤ 2 ^ k := Nat.lt_two_pow_self
    have h2 : (2 * k + 2) ^ 2 ≤ 4 * 4 ^ k := by
      have : (4 : ℕ) ^ k = (2 ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this]
      nlinarith
    exact_mod_cast h2
  have hk0 : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  unfold degreeBound
  calc ((2 * k + 2 : ℕ) : ℝ) ^ 2 *
        (D ^ (k + 1) * (Cs ^ (k + 1) / (k.factorial : ℝ)) * M ^ 2 * K₁ ^ (2 * k) * Kφ)
      ≤ (4 * 4 ^ k) *
        (D ^ (k + 1) * (Cs ^ (k + 1) / (k.factorial : ℝ)) * M ^ 2 * K₁ ^ (2 * k) * Kφ) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 4 * D * Cs * M ^ 2 * Kφ * ((4 * D * Cs * K₁ ^ 2) ^ k / (k.factorial : ℝ)) := by
        rw [pow_mul, mul_pow, mul_pow, mul_pow, pow_succ, pow_succ]
        field_simp

/-- Multiplier-mode sum: `∑_m d_m S_m ≤ Z Kφ` from `S_m ≤ Z e_m`, `∑ d_m e_m ≤ Kφ`. -/
theorem mode_sum_le (d e : ℤ → ℝ) (hd : ∀ m, 0 ≤ d m) (S : ℤ → ℝ≥0∞) (Z : ℝ≥0∞)
    (hS : ∀ m, S m ≤ Z * ENNReal.ofReal (e m)) {K : ℝ}
    (hK : ∑' m, ENNReal.ofReal (d m * e m) ≤ ENNReal.ofReal K) :
    ∑' m, ENNReal.ofReal (d m) * S m ≤ Z * ENNReal.ofReal K := by
  calc ∑' m, ENNReal.ofReal (d m) * S m
      ≤ ∑' m, ENNReal.ofReal (d m) * (Z * ENNReal.ofReal (e m)) :=
        ENNReal.tsum_le_tsum fun m => by gcongr; exact hS m
    _ = Z * ∑' m, ENNReal.ofReal (d m * e m) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun m => ?_
        rw [ENNReal.ofReal_mul (hd m)]; ring
    _ ≤ Z * ENNReal.ofReal K := by gcongr

/-- Real form of the final per-degree constant. -/
theorem ofReal_degree_eq {L D X M K₁ Kφ : ℝ} (hL : 0 < L) (hD : 0 ≤ D) (hX : 0 ≤ X) (hK₁ : 0 ≤ K₁)
    (hKφ : 0 ≤ Kφ) (k : ℕ) :
    ENNReal.ofReal ((L ^ k)⁻¹) * (ENNReal.ofReal (D ^ (k + 1)) *
      (((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 * (ENNReal.ofReal X *
        (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.sqrt L * K₁) ^ (2 * k)))) *
      ENNReal.ofReal Kφ) =
    ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2 *
      (D ^ (k + 1) * X * M ^ 2 * K₁ ^ (2 * k) * Kφ)) := by
  have hY : 0 ≤ Real.sqrt L * K₁ := by positivity
  have hN : ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast]
  rw [hN, ← ENNReal.ofReal_pow hY, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ M ^ 2),
    ← ENNReal.ofReal_mul hX, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul' hKφ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hLk : (Real.sqrt L) ^ (2 * k) = L ^ k := by rw [pow_mul, Real.sq_sqrt hL.le]
  have hLk0 : (L ^ k) ≠ 0 := pow_ne_zero _ hL.ne'
  rw [mul_pow, hLk]
  field_simp

/-- Per-degree bound through the normalized kernel on a decidable family `P m` of tuples. -/
theorem kpred_le {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s Cs c : ℝ} {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) {J k : ℕ} {L C₁ M D Kφ : ℝ} (hL : 0 < L)
    (hC₁ : 0 ≤ C₁)
    (hker : ∀ (q : ℝ) (r : Fin (2 * k + 2) → ℝ), q + ∑ i, r i = 0 →
        ∃ i₁ i₂ : Fin (2 * k + 2), i₁ ≠ i₂ ∧
          hierKernel a J k ((|q| + ∑ i, |r i|) / 2) *
              ∏ i, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (r i)))⁻¹ ≤
            Cs ^ (k + 1) / (k.factorial : ℝ) *
              (if 1 ≤ (|q| + ∑ i, |r i|) / 2 then
                ((|q| + ∑ i, |r i|) / 2) ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) *
              Real.exp (p * b ^ (2 / p) / 2 * |q| ^ (2 / p)) *
              ∏ i ∈ (univ.erase i₁).erase i₂, Real.exp (-c * |r i| ^ (2 / p)))
    (hCs : 0 ≤ Cs)
    (hE : ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L))
    (hD : 0 ≤ D) (hKφ : 0 ≤ Kφ) (φ : ℝ → ℝ) (τ : ℝ)
    (hK : ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ)
    {ι : Type*} [Fintype ι] (hcard : (Fintype.card ι : ℝ) ≤ D ^ (k + 1))
    (P : ℤ → (Fin (2 * k + 2) → ℤ) → Prop) [∀ m, DecidablePred (P m)] (G : ℝ) (hG0 : 0 ≤ G)
    (hG : ∀ (m : ℤ) (n : Fin (2 * k + 2) → ℤ), ∑ i, n i = -m → P m n →
      (if 1 ≤ Hfreq L m n then Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) ≤ G)
    (β bb : ι → Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ x i t, 0 ≤ bb x i t)
    (hβ : ∀ x i t, β x i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb x i t)
    (hB : ∀ x i, ∑' t : ℤ, ENNReal.ofReal (bb x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
      ∑ x : ι, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ P m n then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
        else 0) ≤
      ENNReal.ofReal (G * degreeBound D Cs M ((C₁ + M ^ 2) / 2) Kφ k) := by
  set X : ℝ := Cs ^ (k + 1) / (k.factorial : ℝ) * G with hX
  have hX0 : 0 ≤ X := by positivity
  set Z₀ : ℝ≥0∞ := ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 * (ENNReal.ofReal X *
    (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) ^ (2 * k)))
    with hZ₀
  have hsec : ∀ m x, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ P m n then
      ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
      else 0) ≤ Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) := by
    intro m x
    refine (sector_bound_pred hp hS ha0 hL hC₁ hker hCs hE m (P m) G (hG m) (β x) (bb x) (hbb x)
      (hβ x) (hB x)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_mul hX0, hZ₀]
    ring
  have hsum : ∀ m, ∑ x : ι, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ P m n then
      ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
      else 0) ≤ (ENNReal.ofReal (D ^ (k + 1)) * Z₀) *
        ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) := by
    intro m
    calc _ ≤ ∑ _x : ι, Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) :=
          sum_le_sum fun x _ => hsec m x
      _ = (Fintype.card ι : ℝ≥0∞) *
          (Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (D ^ (k + 1)) *
          (Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard
      _ = _ := by ring
  have hmode := mode_sum_le (fun m => multMode φ τ L m)
    (fun m => Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))
    (fun m => multMode_nonneg φ τ hL.le m) _ _ hsum hK
  calc _ ≤ ENNReal.ofReal ((L ^ k)⁻¹) * ((ENNReal.ofReal (D ^ (k + 1)) * Z₀) *
        ENNReal.ofReal Kφ) := by gcongr
    _ = ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2 *
        (D ^ (k + 1) * X * M ^ 2 * ((C₁ + M ^ 2) / 2) ^ (2 * k) * Kφ)) :=
        ofReal_degree_eq hL hD hX0 (by positivity) hKφ k
    _ = _ := by
        congr 1
        rw [hX, degreeBound]
        ring

/-- The compact-frequency constant `C_R(k) = D^{k+1} Q_R^{2k+2} M² K₁^{2k} Kφ`. -/
def compactConst (D Q M K₁ Kφ : ℝ) (k : ℕ) : ℝ :=
  D ^ (k + 1) * Q ^ (2 * k + 2) * M ^ 2 * K₁ ^ (2 * k) * Kφ

/-- Per-degree compact-frequency bound on `H ≤ R`. -/
theorem kcompact_le {p b B : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s κ c : ℝ} (hκ0 : 0 < κ) (hs : 0 ≤ s)
    (hκ : ∀ r : ℝ, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun r))⁻¹ ≤
        κ * ((1 + |r|) ^ ((p - 1) / p / 2 + s) *
          Real.exp (-(p * b ^ (2 / p) / 2) * |r| ^ (2 / p))))
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) {J k : ℕ}
    {L C₁ M R D Kφ : ℝ} (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hR : 0 < R) (hc : 0 ≤ c) (hb : 0 < b)
    (hE : ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L))
    (hD : 0 ≤ D) (hKφ : 0 ≤ Kφ) (φ : ℝ → ℝ) (τ : ℝ)
    (hK : ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ)
    {ι : Type*} [Fintype ι] (hcard : (Fintype.card ι : ℝ) ≤ D ^ (k + 1))
    (β bb : ι → Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ x i t, 0 ≤ bb x i t)
    (hβ : ∀ x i t, β x i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb x i t)
    (hB : ∀ x i, ∑' t : ℤ, ENNReal.ofReal (bb x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) *
      ∑ x : ι, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
        else 0) ≤
      ENNReal.ofReal (compactConst D (κ * (1 + R) ^ ((p - 1) / p / 2 + s) *
        Real.exp (c * R ^ (2 / p))) M ((C₁ + M ^ 2) / 2) Kφ k * hierKernel a J k R) := by
  have hp0 : 0 < p := by linarith
  set Q : ℝ := κ * (1 + R) ^ ((p - 1) / p / 2 + s) * Real.exp (c * R ^ (2 / p)) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hKR0 : 0 ≤ hierKernel a J k R := hierKernel_nonneg (fun j => (ha j).1) J k hR.le
  set X : ℝ := hierKernel a J k R * Q ^ (2 * k + 2) with hX
  have hX0 : 0 ≤ X := by positivity
  set Z₀ : ℝ≥0∞ := ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 * (ENNReal.ofReal (X / ((2 * k + 2 : ℕ) : ℝ) ^ 2) *
    (ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (Real.sqrt L * ((C₁ + M ^ 2) / 2)) ^ (2 * k)))
    with hZ₀
  have hN0 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) ^ 2 := by positivity
  have hXN : ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 * ENNReal.ofReal (X / ((2 * k + 2 : ℕ) : ℝ) ^ 2) =
      ENNReal.ofReal X := by
    rw [show ((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2 = ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2) by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast],
      ← ENNReal.ofReal_mul hN0.le]
    congr 1
    field_simp
  have hsec : ∀ m x, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
      ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
      else 0) ≤ Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) := by
    intro m x
    refine (sector_bound_compact hp hS hκ0 hs hκ ha hL hC₁ hR hc hb hE m (β x) (bb x) (hbb x)
      (hβ x) (hB x)).trans ?_
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
    calc _ = Z₀ * 1 := by
          rw [mul_one, hZ₀, ← mul_assoc (((2 * k + 2 : ℕ) : ℝ≥0∞) ^ 2), hXN]
      _ ≤ _ := by gcongr
  have hsum : ∀ m, ∑ x : ι, ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
      ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β x i (n i))
      else 0) ≤ (ENNReal.ofReal (D ^ (k + 1)) * Z₀) *
        ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) := by
    intro m
    calc _ ≤ ∑ _x : ι, Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) :=
          sum_le_sum fun x _ => hsec m x
      _ = (Fintype.card ι : ℝ≥0∞) *
          (Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ ENNReal.ofReal (D ^ (k + 1)) *
          (Z₀ * ENNReal.ofReal (Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))) := by
          gcongr
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal hcard
      _ = _ := by ring
  have hmode := mode_sum_le (fun m => multMode φ τ L m)
    (fun m => Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))
    (fun m => multMode_nonneg φ τ hL.le m) _ _ hsum hK
  calc _ ≤ ENNReal.ofReal ((L ^ k)⁻¹) * ((ENNReal.ofReal (D ^ (k + 1)) * Z₀) *
        ENNReal.ofReal Kφ) := by gcongr
    _ = ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2 *
        (D ^ (k + 1) * (X / ((2 * k + 2 : ℕ) : ℝ) ^ 2) * M ^ 2 * ((C₁ + M ^ 2) / 2) ^ (2 * k) *
          Kφ)) :=
        ofReal_degree_eq hL hD (by positivity) (by positivity) hKφ k
    _ = _ := by
        congr 1
        rw [hX, compactConst]
        field_simp

/-- Splitting a sector at `H = R`. -/
theorem kernelSector_split (a : ℕ → ℝ) (J k : ℕ) (L : ℝ) (m : ℤ)
    (β : Fin (2 * k + 2) → ℤ → ℝ) (R : ℝ) :
    kernelSector a J k L m β =
      ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ R < Hfreq L m n then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0) +
      ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ Hfreq L m n ≤ R then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0) := by
  unfold kernelSector
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  by_cases hn : ∑ i, n i = -m
  · rcases lt_or_ge R (Hfreq L m n) with h | h
    · rw [if_pos hn, if_pos ⟨hn, h⟩, if_neg (fun h' => absurd h'.2 (not_le.2 h)), add_zero]
    · rw [if_pos hn, if_neg (fun h' => absurd h'.2 (not_lt.2 h)), if_pos ⟨hn, h⟩, zero_add]
  · simp [hn]

theorem kernelSector_true (a : ℕ → ℝ) (J k : ℕ) (L : ℝ) (m : ℤ)
    (β : Fin (2 * k + 2) → ℤ → ℝ) :
    kernelSector a J k L m β =
      ∑' n : Fin (2 * k + 2) → ℤ, (if ∑ i, n i = -m ∧ (fun (_ : ℤ) (_ : Fin (2 * k + 2) → ℤ) => True) m n then
        ENNReal.ofReal (hierKernel a J k (Hfreq L m n)) * ∏ i, ENNReal.ofReal (β i (n i)) else 0) := by
  unfold kernelSector
  simp only [and_true]

/-! ### The ε-argument (W5) -/

/-- Abstract W5 tail splitting: large degrees by the summable majorant, `H > R` by the gain
`R^{−g}`, the compact part by the hierarchy tail of finitely many degrees. -/
theorem eps_argument (Bk : ℕ → ℝ) (hB0 : ∀ k, 0 ≤ Bk k) (hBs : Summable Bk) {g : ℝ} (hg : 0 < g)
    (Ck : ℝ → ℕ → ℝ) (hC0 : ∀ R : ℝ, 1 ≤ R → ∀ k, 0 ≤ Ck R k) (hK : ℕ → ℕ → ℝ → ℝ)
    (hKt : ∀ (k : ℕ) (R : ℝ), 0 < R → ∀ δ : ℝ, 0 < δ → ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → hK J k R ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ f : ℕ → ℝ≥0∞, (∀ k, f k ≤ ENNReal.ofReal (Bk k)) →
      (∀ (k : ℕ) (R : ℝ), 1 ≤ R →
        f k ≤ ENNReal.ofReal (R ^ (-g) * Bk k) + ENNReal.ofReal (Ck R k * hK J k R)) →
      ∑' k, f k ≤ ENNReal.ofReal ε := by
  set T : ℝ := ∑' k, Bk k with hT
  have hT0 : 0 ≤ T := tsum_nonneg hB0
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨k₀, hk₀⟩ := ((tendsto_sum_nat_add Bk).eventually (gt_mem_nhds hε3)).exists
  have hRt : Tendsto (fun R : ℝ => R ^ (-g) * T) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hg).mul_const T
  obtain ⟨R, hRε, hR1⟩ := ((hRt.eventually (gt_mem_nhds hε3)).and (eventually_ge_atTop 1)).exists
  have hR0 : 0 < R := by linarith
  set E : ℝ := ε / 3 / ((k₀ : ℝ) + 1) with hE
  have hE0 : 0 < E := by positivity
  have hδ : ∀ k, 0 < E / (Ck R k + 1) := fun k => by have := hC0 R hR1 k; positivity
  choose Jk hJk using fun k => hKt k R hR0 (E / (Ck R k + 1)) (hδ k)
  refine ⟨(range k₀).sup Jk, fun J hJ f hf1 hf2 => ?_⟩
  set g1 : ℕ → ℝ≥0∞ := fun k => if k < k₀ then
    ENNReal.ofReal (R ^ (-g) * Bk k) + ENNReal.ofReal (Ck R k * hK J k R) else 0 with hg1
  set g2 : ℕ → ℝ := fun k => if k₀ ≤ k then Bk k else 0 with hg2
  have hpt : ∀ k, f k ≤ g1 k + ENNReal.ofReal (g2 k) := by
    intro k
    by_cases hk : k < k₀
    · simp only [hg1, hg2, if_pos hk, if_neg (not_le.2 hk), ENNReal.ofReal_zero, add_zero]
      exact hf2 k R hR1
    · simp only [hg1, hg2, if_neg hk, if_pos (not_lt.1 hk), zero_add]
      exact hf1 k
  have hg20 : ∀ k, 0 ≤ g2 k := fun k => by
    simp only [hg2]; split_ifs
    · exact hB0 k
    · exact le_rfl
  have hg2s : Summable g2 := hBs.of_nonneg_of_le hg20 (fun k => by
    simp only [hg2]; split_ifs
    · exact le_rfl
    · exact hB0 k)
  have h1 : ∑' k, g1 k ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    rw [tsum_eq_sum (s := range k₀) (fun k hk => by
      simp only [hg1]; rw [if_neg (by simpa using hk)])]
    have : ∀ k ∈ range k₀, g1 k =
        ENNReal.ofReal (R ^ (-g) * Bk k) + ENNReal.ofReal (Ck R k * hK J k R) :=
      fun k hk => if_pos (mem_range.1 hk)
    rw [sum_congr rfl this, sum_add_distrib]
    gcongr
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by have := hB0 k; positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_sum]
      calc R ^ (-g) * ∑ k ∈ range k₀, Bk k ≤ R ^ (-g) * T :=
            mul_le_mul_of_nonneg_left (hBs.sum_le_tsum _ (fun k _ => hB0 k)) (by positivity)
        _ ≤ ε / 3 := hRε.le
    · calc ∑ k ∈ range k₀, ENNReal.ofReal (Ck R k * hK J k R)
          ≤ ∑ _k ∈ range k₀, ENNReal.ofReal E := by
            refine sum_le_sum fun k hk => ENNReal.ofReal_le_ofReal ?_
            have hJ' : Jk k ≤ J := le_trans (le_sup hk) hJ
            have hle := hJk k J hJ'
            have hC := hC0 R hR1 k
            calc Ck R k * hK J k R ≤ Ck R k * (E / (Ck R k + 1)) :=
                  mul_le_mul_of_nonneg_left hle hC
              _ ≤ E := by
                  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
                  nlinarith
        _ = ENNReal.ofReal ((k₀ : ℝ) * E) := by
            rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal (ε / 3) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hE, mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith
  have h2 : ∑' k, ENNReal.ofReal (g2 k) ≤ ENNReal.ofReal (ε / 3) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hg20 hg2s]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← hg2s.sum_add_tsum_nat_add k₀]
    have hz : ∑ i ∈ range k₀, g2 i = 0 := sum_eq_zero fun i hi => by
      simp only [hg2]; rw [if_neg (by rw [mem_range] at hi; omega)]
    rw [hz, zero_add]
    have : ∀ i, g2 (i + k₀) = Bk (i + k₀) := fun i => by
      simp only [hg2]; rw [if_pos (by omega)]
    simp_rw [this]
    exact hk₀.le
  calc ∑' k, f k ≤ ∑' k, (g1 k + ENNReal.ofReal (g2 k)) := ENNReal.tsum_le_tsum hpt
    _ = ∑' k, g1 k + ∑' k, ENNReal.ofReal (g2 k) := ENNReal.tsum_add
    _ ≤ (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) + ENNReal.ofReal (ε / 3) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        congr 1; ring

/-! ### The W3–W5 deliverable -/

/-- **W3–W5 deliverable (uniform hierarchy tail).**  Fixed data: `p > 2`, `b > 0`, a convex reference
`S = evenSeries sc`, `0 ≤ s < 1 − 1/p`, a smooth multiplier `φ` with `tsupport φ ⊆ [−R₀, R₀]` and a
Gevrey bound of order `σ < p/2`, coefficients `0 ≤ a_j ≤ B ω_j`.  For every slot-count growth `D ≥ 0`
and radius `M` (any real; `M²` is the bound):
1. (normal convergence) one finite constant `T` bounds the whole tail, uniformly in `J`, `L ≥ 1`, `τ`,
   the slot families and the slot inputs;
2. (W-tail) for every `ε > 0` there is `J₀` such that the tail beyond any `J ≥ J₀` is `≤ ε`, uniformly in
   `L ≥ 1`, `τ`, the slot families and the slot inputs.
Slot families: `ι k` finite with `card (ι k) ≤ D^{k+1}`, inputs `β k x : Fin (2k+2) → ℤ → ℝ`, `β ≥ 0`,
`∑_t W(ξ_t) β(t)² ≤ M²` with `W = convexSobolevWeight` (DEF-WEIGHTED, `‖·‖²` of `X_{S,s,L}`).
(Scalar case: `ι k` = Dyck paths, `≤ 4^k`; derivative case: paths × slot `i₀`, `≤ 4^k (2k+2)`.) -/
theorem uniform_tail {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 - 1 / p)
    {σ C R₀ : ℝ} (hσ : 0 < σ) (hσp : σ < p / 2) (hC : 1 ≤ C) {φ : ℝ → ℝ} (hR₀ : 0 ≤ R₀)
    (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Set.Icc (-R₀) R₀) (hG : GevreyBound σ C φ)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j)
    (D M : ℝ) (hD : 0 ≤ D) :
    (∃ T : ℝ, ∀ (J : ℕ) (L : ℝ), 1 ≤ L → ∀ (τ : ℝ) (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) * ∑ x : ι k, sectorT j k L m (β k x)
        else 0) ≤ ENNReal.ofReal T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L → ∀ (τ : ℝ)
      (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m) * ∑ x : ι k, sectorT j k L m (β k x)
        else 0) ≤ ENNReal.ofReal ε) := by
  have hp0 : 0 < p := by linarith
  set B' : ℝ := max B 1 with hB'
  have ha' : ∀ j, 0 ≤ a j ∧ a j ≤ B' * factorialWeight p b j := fun j =>
    ⟨(ha j).1, (ha j).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (factorialWeight_nonneg p b j))⟩
  obtain ⟨Cs, c, hCs1, hc, hNK⟩ :=
    normalized_kernel hp hb (show 0 < B' from lt_of_lt_of_le one_pos (le_max_right _ _)) hS hs0
  obtain ⟨κ, hκ0, hκ⟩ := inv_sqrt_weight_le hp hb hS hs0
  obtain ⟨C₁, hC₁, hlat⟩ := lattice_exp_sum (c := 2 * c) (ρ := 2 / p) (by positivity) (by positivity)
  have hρσ : 2 / p < 1 / σ := by rw [div_lt_div_iff₀ hp0 hσ]; linarith
  obtain ⟨Kφ, hKφ, hmult⟩ := multiplier_lattice_bound hσ hC hR₀ hφ hφs hG (ρ := 2 / p)
    (C₀ := p * b ^ (2 / p) / 2) (by positivity) hρσ (by positivity)
  set K₁ : ℝ := (C₁ + M ^ 2) / 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hCs0 : 0 ≤ Cs := by linarith
  set g₁ : ℝ := (2 - 2 / p) - 2 * s with hg₁def
  have h2p : 0 < 2 - 2 / p := by
    have : 2 / p < 1 := by rw [div_lt_one hp0]; exact hp
    linarith
  have hg₁ : 0 < g₁ := by
    have : 2 / p = 2 * (1 / p) := by ring
    rw [hg₁def]; linarith
  have hgk : ∀ k : ℕ, 1 ≤ k → g₁ ≤ (k : ℝ) * (2 - 2 / p) - 2 * s := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_right hk1 h2p.le
    rw [hg₁def]; linarith
  have hE : ∀ L : ℝ, 1 ≤ L → ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L) := by
    intro L hL
    refine le_trans (le_of_eq (tsum_congr fun t => ?_)) (hlat L hL)
    congr 1
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hKm : ∀ L : ℝ, 1 ≤ L → ∀ τ : ℝ, ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ := by
    intro L hL τ
    obtain ⟨hsum, hle⟩ := hmult L hL τ
    calc ∑' m : ℤ, ENNReal.ofReal (multMode φ τ L m *
          Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))
        = ∑' m : ℤ, ENNReal.ofReal (L⁻¹ * (‖multiplierFT (fun x => φ (x - τ)) (2 * Real.pi * m / L)‖ *
          Real.exp (p * b ^ (2 / p) / 2 * |2 * Real.pi * m / L| ^ (2 / p)))) := by
          refine tsum_congr fun m => congrArg ENNReal.ofReal ?_
          simp only [multMode, freq]
          ring
      _ = ENNReal.ofReal (∑' m : ℤ, L⁻¹ * (‖multiplierFT (fun x => φ (x - τ)) (2 * Real.pi * m / L)‖ *
          Real.exp (p * b ^ (2 / p) / 2 * |2 * Real.pi * m / L| ^ (2 / p)))) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) (hsum.mul_left _)).symm
      _ ≤ ENNReal.ofReal Kφ := by
          rw [tsum_mul_left]
          exact ENNReal.ofReal_le_ofReal hle
  set Q : ℝ → ℝ := fun R => κ * (1 + R) ^ ((p - 1) / p / 2 + s) * Real.exp (c * R ^ (2 / p))
    with hQ
  have hbounds : ∀ (J : ℕ) (L : ℝ), 1 ≤ L → ∀ (τ : ℝ) (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      (∀ k, (if 1 ≤ k then kTerm a J k L φ τ β else 0) ≤
        ENNReal.ofReal (degreeBound D Cs M K₁ Kφ k)) ∧
      (∀ (k : ℕ) (R : ℝ), 1 ≤ R → (if 1 ≤ k then kTerm a J k L φ τ β else 0) ≤
        ENNReal.ofReal (R ^ (-g₁) * degreeBound D Cs M K₁ Kφ k) +
        ENNReal.ofReal (compactConst D (Q R) M K₁ Kφ k * hierKernel a J k R)) := by
    intro J L hL τ ι _ hcard β hβ0 hβM
    have hL0 : 0 < L := by linarith
    set W : ℝ → ℝ := (convexSobolevWeight (by linarith) hS s).toFun with hW
    have hWpos : ∀ t, 0 < W t := fun t => (convexSobolevWeight (by linarith) hS s).pos t
    set bb : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ :=
      fun k x i t => Real.sqrt (W (freq L t)) * β k x i t with hbbdef
    have hbb : ∀ k x i t, 0 ≤ bb k x i t := fun k x i t =>
      mul_nonneg (Real.sqrt_nonneg _) (hβ0 k x i t)
    have hβeq : ∀ k x i t, β k x i t = (Real.sqrt (W (freq L t)))⁻¹ * bb k x i t := by
      intro k x i t
      simp only [hbbdef]
      rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hWpos _)).ne', one_mul]
    have hB : ∀ k x i, ∑' t : ℤ, ENNReal.ofReal (bb k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
      intro k x i
      refine le_trans (le_of_eq (tsum_congr fun t => ?_)) (hβM k x i)
      simp only [hbbdef]
      rw [mul_pow, Real.sq_sqrt (hWpos _).le]
    constructor
    · intro k
      split_ifs with hk
      · unfold kTerm
        simp_rw [kernelSector_true]
        have h := kpred_le hp hS (fun j => (ha' j).1) hL0 hC₁ (hNK a ha' J k hk) hCs0 (hE L hL)
          hD hKφ φ τ (hKm L hL τ) (hcard k) (fun _ _ => True) 1 zero_le_one
          (fun m n _ _ => by
            split_ifs with h1
            · exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hgk k hk, hg₁])
            · exact le_rfl)
          (β k) (bb k) (hbb k) (hβeq k) (hB k)
        rwa [one_mul] at h
      · exact zero_le
    · intro k R hR1
      split_ifs with hk
      · unfold kTerm
        simp_rw [kernelSector_split _ _ _ _ _ _ R, sum_add_distrib, mul_add]
        rw [ENNReal.tsum_add, mul_add]
        refine add_le_add ?_ ?_
        · exact kpred_le hp hS (fun j => (ha' j).1) hL0 hC₁ (hNK a ha' J k hk) hCs0 (hE L hL)
            hD hKφ φ τ (hKm L hL τ) (hcard k) (fun m n => R < Hfreq L m n) (R ^ (-g₁))
            (Real.rpow_nonneg (by linarith) _)
            (fun m n _ hP => by
              have h1H : 1 ≤ Hfreq L m n := by linarith
              rw [if_pos h1H]
              calc Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s))
                  ≤ R ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) :=
                    Real.rpow_le_rpow_of_nonpos (by linarith) hP.le (by linarith [hgk k hk])
                _ ≤ R ^ (-g₁) :=
                    Real.rpow_le_rpow_of_exponent_le hR1 (by linarith [hgk k hk]))
            (β k) (bb k) (hbb k) (hβeq k) (hB k)
        · exact kcompact_le hp hS hκ0 hs0 hκ ha' hL0 hC₁ (by linarith) hc.le hb (hE L hL) hD hKφ
            φ τ (hKm L hL τ) (hcard k) (β k) (bb k) (hbb k) (hβeq k) (hB k)
      · exact zero_le
  refine ⟨⟨∑' k, degreeBound D Cs M K₁ Kφ k,
    fun J L hL τ ι _ hcard β hβ0 hβM => ?_⟩, fun ε hε => ?_⟩
  · rw [tailSum_eq hp0 ha' J φ τ β]
    calc ∑' k : ℕ, (if 1 ≤ k then kTerm a J k L φ τ β else 0)
        ≤ ∑' k : ℕ, ENNReal.ofReal (degreeBound D Cs M K₁ Kφ k) :=
          ENNReal.tsum_le_tsum (hbounds J L hL τ ι hcard β hβ0 hβM).1
      _ = ENNReal.ofReal (∑' k, degreeBound D Cs M K₁ Kφ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (degreeBound_nonneg hD hCs0 hK₁0 hKφ)
            (degreeBound_summable hD hCs0 hK₁0 hKφ)).symm
  · obtain ⟨J₀, hJ₀⟩ := eps_argument (degreeBound D Cs M K₁ Kφ)
      (degreeBound_nonneg hD hCs0 hK₁0 hKφ) (degreeBound_summable hD hCs0 hK₁0 hKφ) hg₁
      (fun R k => compactConst D (Q R) M K₁ Kφ k)
      (fun R hR k => by
        have hQ0 : 0 ≤ Q R := by simp only [hQ]; positivity
        unfold compactConst; positivity)
      (fun J k R => hierKernel a J k R)
      (fun k R hR δ hδ => hierKernel_tail_small hp0 ha' k hR δ hδ) ε hε
    refine ⟨J₀, fun J hJ L hL τ ι _ hcard β hβ0 hβM => ?_⟩
    rw [tailSum_eq hp0 ha' J φ τ β]
    obtain ⟨h1, h2⟩ := hbounds J L hL τ ι hcard β hβ0 hβM
    exact hJ₀ J hJ _ h1 h2

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
