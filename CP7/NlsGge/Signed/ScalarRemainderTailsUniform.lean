import NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic.Tail

set_option autoImplicit false

/-!
# FP-10: the MO-15 uniform hierarchy tail with a general nonnegative mode weight (hard-chain, round 35)

Mechanical generalization of the CERTIFIED MO-15 block W5 (`MO15Analytic/Tail.lean`, lines 94-154, 224-384, 516-678):
the multiplier mode modulus `multMode φ τ L m` is replaced by an arbitrary nonnegative mode weight `d : ℤ → ℝ` satisfying the
same summed exponential bound `∑_m d_m e^{(p b^{2/p}/2)|ξ_m|^{2/p}} ≤ Kφ` (the only property the original proofs use: nonnegativity,
via `mode_sum_le`, and that bound).  All analytic inputs (`normalized_kernel`, `inv_sqrt_weight_le`, `lattice_exp_sum`,
`sector_bound_pred`, `sector_bound_compact`, `hierKernel_*`, `eps_argument`, `degreeBound*`, `compactConst`, `ofReal_degree_eq`) are
REUSED UNCHANGED.  The periodic FP-10 case is `d = δ₀` (single multiplier mode `m = 0`, `Kφ = 1`): `uniform_tail_periodic`.
Proof texts are those of the certified file with `multMode φ τ L m ↦ d m`, `multMode_nonneg ↦ hd`.
-/

noncomputable section
open Finset NlsGge.Signed Filter Topology
open scoped ENNReal ContDiff

namespace NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic

open NlsGge.InfiniteVolume NlsGge.InfiniteVolume.Analysis

def kTermD (a : ℕ → ℝ) (J k : ℕ) (L : ℝ) (d : ℤ → ℝ) {ι : ℕ → Type*}
    [∀ k, Fintype (ι k)] (β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (d m) *
    ∑ x : ι k, kernelSector a J k L m (β k x)

/-- The `j/k` exchange: the interface's `j`-outer tail equals the `k`-outer sum of `kTerm`. -/
theorem tailSum_eqD {p b B : ℝ} (hp : 0 < p) {a : ℕ → ℝ}
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) (J : ℕ) {L : ℝ} (d : ℤ → ℝ)
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)] (β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ) :
    ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (d m) * ∑ x : ι k, sectorT j k L m (β k x)
      else 0) =
      ∑' k : ℕ, if 1 ≤ k then kTermD a J k L d β else 0 := by
  set F : ℕ → ℕ → ℝ≥0∞ := fun j k => ENNReal.ofReal ((L ^ k)⁻¹) *
    ∑' m : ℤ, ENNReal.ofReal (d m) * ∑ x : ι k, sectorT j k L m (β k x) with hF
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
    unfold kTermD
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


theorem kpred_leD {p b : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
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
    (hD : 0 ≤ D) (hKφ : 0 ≤ Kφ) (d : ℤ → ℝ) (hd : ∀ m, 0 ≤ d m)
    (hK : ∑' m : ℤ, ENNReal.ofReal (d m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ)
    {ι : Type*} [Fintype ι] (hcard : (Fintype.card ι : ℝ) ≤ D ^ (k + 1))
    (P : ℤ → (Fin (2 * k + 2) → ℤ) → Prop) [∀ m, DecidablePred (P m)] (G : ℝ) (hG0 : 0 ≤ G)
    (hG : ∀ (m : ℤ) (n : Fin (2 * k + 2) → ℤ), ∑ i, n i = -m → P m n →
      (if 1 ≤ Hfreq L m n then Hfreq L m n ^ (-((k : ℝ) * (2 - 2 / p) - 2 * s)) else 1) ≤ G)
    (β bb : ι → Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ x i t, 0 ≤ bb x i t)
    (hβ : ∀ x i t, β x i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb x i t)
    (hB : ∀ x i, ∑' t : ℤ, ENNReal.ofReal (bb x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (d m) *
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
  have hmode := mode_sum_le (fun m => d m)
    (fun m => Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))
    (fun m => hd m) _ _ hsum hK
  calc _ ≤ ENNReal.ofReal ((L ^ k)⁻¹) * ((ENNReal.ofReal (D ^ (k + 1)) * Z₀) *
        ENNReal.ofReal Kφ) := by gcongr
    _ = ENNReal.ofReal (((2 * k + 2 : ℕ) : ℝ) ^ 2 *
        (D ^ (k + 1) * X * M ^ 2 * ((C₁ + M ^ 2) / 2) ^ (2 * k) * Kφ)) :=
        ofReal_degree_eq hL hD hX0 (by positivity) hKφ k
    _ = _ := by
        congr 1
        rw [hX, degreeBound]
        ring


/-- Per-degree compact-frequency bound on `H ≤ R`. -/
theorem kcompact_leD {p b B : ℝ} (hp : 2 < p) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc)
    {s κ c : ℝ} (hκ0 : 0 < κ) (hs : 0 ≤ s)
    (hκ : ∀ r : ℝ, (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun r))⁻¹ ≤
        κ * ((1 + |r|) ^ ((p - 1) / p / 2 + s) *
          Real.exp (-(p * b ^ (2 / p) / 2) * |r| ^ (2 / p))))
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j) {J k : ℕ}
    {L C₁ M R D Kφ : ℝ} (hL : 0 < L) (hC₁ : 0 ≤ C₁) (hR : 0 < R) (hc : 0 ≤ c) (hb : 0 < b)
    (hE : ∑' t : ℤ, ENNReal.ofReal (Real.exp (-c * |freq L t| ^ (2 / p)) ^ 2) ≤
      ENNReal.ofReal (C₁ * L))
    (hD : 0 ≤ D) (hKφ : 0 ≤ Kφ) (d : ℤ → ℝ) (hd : ∀ m, 0 ≤ d m)
    (hK : ∑' m : ℤ, ENNReal.ofReal (d m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ)
    {ι : Type*} [Fintype ι] (hcard : (Fintype.card ι : ℝ) ≤ D ^ (k + 1))
    (β bb : ι → Fin (2 * k + 2) → ℤ → ℝ) (hbb : ∀ x i t, 0 ≤ bb x i t)
    (hβ : ∀ x i t, β x i t =
      (Real.sqrt ((convexSobolevWeight (by linarith) hS s).toFun (freq L t)))⁻¹ * bb x i t)
    (hB : ∀ x i, ∑' t : ℤ, ENNReal.ofReal (bb x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) :
    ENNReal.ofReal ((L ^ k)⁻¹) * ∑' m : ℤ, ENNReal.ofReal (d m) *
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
  have hmode := mode_sum_le (fun m => d m)
    (fun m => Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p)))
    (fun m => hd m) _ _ hsum hK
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

/-- The uniform hierarchy tail (certified `uniform_tail`) for a general nonnegative mode weight `d`. -/
theorem uniform_tailD {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 - 1 / p)
    (d : ℤ → ℝ) (hd : ∀ m, 0 ≤ d m) {Kφ : ℝ} (hKφ : 0 ≤ Kφ)
    (hKm : ∀ L : ℝ, 1 ≤ L → ∑' m : ℤ, ENNReal.ofReal (d m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal Kφ)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j)
    (D M : ℝ) (hD : 0 ≤ D) :
    (∃ T : ℝ, ∀ (J : ℕ) (L : ℝ), 1 ≤ L → ∀ (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (d m) * ∑ x : ι k, sectorT j k L m (β k x)
        else 0) ≤ ENNReal.ofReal T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) *
          ∑' m : ℤ, ENNReal.ofReal (d m) * ∑ x : ι k, sectorT j k L m (β k x)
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
  set Q : ℝ → ℝ := fun R => κ * (1 + R) ^ ((p - 1) / p / 2 + s) * Real.exp (c * R ^ (2 / p))
    with hQ
  have hbounds : ∀ (J : ℕ) (L : ℝ), 1 ≤ L → ∀ (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      (∀ k, (if 1 ≤ k then kTermD a J k L d β else 0) ≤
        ENNReal.ofReal (degreeBound D Cs M K₁ Kφ k)) ∧
      (∀ (k : ℕ) (R : ℝ), 1 ≤ R → (if 1 ≤ k then kTermD a J k L d β else 0) ≤
        ENNReal.ofReal (R ^ (-g₁) * degreeBound D Cs M K₁ Kφ k) +
        ENNReal.ofReal (compactConst D (Q R) M K₁ Kφ k * hierKernel a J k R)) := by
    intro J L hL ι _ hcard β hβ0 hβM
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
      · unfold kTermD
        simp_rw [kernelSector_true]
        have h := kpred_leD hp hS (fun j => (ha' j).1) hL0 hC₁ (hNK a ha' J k hk) hCs0 (hE L hL)
          hD hKφ d hd (hKm L hL) (hcard k) (fun _ _ => True) 1 zero_le_one
          (fun m n _ _ => by
            split_ifs with h1
            · exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith [hgk k hk, hg₁])
            · exact le_rfl)
          (β k) (bb k) (hbb k) (hβeq k) (hB k)
        rwa [one_mul] at h
      · exact zero_le
    · intro k R hR1
      split_ifs with hk
      · unfold kTermD
        simp_rw [kernelSector_split _ _ _ _ _ _ R, sum_add_distrib, mul_add]
        rw [ENNReal.tsum_add, mul_add]
        refine add_le_add ?_ ?_
        · exact kpred_leD hp hS (fun j => (ha' j).1) hL0 hC₁ (hNK a ha' J k hk) hCs0 (hE L hL)
            hD hKφ d hd (hKm L hL) (hcard k) (fun m n => R < Hfreq L m n) (R ^ (-g₁))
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
        · exact kcompact_leD hp hS hκ0 hs0 hκ ha' hL0 hC₁ (by linarith) hc.le hb (hE L hL) hD hKφ
            d hd (hKm L hL) (hcard k) (β k) (bb k) (hbb k) (hβeq k) (hB k)
      · exact zero_le
  refine ⟨⟨∑' k, degreeBound D Cs M K₁ Kφ k,
    fun J L hL ι _ hcard β hβ0 hβM => ?_⟩, fun ε hε => ?_⟩
  · rw [tailSum_eqD hp0 ha' J d β]
    calc ∑' k : ℕ, (if 1 ≤ k then kTermD a J k L d β else 0)
        ≤ ∑' k : ℕ, ENNReal.ofReal (degreeBound D Cs M K₁ Kφ k) :=
          ENNReal.tsum_le_tsum (hbounds J L hL ι hcard β hβ0 hβM).1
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
    refine ⟨J₀, fun J hJ L hL ι _ hcard β hβ0 hβM => ?_⟩
    rw [tailSum_eqD hp0 ha' J d β]
    obtain ⟨h1, h2⟩ := hbounds J L hL ι hcard β hβ0 hβM
    exact hJ₀ J hJ _ h1 h2


/-- The single multiplier mode `m = 0` of the periodic (unlocalized) remainder. -/
def periodicMode (m : ℤ) : ℝ := if m = 0 then 1 else 0

theorem periodicMode_nonneg (m : ℤ) : 0 ≤ periodicMode m := by
  unfold periodicMode; split_ifs <;> norm_num

theorem periodicMode_sum (f : ℤ → ℝ≥0∞) :
    ∑' m : ℤ, ENNReal.ofReal (periodicMode m) * f m = f 0 := by
  rw [tsum_eq_single 0 (fun m hm => by simp [periodicMode, hm])]
  simp [periodicMode]

/-- **Periodic (FP-10) uniform hierarchy tail**: the certified MO-15 bound with the single mode `m = 0`. -/
theorem uniform_tail_periodic {p b B : ℝ} (hp : 2 < p) (hb : 0 < b) {sc : ℕ → ℝ}
    (hS : IsConvexReference p b sc) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1 - 1 / p)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j ∧ a j ≤ B * factorialWeight p b j)
    (D M : ℝ) (hD : 0 ≤ D) :
    (∃ T : ℝ, ∀ (J : ℕ) (L : ℝ), 1 ≤ L → ∀ (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) * ∑ x : ι k, sectorT j k L 0 (β k x)
        else 0) ≤ ENNReal.ofReal T) ∧
    (∀ ε : ℝ, 0 < ε → ∃ J₀ : ℕ, ∀ J : ℕ, J₀ ≤ J → ∀ L : ℝ, 1 ≤ L →
      ∀ (ι : ℕ → Type) [∀ k, Fintype (ι k)],
      (∀ k, (Fintype.card (ι k) : ℝ) ≤ D ^ (k + 1)) →
      ∀ β : (k : ℕ) → ι k → Fin (2 * k + 2) → ℤ → ℝ, (∀ k x i t, 0 ≤ β k x i t) →
      (∀ k x i, ∑' t : ℤ, ENNReal.ofReal ((convexSobolevWeight (by linarith) hS s).toFun (freq L t) *
        β k x i t ^ 2) ≤ ENNReal.ofReal (M ^ 2)) →
      ∑' j : ℕ, (if J < j then ENNReal.ofReal (a j) *
        ∑ k ∈ Icc 1 j, ENNReal.ofReal ((L ^ k)⁻¹) * ∑ x : ι k, sectorT j k L 0 (β k x)
        else 0) ≤ ENNReal.ofReal ε) := by
  have hp0 : 0 < p := by linarith
  have hK : ∀ L : ℝ, 1 ≤ L → ∑' m : ℤ, ENNReal.ofReal (periodicMode m *
      Real.exp (p * b ^ (2 / p) / 2 * |freq L m| ^ (2 / p))) ≤ ENNReal.ofReal 1 := by
    intro L _
    rw [tsum_eq_single 0 (fun m hm => by simp [periodicMode, hm])]
    simp [periodicMode, freq, Real.zero_rpow (by positivity : (2 / p) ≠ 0)]
  obtain ⟨⟨T, hT⟩, htail⟩ := uniform_tailD hp hb hS hs0 hs1 periodicMode periodicMode_nonneg zero_le_one hK ha D M hD
  refine ⟨⟨T, fun J L hL ι _ hcard β hβ0 hβM => ?_⟩, fun ε hε => ?_⟩
  · have h := hT J L hL ι hcard β hβ0 hβM
    simp_rw [periodicMode_sum] at h
    exact h
  · obtain ⟨J₀, hJ₀⟩ := htail ε hε
    refine ⟨J₀, fun J hJ L hL ι _ hcard β hβ0 hβM => ?_⟩
    have h := hJ₀ J hJ L hL ι hcard β hβ0 hβM
    simp_rw [periodicMode_sum] at h
    exact h

end NlsGge.InfiniteVolume.PositiveEnergy.MO15Analytic
