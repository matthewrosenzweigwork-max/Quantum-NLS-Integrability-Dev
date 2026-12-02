import LiebLiniger.FixedPeriod.Conditional.Nls004Defs

/-! Exact coefficients and elementary symbol properties for the geometric NLS-004 weight. -/

set_option autoImplicit false
noncomputable section

namespace LiebLiniger.FixedPeriod.Conditional.Nls004

open NlsGge NlsGge.Weights NlsGge.Pilot

/-- A term of the rescaled symbol is the literal geometric power term. -/
theorem weightTerm_geometric (b : ℝ) (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm (geom b c) r j = alpha b c j * r ^ (2 * j) := by
  simp only [weightTerm, coefficient, geom, alpha]

/-- A term of the symbol at the dilated argument has the same geometric coefficient. -/
theorem weightTerm_dilated (b : ℝ) (c : ℕ → ℝ) (r : ℝ) (j : ℕ) :
    weightTerm c (b * r) j = alpha b c j * r ^ (2 * j) := by
  simp only [weightTerm, coefficient, alpha]
  rw [mul_pow]
  ring

/-- The complete geometric series for `V` is the original weight at `b*r`.
The coefficient bounds are used only on the base sequence `c`. -/
theorem V_hasSum_geometric (lo up b : ℝ) (hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (r : ℝ) :
    HasSum (fun j : ℕ => alpha b d.val j * r ^ (2 * j)) (V b d.val r) := by
  have hs : Summable (weightTerm d.val (b * r)) :=
    weightTerm_summable lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * r)
  have hsum := hs.hasSum
  have hfun : (fun j : ℕ => alpha b d.val j * r ^ (2 * j)) =
      (fun j : ℕ => weightTerm d.val (b * r) j) := by
    funext j
    exact (weightTerm_dilated b d.val r j).symm
  rw [hfun]
  simpa only [V, weight] using hsum

/-- The geometric numerator sequence gives exactly the same complete weight,
by equality of each term; no summability assumption on the geometric sequence is needed. -/
theorem weight_geom_eq_dilated (b : ℝ) (c : ℕ → ℝ) (r : ℝ) :
    weight (geom b c) r = weight c (b * r) := by
  change (∑' j : ℕ, weightTerm (geom b c) r j) =
    ∑' j : ℕ, weightTerm c (b * r) j
  exact tsum_congr (fun j => by
    calc
      weightTerm (geom b c) r j = alpha b c j * r ^ (2 * j) := weightTerm_geometric b c r j
      _ = weightTerm c (b * r) j := (weightTerm_dilated b c r j).symm)

/-- The physical-period coefficient is the geometric coefficient at scale `L⁻¹`. -/
theorem periodScaledCoefficients_eq (L : ℝ) (hL : 0 < L)
    (c : ℕ → ℝ) (j : ℕ) :
    LiebLiniger.FixedPeriod.Classical.periodScaledCoefficients L c j =
      (c j / L) * (L⁻¹) ^ (2 * j) := by
  have hLne : L ≠ 0 := ne_of_gt hL
  simp only [LiebLiniger.FixedPeriod.Classical.periodScaledCoefficients]
  rw [pow_add, pow_one]
  field_simp [hLne]
  have hpow : L ^ (2 * j) * (1 / L) ^ (2 * j) = 1 := by
    rw [div_eq_mul_inv, one_mul, ← mul_pow, mul_inv_cancel₀ hLne, one_pow]
  rw [mul_assoc, hpow, mul_one]

/-- Rewrite a geometric monomial using its common scale factor. -/
private theorem weightTerm_dilated_scale (c : ℕ → ℝ) (b x : ℝ) (j : ℕ) :
    weightTerm c (b * x) j = (coefficient c j * b ^ (2 * j)) * x ^ (2 * j) := by
  rw [weightTerm, mul_pow]
  ring

/-- Even powers agree with the same power of the absolute value. -/
private theorem evenPower_abs (x : ℝ) (j : ℕ) :
    x ^ (2 * j) = |x| ^ (2 * j) := by
  calc
    x ^ (2 * j) = |x ^ (2 * j)| :=
      (abs_of_nonneg (by rw [pow_mul]; positivity)).symm
    _ = |x| ^ (2 * j) := abs_pow x (2 * j)

/-- An even natural power is convex on the whole real line. -/
private theorem evenPower_convexOn (j : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => x ^ (2 * j)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t u ht hu htu
  have hpow := (convexOn_pow (2 * j) :
      ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun z : ℝ => z ^ (2 * j))).2
    (abs_nonneg x) (abs_nonneg y) ht hu htu
  have hpow' : (t * |x| + u * |y|) ^ (2 * j) ≤
      t * |x| ^ (2 * j) + u * |y| ^ (2 * j) := by
    simpa only [smul_eq_mul] using hpow
  have habs : |t * x + u * y| ≤ t * |x| + u * |y| := by
    calc
      |t * x + u * y| = ‖t * x + u * y‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖t * x‖ + ‖u * y‖ := norm_add_le _ _
      _ = t * |x| + u * |y| := by
        simp [Real.norm_eq_abs, abs_of_nonneg ht, abs_of_nonneg hu]
  have hpow_mono := pow_le_pow_left₀ (abs_nonneg (t * x + u * y)) habs (2 * j)
  calc
    (t * x + u * y) ^ (2 * j) = |t * x + u * y| ^ (2 * j) :=
      evenPower_abs (t * x + u * y) j
    _ ≤ (t * |x| + u * |y|) ^ (2 * j) := hpow_mono
    _ ≤ t * |x| ^ (2 * j) + u * |y| ^ (2 * j) := hpow'
    _ = t * x ^ (2 * j) + u * y ^ (2 * j) := by
      rw [← evenPower_abs x j, ← evenPower_abs y j]

/-- The geometric monomial in the symbol is convex for each index. -/
private theorem weightTerm_dilated_convexOn (lo : ℝ) (c : ℕ → ℝ)
    (hlo : 0 < lo) (hc : ∀ j : ℕ, lo ≤ c j) (b : ℝ) (hb : 0 < b) (j : ℕ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => weightTerm c (b * x) j) := by
  have hcoef : 0 ≤ coefficient c j * b ^ (2 * j) := by
    exact mul_nonneg (le_of_lt (coefficient_pos lo c hlo hc j)) (by positivity)
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t u ht hu htu
  simp only [smul_eq_mul]
  rw [weightTerm_dilated_scale, weightTerm_dilated_scale, weightTerm_dilated_scale]
  have hpow' : (t * x + u * y) ^ (2 * j) ≤
      t * x ^ (2 * j) + u * y ^ (2 * j) := by
    exact (evenPower_convexOn j).2 (Set.mem_univ x) (Set.mem_univ y)
      ht hu htu
  calc
    (coefficient c j * b ^ (2 * j)) * (t * x + u * y) ^ (2 * j) ≤
        (coefficient c j * b ^ (2 * j)) *
          (t * x ^ (2 * j) + u * y ^ (2 * j)) :=
      mul_le_mul_of_nonneg_left hpow' hcoef
    _ = t * ((coefficient c j * b ^ (2 * j)) * x ^ (2 * j)) +
        u * ((coefficient c j * b ^ (2 * j)) * y ^ (2 * j)) := by ring

/-- The geometric symbol is even. -/
theorem V_even (b : ℝ) (c : ℕ → ℝ) (r : ℝ) :
    V b c r = V b c (-r) := by
  change weight c (b * r) = weight c (b * (-r))
  rw [show b * (-r) = -(b * r) by ring, weight_even]

/-- The geometric symbol is strictly positive for bounded positive base coefficients. -/
theorem V_pos (lo up b : ℝ) (hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (r : ℝ) :
    0 < V b d.val r := by
  change 0 < weight d.val (b * r)
  exact weight_pos lo up d.val hlo
    (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * r)

/-- The geometric symbol is convex on the full real line. Each positive even-power
term is convex, and its pointwise sum is the convergent weight series. -/
theorem V_convexOn (lo up b : ℝ) (hlo : 0 < lo) (_hlu : lo ≤ up)
    (d : BoundedCoefficients lo up) (hb : 0 < b) :
    ConvexOn ℝ Set.univ (V b d.val) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ t u ht hu htu
  have hsx : Summable (weightTerm d.val (b * x)) :=
    weightTerm_summable lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * x)
  have hsy : Summable (weightTerm d.val (b * y)) :=
    weightTerm_summable lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2) (b * y)
  have hsz : Summable (weightTerm d.val (b * (t * x + u * y))) :=
    weightTerm_summable lo up d.val hlo
      (fun j => (d.property.2.2 j).1) (fun j => (d.property.2.2 j).2)
      (b * (t * x + u * y))
  have hsum : HasSum
      (fun j : ℕ => t * weightTerm d.val (b * x) j + u * weightTerm d.val (b * y) j)
      (t * (∑' j : ℕ, weightTerm d.val (b * x) j) +
        u * (∑' j : ℕ, weightTerm d.val (b * y) j)) :=
    (hsx.hasSum.mul_left t).add (hsy.hasSum.mul_left u)
  have hterm (j : ℕ) :
      weightTerm d.val (b * (t * x + u * y)) j ≤
        t * weightTerm d.val (b * x) j + u * weightTerm d.val (b * y) j := by
    exact (weightTerm_dilated_convexOn lo d.val hlo
      (fun k => (d.property.2.2 k).1) b hb j).2
      (Set.mem_univ x) (Set.mem_univ y) ht hu htu
  change (∑' j : ℕ, weightTerm d.val (b * (t * x + u * y)) j) ≤
    t * (∑' j : ℕ, weightTerm d.val (b * x) j) +
      u * (∑' j : ℕ, weightTerm d.val (b * y) j)
  exact (hsz.tsum_le_tsum hterm hsum.summable).trans_eq hsum.tsum_eq

end LiebLiniger.FixedPeriod.Conditional.Nls004
