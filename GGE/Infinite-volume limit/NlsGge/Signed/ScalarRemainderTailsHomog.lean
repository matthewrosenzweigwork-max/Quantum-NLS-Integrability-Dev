import NlsGge.InfiniteVolume.PositiveEnergy.RemainderFDeriv

/-!
# FP-10 clause (3), entire series: homogeneous components of `R_{j,T}` as continuous multilinear maps
(hard-chain, round 39)

On the convex carrier `X_{S,s,T}` the certified jet representation (`weightedRemainder_eq`) writes
`R_{j,T}(c) = ∫₀ᵀ Q_j(jets c)`, `Q_j = ρ_j − X_{j,re}² − X_{j,im}²` a real polynomial in the real-linear
continuous jet maps `jetCLM`.  For every degree `n`, `homCMM j n` is the continuous `n`-linear map obtained from
the monomials of degree `n` of `Q_j` (`∫ ∘ product ∘ jets`); its diagonal is `∫ aeval(jets)(homogeneousComponent n Q_j)`,
and `R_{j,T}(c) = ∑_{n ≤ deg Q_j} homCMM j n (c,…,c)` (`sum_homogeneousComponent`).
-/

set_option autoImplicit false
open scoped ContDiff ENNReal

namespace NlsGge.InfiniteVolume.PositiveEnergy

open NlsGge.InfiniteVolume NlsGge.Signed

noncomputable section

/-- `Q_j = ρ_j − X_{j,re}² − X_{j,im}²` -/
def remPoly (j : ℕ) : MvPolynomial (Fin (j + 1) × Bool) ℝ :=
  NlsGge.Hierarchy.Positive.rhoPoly j - MvPolynomial.X (Fin.last j, false) ^ 2 -
    MvPolynomial.X (Fin.last j, true) ^ 2

theorem multiset_map_prod {σ A : Type*} [CommMonoid A] (m : σ →₀ ℕ) (f : σ → A) :
    (m.toMultiset.map f).prod = m.prod (fun i k => f i ^ k) := by
  classical
  induction m using Finsupp.induction with
  | zero => simp
  | single_add a n g ha hn ih =>
      rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih, Finsupp.toMultiset_single,
        Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton, Multiset.prod_singleton,
        Finsupp.prod_add_index' (fun i => pow_zero _) (fun i k l => pow_add _ _ _)]
      simp [Finsupp.prod_single_index]

/-- the `i`-th variable of a monomial, listed with multiplicity -/
def monVar {j : ℕ} (m : (Fin (j + 1) × Bool) →₀ ℕ) (i : ℕ) : Fin (j + 1) × Bool :=
  (m.toMultiset.toList).getD i (0, false)

theorem ofFn_monVar {j : ℕ} {A : Type*} (m : (Fin (j + 1) × Bool) →₀ ℕ) (f : Fin (j + 1) × Bool → A)
    {n : ℕ} (hn : m.degree = n) :
    List.ofFn (fun i : Fin n => f (monVar m i)) = (m.toMultiset.toList).map f := by
  have hlen : (m.toMultiset.toList).length = n := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, ← hn]
    rfl
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, monVar]
    rw [List.getD_eq_getElem]

variable {p b : ℝ} (hp : 0 < p) (hb : 0 < b) {sc : ℕ → ℝ} (hS : IsConvexReference p b sc) (s : ℝ)
  {T : ℝ} (hT : 0 < T)

include hb hT in
/-- the continuous `n`-linear map of a monomial: `(e_i) ↦ ∫₀ᵀ ∏_i jet_{v_i}(e_i)` -/
def monCMM {j : ℕ} (m : (Fin (j + 1) × Bool) →₀ ℕ) (n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => WeightedCircle (convexSobolevWeight hp hS s) T) ℝ :=
  (integralCLM (fun _ => (1 : ℝ)) continuous_const hT).compContinuousMultilinearMap
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ n C(Set.Icc (0 : ℝ) T, ℝ)).compContinuousLinearMap
      (fun i => jetCLM hp hb hS s hT (monVar m i).1 (monVar m i).2))

include hb hT in
/-- the degree-`n` component of `R_{j,T}` as a continuous `n`-linear map -/
def homCMM (j n : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => WeightedCircle (convexSobolevWeight hp hS s) T) ℝ :=
  ∑ m ∈ (remPoly j).support with m.degree = n, (remPoly j).coeff m • monCMM hp hb hS s hT m n

include hb hT in
theorem monCMM_diag {j : ℕ} (m : (Fin (j + 1) × Bool) →₀ ℕ) {n : ℕ} (hn : m.degree = n)
    (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    monCMM hp hb hS s hT m n (fun _ => c) =
      integralCLM (fun _ => (1 : ℝ)) continuous_const hT
        (MvPolynomial.aeval (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2 c)
          (MvPolynomial.monomial m (1 : ℝ))) := by
  unfold monCMM
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  rw [ofFn_monVar m (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2 c) hn,
    MvPolynomial.aeval_monomial, map_one, one_mul, ← multiset_map_prod, ← Multiset.prod_coe,
    ← Multiset.map_coe, Multiset.coe_toList]

include hb hT in
theorem homCMM_diag (j n : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    homCMM hp hb hS s hT j n (fun _ => c) =
      integralCLM (fun _ => (1 : ℝ)) continuous_const hT
        (MvPolynomial.aeval (fun i : Fin (j + 1) × Bool => jetCLM hp hb hS s hT i.1 i.2 c)
          (MvPolynomial.homogeneousComponent n (remPoly j))) := by
  unfold homCMM
  rw [MvPolynomial.homogeneousComponent_apply, map_sum, map_sum,
    ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m.degree = n := (Finset.mem_filter.1 hm).2
  rw [ContinuousMultilinearMap.smul_apply, monCMM_diag hp hb hS s hT m hmn c, smul_eq_mul,
    show MvPolynomial.monomial m ((remPoly j).coeff m) =
      (remPoly j).coeff m • MvPolynomial.monomial m (1 : ℝ) by
        rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    map_smul, map_smul, smul_eq_mul]

include hb hT in
/-- `R_{j,T}(c) = ∑_{n ≤ deg Q_j} homCMM j n (c,…,c)` -/
theorem weightedRemainder_eq_sum_homCMM (j : ℕ) (c : WeightedCircle (convexSobolevWeight hp hS s) T) :
    weightedRemainder hp hb hS s hT j (fun _ => (1 : ℝ)) c =
      ∑ n ∈ Finset.range ((remPoly j).totalDegree + 1), homCMM hp hb hS s hT j n (fun _ => c) := by
  rw [weightedRemainder_eq hp hb hS s hT _ continuous_const j c]
  simp_rw [homCMM_diag hp hb hS s hT j _ c]
  rw [← map_sum, ← map_sum, MvPolynomial.sum_homogeneousComponent]
  congr 1
  unfold remainderPoly remPoly
  simp [map_sub, map_pow, MvPolynomial.aeval_X]

end

end NlsGge.InfiniteVolume.PositiveEnergy
