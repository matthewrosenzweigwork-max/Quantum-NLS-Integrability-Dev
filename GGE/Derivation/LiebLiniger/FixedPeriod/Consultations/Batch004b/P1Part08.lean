/-
Batch004b P1 statement skeleton, Part 08 of 09 (support-only, not rooted, no node credit).
Pieces: 66, 67, 73, 74, 76, 75, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86
-/
import Mathlib
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateATerm
import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import LiebLiniger.FixedPeriod.Quantum.VlaarWholeIdentification
import LiebLiniger.FixedPeriod.Quantum.BetheOccupationConfigurations
import LiebLiniger.FixedPeriod.Quantum.Q1017OneBethePhysicalEigen
import LiebLiniger.FixedPeriod.Spectral.LocalizationTheorem
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part01
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part02
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part03
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part04
import LiebLiniger.FixedPeriod.Consultations.Batch004b.P1Part07

noncomputable section
open scoped BigOperators ENNReal
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

/-- Auxiliary (piece 75): the A kernel is linear over a constant factor of the test function. -/
theorem LLFPB4_aux_P08_AKernel_const_mul {n : ℕ} (L ε : ℝ) (z c : ℂ) (φ : (Fin n → ℝ) → ℂ)
    (x : Fin n → ℝ) :
    LLFPB4_AKernel L ε z (fun y => c * φ y) x = c * LLFPB4_AKernel L ε z φ x := by
  unfold LLFPB4_AKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  unfold LLFPB4_ASelectionTerm
  simp only [mul_left_comm _ c _, MeasureTheory.integral_const_mul]

/-- Auxiliary (piece 75): the chamber wave function is the plain sum on an increasing tuple. -/
theorem LLFPB4_aux_P08_chi_eq_wave {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (x : Fin n → ℝ)
    (hx : StrictMono x) : LLFPB4_chi h K x = LLFPB4_wave h K x :=
  (LLFPB4_wave_on_increasing_chamber h K x hx).symm

/-- Auxiliary (piece 75): the reflected increasing tuple. -/
theorem LLFPB4_aux_P08_rev_strictMono {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x) :
    StrictMono (fun i : Fin n => -x i.rev) := by
  intro i j hij
  have := hx (Fin.rev_lt_rev.2 hij)
  simp only []
  linarith

/-- Auxiliary (piece 75): reflection of the chamber sum on an increasing tuple. -/
theorem LLFPB4_aux_P08_chi_reflect {n : ℕ} (h : ℂ) (K : Fin n → ℂ) (x : Fin n → ℝ)
    (hx : StrictMono x) :
    LLFPB4_chi h (fun a => -K a) (fun i => -x i.rev) =
      ((-1 : ℂ) ^ (n * (n - 1) / 2)) * LLFPB4_chi h K x := by
  rw [LLFPB4_aux_P08_chi_eq_wave _ _ _ (LLFPB4_aux_P08_rev_strictMono x hx),
    LLFPB4_wave_reflection]
  simp only [neg_neg]
  rw [LLFPB4_aux_P08_chi_eq_wave _ _ _ hx]

/-- Auxiliary (piece 75): negating the replaced tuple. -/
theorem LLFPB4_aux_P08_update_neg {n : ℕ} (K : Fin n → ℂ) (j : Fin n) (z : ℂ) :
    Function.update (fun a => -K a) j (-z) = fun a => -(Function.update K j z a) := by
  funext a
  by_cases ha : a = j
  · subst ha; simp
  · simp [Function.update_of_ne ha]



/- B4-0014-66: Two-particle off-shell D formula including the spectator crossing -/
theorem LLFPB4_D_two_particles (L ε : ℝ) (hL : 0 < L)
    (a b z : ℂ) (hab : a ≠ b) (hza : z ≠ a) (hzb : z ≠ b)
    (x : Fin 2 → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L / 2 < x i ∧ x i < L / 2) :
    let h := Complex.I * (ε : ℂ)
    LLFPB4_DKernel L ε z (LLFPB4_wave h ![a,b]) x =
      Complex.exp (Complex.I * z * (L : ℂ) / 2) *
        (1 - h / (z-a)) * (1 - h / (z-b)) *
          LLFPB4_chi h ![a,b] x +
      (h / ((z-a)*(z-b))) *
        Complex.exp (Complex.I * a * (L : ℂ) / 2) *
        (a-b-h) * LLFPB4_chi h ![z,b] x +
      (h / ((z-a)*(z-b))) *
        Complex.exp (Complex.I * b * (L : ℂ) / 2) *
        (b-a-h) * LLFPB4_chi h ![a,z] x
  := by
  dsimp only
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have hc1 : (-1 : ℂ) ^ (2 * (2 - 1) / 2) = -1 := by norm_num
  have hneg2 : ∀ u v : ℂ, (fun i : Fin 2 => -(![u, v] i)) = ![-u, -v] := by
    intro u v; funext i; fin_cases i <;> simp
  have hx' := LLFPB4_aux_P08_rev_strictMono x hx
  have hbox' : ∀ i : Fin 2, -L/2 < (fun i : Fin 2 => -x i.rev) i ∧
      (fun i : Fin 2 => -x i.rev) i < L/2 := by
    intro i
    have := hbox i.rev
    simp only []
    constructor <;> linarith [this.1, this.2]
  have hrefl := LLFPB4_DKernel_reflected_AKernel L ε hL z (LLFPB4_wave h ![a, b])
    (LLFPB4_wave_continuous_symmetric h ![a, b]).1
    (fun σ y => (LLFPB4_wave_continuous_symmetric h ![a, b]).2 σ y) x hx hbox
  have hfun : (fun y : Fin 2 → ℝ => LLFPB4_wave h ![a, b] (fun i => -y i.rev)) =
      fun y => (-1 : ℂ) * LLFPB4_wave h ![-a, -b] y := by
    funext y
    rw [LLFPB4_wave_reflection, hc1, hneg2]
  rw [hfun, LLFPB4_aux_P08_AKernel_const_mul] at hrefl
  have hA := LLFPB4_A_two_particles L ε hL (-a) (-b) (-z) (fun e => hab (neg_inj.1 e))
    (fun e => hza (neg_inj.1 e)) (fun e => hzb (neg_inj.1 e)) (fun i => -x i.rev) hx' hbox'
  dsimp only at hA
  rw [← hh] at hA
  have r : ∀ u v : ℂ, LLFPB4_chi h ![-u, -v] (fun i => -x i.rev) = -LLFPB4_chi h ![u, v] x := by
    intro u v
    have := LLFPB4_aux_P08_chi_reflect h ![u, v] x hx
    rw [hneg2, hc1] at this
    simpa using this
  rw [hrefl, hA, r a b, r z b, r a z]
  have e0 : ∀ u : ℂ, Complex.exp (-Complex.I * -u * (L : ℂ) / 2) =
      Complex.exp (Complex.I * u * (L : ℂ) / 2) := fun u => by congr 1; ring
  have e3 : (-h) / ((-z - -a) * (-z - -b)) = -(h / ((z - a) * (z - b))) := by
    rw [show (-z - -a) * (-z - -b) = (z - a) * (z - b) by ring]; ring
  have e1 : 1 + h / (-z - -a) = 1 - h / (z - a) := by
    rw [show -z - -a = -(z - a) by ring, div_neg]; ring
  have e2 : 1 + h / (-z - -b) = 1 - h / (z - b) := by
    rw [show -z - -b = -(z - b) by ring, div_neg]; ring
  rw [e0 z, e0 a, e0 b, e1, e2, e3]
  ring




/- B4-0014-67: Three-particle endpoint counts and occupation profiles -/
-- CORRECTION NOTE (reviewer 41-80, global defect 2 / correction 4, piece 67): reclassified size L and OFF the critical
-- path (no downstream consumer). With `LLFPB4_ACfg` now a computable `Subtype.fintype` (explicit `DecidablePred`
-- instances in P1Part02/03) the counts are in principle decidable, but `native_decide` is forbidden; the support module
-- already re-derives the counts 1/3/22/246/3672 in `EndpointConfigChecks.lean`, so 67 is better tied to that.
-- RECONCILE Consultations/Batch003/EndpointConfig (ns LiebLiniger.FixedPeriod.ConsultationBatch003.EndpointConfig): EndpointConfigChecks (counts 1/3/22/246/3672 for n=0..4).
-- NEW (names proposed); these record actual finite images, not root values.
noncomputable def LLFPB4_threeKeys :
    Finset (Fin 4 → Fin 4 → ℤ) := by
  exact Finset.univ.image (fun c : LLFPB4_ACfg 3 => LLFPB4_key c.val)

noncomputable def LLFPB4_threeCollisionProfiles :
    Finset (Fin 4 → ℕ) := by
  exact (Finset.univ.filter (fun c : LLFPB4_ACfg 3 =>
    ¬ LLFPB4_Free c.val)).image (fun c =>
      fun v : Fin 4 => (LLFPB4_occupants c.val v.val).card)

noncomputable def LLFPB4_expectedThreeCollisionProfiles :
    Finset (Fin 4 → ℕ) := by
  exact {![0,1,2,0], ![0,2,0,1], ![0,2,1,0], ![1,0,2,0]}

/-- Auxiliary (piece 67): the number of valid three-particle A configurations, by kernel evaluation
(`decide +kernel`: the kernel normalizes the decidable proposition; no extra axiom, no `native_decide`). -/
theorem LLFPB4_aux_P08_three_card : Fintype.card (LLFPB4_ACfg 3) = 246 := by
  decide +kernel

/-- Auxiliary (piece 67): the number of distinct exponent keys at `n = 3`, by kernel evaluation. -/
theorem LLFPB4_aux_P08_three_keys_card : LLFPB4_threeKeys.card = 36 := by
  unfold LLFPB4_threeKeys
  decide +kernel

/-- Auxiliary (piece 67): the collision occupancy profiles at `n = 3`, by kernel evaluation. -/
theorem LLFPB4_aux_P08_three_profiles :
    LLFPB4_threeCollisionProfiles = LLFPB4_expectedThreeCollisionProfiles := by
  unfold LLFPB4_threeCollisionProfiles LLFPB4_expectedThreeCollisionProfiles
  decide +kernel

theorem LLFPB4_three_endpoint_counts :
    Fintype.card (LLFPB4_ACfg 3) = 246 ∧
    LLFPB4_threeKeys.card = 36 ∧
    LLFPB4_threeCollisionProfiles = LLFPB4_expectedThreeCollisionProfiles
  := ⟨LLFPB4_aux_P08_three_card, LLFPB4_aux_P08_three_keys_card, LLFPB4_aux_P08_three_profiles⟩



/-- Auxiliary (piece 73): the main key on a nonzero node row. -/
theorem LLFPB4_aux_P08_mainKey_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (q : Fin n) (a : Fin (n+1)) :
    LLFPB4_mainKey σ q.succ a = if a.val = (σ q).val then 1 else 0 := by
  unfold LLFPB4_mainKey
  rw [Finset.sum_eq_single q]
  · simp
  · intro i _ hi
    have : ¬ ((q.succ).val = i.val + 1) := by
      simp only [Fin.val_succ]
      intro h
      exact hi (Fin.ext (by omega)).symm
    exact if_neg (fun h => this h.1)
  · simp

/-- Auxiliary (piece 73): the main key on the zero node row. -/
theorem LLFPB4_aux_P08_mainKey_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) (a : Fin (n+1)) :
    LLFPB4_mainKey σ 0 a = 0 := by
  unfold LLFPB4_mainKey
  simp

/-- Auxiliary (piece 73): the formal exponent of the main key. -/
theorem LLFPB4_aux_P08_mainKey_value {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (K : Fin n → ℂ) (z : ℂ)
    (σ : Equiv.Perm (Fin n)) :
    LLFPB4_keyValue α x K z (LLFPB4_mainKey σ) = ∑ a : Fin n, K (σ a) * (x a : ℂ) := by
  unfold LLFPB4_keyValue
  rw [Fin.sum_univ_succ]
  simp only [LLFPB4_aux_P08_mainKey_zero, Int.cast_zero, zero_mul, Finset.sum_const_zero,
    add_zero, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.val_succ, LLFPB4_aux_nodeX_succ]
  simp only [LLFPB4_aux_P08_mainKey_succ, Fin.val_castSucc, Fin.val_last, Fin.val_inj]
  have h1 : ∑ a : Fin n, (((if a = σ q then 1 else 0 : ℤ) : ℂ)) * K a = K (σ q) := by
    simp [ite_mul]
  have h2 : ((if n = (σ q).val then 1 else 0 : ℤ) : ℂ) = 0 := by
    rw [if_neg (by have := (σ q).isLt; omega)]; simp
  rw [h1, h2]
  ring



/-- Auxiliary (piece 73): the boundary key on a nonzero node row. -/
theorem LLFPB4_aux_P08_boundaryKey_succ {n : ℕ} (j : Fin n) (σ : Equiv.Perm (Fin n)) (q : Fin n)
    (a : Fin (n+1)) :
    LLFPB4_boundaryKey j σ q.succ a =
      if σ q = j then (if a.val = n then 1 else 0)
      else (if a.val = (σ q).val then 1 else 0) := by
  unfold LLFPB4_boundaryKey
  rw [if_neg (by simp)]
  rw [Finset.sum_eq_single q]
  · simp
  · intro i _ hi
    have : ¬ ((q.succ).val = i.val + 1) := by
      simp only [Fin.val_succ]
      intro h
      exact hi (Fin.ext (by omega)).symm
    exact if_neg this
  · simp

/-- Auxiliary (piece 73): the formal exponent of the boundary key. -/
theorem LLFPB4_aux_P08_boundaryKey_value {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (K : Fin n → ℂ) (z : ℂ)
    (j : Fin n) (σ : Equiv.Perm (Fin n)) :
    LLFPB4_keyValue α x K z (LLFPB4_boundaryKey j σ) =
      (α : ℂ) * (K j - z) + ∑ a : Fin n, (Function.update K j z) (σ a) * (x a : ℂ) := by
  unfold LLFPB4_keyValue
  rw [Fin.sum_univ_succ]
  have hlt : ∀ a : Fin n, a.val ≠ n := fun a => a.isLt.ne
  have h0 : (LLFPB4_nodeX α x (0 : Fin (n+1)).val : ℂ) *
      ((∑ a : Fin n, ((LLFPB4_boundaryKey j σ 0 a.castSucc : ℤ) : ℂ) * K a) +
        ((LLFPB4_boundaryKey j σ 0 (Fin.last n) : ℤ) : ℂ) * z) = (α : ℂ) * (K j - z) := by
    have e1 : ∀ a : Fin n, LLFPB4_boundaryKey j σ 0 a.castSucc = if a = j then 1 else 0 := by
      intro a
      unfold LLFPB4_boundaryKey
      simp [Fin.val_inj, hlt a]
    have e2 : LLFPB4_boundaryKey j σ 0 (Fin.last n) = -1 := by
      unfold LLFPB4_boundaryKey
      simp [hlt j, (hlt j).symm]
    simp only [e1, e2]
    have : ∑ a : Fin n, (((if a = j then 1 else 0 : ℤ) : ℂ)) * K a = K j := by
      simp [ite_mul]
    rw [this]
    have hn0 : LLFPB4_nodeX α x (0 : Fin (n+1)).val = α := by simp [LLFPB4_nodeX]
    rw [hn0]
    ring
  rw [h0]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fin.val_succ, LLFPB4_aux_nodeX_succ]
  have e3 : ∀ a : Fin n, LLFPB4_boundaryKey j σ q.succ a.castSucc =
      if σ q = j then 0 else if a = σ q then 1 else 0 := by
    intro a
    rw [LLFPB4_aux_P08_boundaryKey_succ]
    simp [Fin.val_inj, hlt a]
  have e4 : LLFPB4_boundaryKey j σ q.succ (Fin.last n) = if σ q = j then 1 else 0 := by
    rw [LLFPB4_aux_P08_boundaryKey_succ]
    simp [hlt (σ q), (hlt (σ q)).symm]
  simp only [e3, e4]
  by_cases hq : σ q = j
  · simp [hq]
    ring
  · have : ∑ a : Fin n, (((if σ q = j then 0 else if a = σ q then 1 else 0 : ℤ) : ℂ)) * K a
        = K (σ q) := by
      simp [hq, ite_mul]
    rw [this, if_neg hq]
    simp [Function.update_of_ne hq]
    ring



/-- Auxiliary (piece 73): regrouping the main-term endpoint coefficients by key. -/
theorem LLFPB4_aux_P08_main_sum {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (h z : ℂ) (K : Fin n → ℂ)
    (T : Finset (Fin (n+1) → Fin (n+1) → ℤ))
    (hT : ∀ σ : Equiv.Perm (Fin n), LLFPB4_mainKey σ ∈ T) :
    ∑ ω ∈ T, (∑ σ : Equiv.Perm (Fin n),
        if LLFPB4_mainKey σ = ω then LLFPB4_amp h K σ * ∏ a : Fin n, (z-K a+h) else 0) *
      LLFPB4_keyExp α x K z ω = (∏ a : Fin n, (z-K a+h)) * LLFPB4_chi h K x := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  unfold LLFPB4_chi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq, if_pos (hT σ)]
  unfold LLFPB4_keyExp
  rw [LLFPB4_aux_P08_mainKey_value]
  ring

/-- Auxiliary (piece 73): regrouping the boundary-term endpoint coefficients by key. -/
theorem LLFPB4_aux_P08_boundary_sum {n : ℕ} (α : ℝ) (x : Fin n → ℝ) (h z : ℂ) (K : Fin n → ℂ)
    (T : Finset (Fin (n+1) → Fin (n+1) → ℤ))
    (hT : ∀ (j : Fin n) (σ : Equiv.Perm (Fin n)), LLFPB4_boundaryKey j σ ∈ T) :
    ∑ ω ∈ T, (∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
        if LLFPB4_boundaryKey j σ = ω then
          -h * (∏ a ∈ Finset.univ.filter (fun a => a ≠ j), (K j-K a+h)) *
            LLFPB4_amp h (Function.update K j z) σ else 0) *
      LLFPB4_keyExp α x K z ω =
    -h * ∑ j : Fin n, Complex.exp (Complex.I * (K j-z) * (α : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
        LLFPB4_chi h (Function.update K j z) x := by
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  unfold LLFPB4_chi
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_ite_eq, if_pos (hT j σ)]
  unfold LLFPB4_keyExp
  rw [LLFPB4_aux_P08_boundaryKey_value, Finset.filter_ne']
  have e : ∀ S : ℂ, Complex.exp (Complex.I * ((α : ℂ) * (K j - z) + S)) =
      Complex.exp (Complex.I * (K j - z) * (α : ℂ)) * Complex.exp (Complex.I * S) := fun S => by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e]
  ring



/- B4-0014-73: Evaluating the formal coefficient identity as the A endpoint sum -/
-- NEW (name proposed). All sums are finite; no spectral denominators occur.
theorem LLFPB4_A_endpoint_evaluated {n : ℕ} (h z : ℂ)
    (K : Fin n → ℂ) (α : ℝ) (x : Fin n → ℝ) :
  (∑ c : LLFPB4_ACfg n,
    LLFPB4_weight h z K c.val *
      LLFPB4_keyExp α x K z (LLFPB4_key c.val)) =
    (∏ a : Fin n, (z-K a+h)) * LLFPB4_chi h K x -
    h * ∑ j : Fin n,
      Complex.exp (Complex.I * (K j-z) * (α : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
        LLFPB4_chi h (Function.update K j z) x
  := by
  -- the finite set of exponent keys that occur
  set T : Finset (Fin (n+1) → Fin (n+1) → ℤ) :=
    ((Finset.univ.image fun c : LLFPB4_ACfg n => LLFPB4_key c.val) ∪
      (Finset.univ.image fun σ : Equiv.Perm (Fin n) => LLFPB4_mainKey σ)) ∪
      (Finset.univ.image fun d : Fin n × Equiv.Perm (Fin n) => LLFPB4_boundaryKey d.1 d.2) with hT
  have hTkey : ∀ c : LLFPB4_ACfg n, LLFPB4_key c.val ∈ T := fun c => by
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨c, rfl⟩)
  have hTmain : ∀ σ : Equiv.Perm (Fin n), LLFPB4_mainKey σ ∈ T := fun σ => by
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨σ, rfl⟩)
  have hTbd : ∀ (j : Fin n) (σ : Equiv.Perm (Fin n)), LLFPB4_boundaryKey j σ ∈ T := fun j σ => by
    simp only [hT, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨(j, σ), rfl⟩
  -- group the endpoint sum by exponent key
  have hA : (∑ c : LLFPB4_ACfg n,
      LLFPB4_weight h z K c.val * LLFPB4_keyExp α x K z (LLFPB4_key c.val)) =
      ∑ ω ∈ T, LLFPB4_endpointRHS h z K ω * LLFPB4_keyExp α x K z ω := by
    have h1 : ∀ ω, LLFPB4_endpointRHS h z K ω = ∑ c : LLFPB4_ACfg n,
        (if LLFPB4_key c.val = ω then LLFPB4_weight h z K c.val else 0) :=
      fun ω => (LLFPB4_endpoint_coefficients n h z K ω).symm
    simp_rw [h1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp_rw [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (hTkey c)]
  rw [hA]
  unfold LLFPB4_endpointRHS
  rw [Finset.sum_congr rfl fun ω _ => add_mul _ _ _, Finset.sum_add_distrib,
    LLFPB4_aux_P08_main_sum α x h z K T hTmain, LLFPB4_aux_P08_boundary_sum α x h z K T hTbd]
  ring





/- B4-0014-74: Cleared off-shell A formula on the increasing chamber -/
-- NEW (name proposed); cleared source A identity(14.3).
theorem LLFPB4_A_cleared {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (K : Fin n → ℂ)
    (hK : Function.Injective K) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    let h := Complex.I*(ε : ℂ)
    LLFPB4_denominator K z * Complex.exp (Complex.I*z*(L : ℂ)/2) *
      LLFPB4_AKernel L ε z (LLFPB4_wave h K) x =
      (∏ a : Fin n, (z-K a+h)) * LLFPB4_chi h K x -
        h * ∑ j : Fin n,
          Complex.exp (Complex.I*(K j-z)*((-L/2 : ℝ) : ℂ)) *
            (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
              LLFPB4_chi h (Function.update K j z) x
  := by
  intro h
  exact (LLFPB4_A_kernel_endpoint_sum L ε hL hε K hK z hz x hx hbox).trans
    (LLFPB4_A_endpoint_evaluated h z K (-L/2) x)



/- B4-0014-76: Rational off-shell A formula in the fixed-position normalization -/
-- NEW (name proposed); rational source A identity(14.2), fixed tuple positions.
theorem LLFPB4_A_rational {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (K : Fin n → ℂ)
    (hK : Function.Injective K) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    let h := Complex.I*(ε : ℂ)
    LLFPB4_AKernel L ε z (LLFPB4_wave h K) x =
      Complex.exp (-Complex.I*z*(L : ℂ)/2) *
        (∏ a : Fin n, (1+h/(z-K a))) * LLFPB4_chi h K x +
      ∑ j : Fin n,
        ((-h/(z-K j)) * Complex.exp (-Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1+h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x
  := by
  dsimp only
  have hcl := LLFPB4_A_cleared L ε hL hε K hK z hz x hx hbox
  dsimp only at hcl
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have hD := LLFPB4_denominator_ne_zero K z hz
  have hE : Complex.exp (Complex.I*z*(L : ℂ)/2) ≠ 0 := Complex.exp_ne_zero _
  have hEe : Complex.exp (Complex.I*z*(L : ℂ)/2) * Complex.exp (-Complex.I*z*(L : ℂ)/2) = 1 := by
    rw [← Complex.exp_add]
    rw [show Complex.I*z*(L : ℂ)/2 + -Complex.I*z*(L : ℂ)/2 = 0 by ring]
    exact Complex.exp_zero
  apply mul_left_cancel₀ (mul_ne_zero hD hE)
  have hw := LLFPB4_clear_wanted K z h hz
  have hterm : ∀ j : Fin n,
      LLFPB4_denominator K z * Complex.exp (Complex.I*z*(L : ℂ)/2) *
        (((-h/(z-K j)) * Complex.exp (-Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1+h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x) =
      -h * (Complex.exp (Complex.I*(K j-z)*((-L/2 : ℝ) : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
          LLFPB4_chi h (Function.update K j z) x) := by
    intro j
    have hu := LLFPB4_clear_unwanted K j z h hK hz
    have hex : Complex.exp (Complex.I*z*(L : ℂ)/2) * Complex.exp (-Complex.I*K j*(L : ℂ)/2) =
        Complex.exp (Complex.I*(K j-z)*((-L/2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination
      (Complex.exp (Complex.I*z*(L : ℂ)/2) * Complex.exp (-Complex.I*K j*(L : ℂ)/2) *
        LLFPB4_chi h (Function.update K j z) x) * hu +
      (-h * (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
        LLFPB4_chi h (Function.update K j z) x) * hex
  have hsum : LLFPB4_denominator K z * Complex.exp (Complex.I*z*(L : ℂ)/2) *
      (∑ j : Fin n, ((-h/(z-K j)) * Complex.exp (-Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1+h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x) =
      -h * ∑ j : Fin n, (Complex.exp (Complex.I*(K j-z)*((-L/2 : ℝ) : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a+h)) *
          LLFPB4_chi h (Function.update K j z) x) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
  rw [hcl, mul_add, hsum]
  unfold LLFPB4_denominator at hw ⊢
  linear_combination
    (-(Complex.exp (Complex.I*z*(L : ℂ)/2) * Complex.exp (-Complex.I*z*(L : ℂ)/2) *
      LLFPB4_chi h K x)) * hw +
    (-((∏ a : Fin n, (z-K a+h)) * LLFPB4_chi h K x)) * hEe



/- B4-0014-75: Cleared off-shell D formula by reflection -/
-- NEW (name proposed); cleared source D identity obtained via rational reflection.
theorem LLFPB4_D_cleared {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (K : Fin n → ℂ)
    (hK : Function.Injective K) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    let h := Complex.I*(ε : ℂ)
    LLFPB4_denominator K z * Complex.exp (-Complex.I*z*(L : ℂ)/2) *
      LLFPB4_DKernel L ε z (LLFPB4_wave h K) x =
      (∏ a : Fin n, (z-K a-h)) * LLFPB4_chi h K x +
        h * ∑ j : Fin n,
          Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) *
            (∏ a ∈ Finset.univ.erase j, (K j-K a-h)) *
              LLFPB4_chi h (Function.update K j z) x
  := by
  dsimp only
  set h : ℂ := Complex.I*(ε : ℂ) with hh
  set c : ℂ := (-1 : ℂ) ^ (n * (n - 1) / 2) with hc
  set s : ℂ := (-1 : ℂ) ^ n with hs
  have hx' := LLFPB4_aux_P08_rev_strictMono x hx
  have hbox' : ∀ i : Fin n, -L/2 < (fun i : Fin n => -x i.rev) i ∧ (fun i : Fin n => -x i.rev) i < L/2 := by
    intro i
    have := hbox i.rev
    simp only []
    constructor <;> linarith [this.1, this.2]
  have hK' : Function.Injective (fun a => -K a) := fun a b hab => hK (neg_inj.1 hab)
  have hz' : -z ∉ Set.range (fun a => -K a) := by
    rintro ⟨a, ha⟩
    exact hz ⟨a, neg_inj.1 ha⟩
  -- reflect the kernel
  have hrefl := LLFPB4_DKernel_reflected_AKernel L ε hL z (LLFPB4_wave h K)
    (LLFPB4_wave_continuous_symmetric h K).1 (fun σ y => (LLFPB4_wave_continuous_symmetric h K).2 σ y)
    x hx hbox
  have hfun : (fun y : Fin n → ℝ => LLFPB4_wave h K (fun i => -y i.rev)) =
      fun y => c * LLFPB4_wave h (fun a => -K a) y :=
    funext fun y => LLFPB4_wave_reflection h K y
  rw [hfun, LLFPB4_aux_P08_AKernel_const_mul] at hrefl
  set X := LLFPB4_AKernel L ε (-z) (LLFPB4_wave h (fun a => -K a)) (fun i => -x i.rev) with hX
  have H := LLFPB4_A_cleared L ε hL hε (fun a => -K a) hK' (-z) hz' (fun i => -x i.rev) hx' hbox'
  dsimp only at H
  rw [← hh] at H
  -- rewrite the right side of the cleared identity for the reflected data
  have e1 : Complex.exp (Complex.I*(-z)*(L : ℂ)/2) = Complex.exp (-Complex.I*z*(L : ℂ)/2) := by
    congr 1; ring
  have hD' : LLFPB4_denominator (fun a => -K a) (-z) = s * LLFPB4_denominator K z := by
    unfold LLFPB4_denominator
    have : ∀ a, -z - (fun a => -K a) a = -(z - K a) := by intro a; simp only []; ring
    rw [Finset.prod_congr rfl (fun a _ => this a), Finset.prod_neg (fun a => z - K a),
      Finset.card_univ, Fintype.card_fin]
  have hP' : (∏ a : Fin n, (-z - -K a + h)) = s * ∏ a : Fin n, (z - K a - h) := by
    have : ∀ a, -z - -K a + h = -(z - K a - h) := by intro a; ring
    rw [Finset.prod_congr rfl (fun a _ => this a), Finset.prod_neg (fun a => z - K a - h),
      Finset.card_univ, Fintype.card_fin]
  have hchi : LLFPB4_chi h (fun a => -K a) (fun i => -x i.rev) = c * LLFPB4_chi h K x :=
    LLFPB4_aux_P08_chi_reflect h K x hx
  have hchij : ∀ j : Fin n, LLFPB4_chi h (Function.update (fun a => -K a) j (-z))
      (fun i => -x i.rev) = c * LLFPB4_chi h (Function.update K j z) x := by
    intro j
    rw [LLFPB4_aux_P08_update_neg]
    exact LLFPB4_aux_P08_chi_reflect h (Function.update K j z) x hx
  have hE : ∀ j : Fin n, Complex.exp (Complex.I*(-K j - -z)*((-L/2 : ℝ) : ℂ)) =
      Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) := by
    intro j
    congr 1; push_cast; ring
  have hodd : ∀ m : ℕ, (-1 : ℂ) ^ (m+1) * (-1) ^ m = -1 := fun m => by
    rw [← pow_add]; exact Odd.neg_one_pow ⟨m, by ring⟩
  have hPj : ∀ j : Fin n, s * (∏ a ∈ Finset.univ.erase j, (-K j - -K a + h)) =
      -∏ a ∈ Finset.univ.erase j, (K j - K a - h) := by
    intro j
    have : ∀ a, -K j - -K a + h = -(K j - K a - h) := by intro a; ring
    rw [Finset.prod_congr rfl (fun a _ => this a), Finset.prod_neg (fun a => K j - K a - h),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin, hs]
    have hn : n = (n - 1) + 1 := (Nat.succ_pred_eq_of_pos (Fin.pos j)).symm
    have := hodd (n - 1)
    rw [← hn] at this
    linear_combination (∏ a ∈ Finset.univ.erase j, (K j - K a - h)) * this
  have hs2 : s * s = 1 := by rw [hs, ← mul_pow]; norm_num
  have hc2 : c * c = 1 := by rw [hc, ← mul_pow]; norm_num
  set SE : ℂ := ∑ j : Fin n, (Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) *
    ∏ a ∈ Finset.univ.erase j, (K j - K a - h)) * LLFPB4_chi h (Function.update K j z) x with hSE
  set SA : ℂ := ∑ j : Fin n, (Complex.exp (Complex.I*(-K j - -z)*((-L/2 : ℝ) : ℂ)) *
    ∏ a ∈ Finset.univ.erase j, (-K j - -K a + h)) *
      LLFPB4_chi h (Function.update (fun a => -K a) j (-z)) (fun i => -x i.rev) with hSA
  have hS : s * SA = -c * SE := by
    rw [hSA, hSE, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hchij j, hE j]
    linear_combination (Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) * c *
      LLFPB4_chi h (Function.update K j z) x) * hPj j
  rw [hD', e1, hP', hchi, ← hX] at H
  rw [hrefl]
  linear_combination (s*c) * H +
    (-(c * LLFPB4_denominator K z * Complex.exp (-Complex.I*z*(L : ℂ)/2) * X) +
      c^2 * (∏ a : Fin n, (z - K a - h)) * LLFPB4_chi h K x) * hs2 +
    ((∏ a : Fin n, (z - K a - h)) * LLFPB4_chi h K x + h * SE) * hc2 - (h * c) * hS


/- B4-0014-77: Rational off-shell D formula in the fixed-position normalization -/
-- NEW (name proposed); rational source D identity(14.2).
theorem LLFPB4_D_rational {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (K : Fin n → ℂ)
    (hK : Function.Injective K) (z : ℂ) (hz : z ∉ Set.range K)
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    let h := Complex.I*(ε : ℂ)
    LLFPB4_DKernel L ε z (LLFPB4_wave h K) x =
      Complex.exp (Complex.I*z*(L : ℂ)/2) *
        (∏ a : Fin n, (1-h/(z-K a))) * LLFPB4_chi h K x +
      ∑ j : Fin n,
        ((h/(z-K j)) * Complex.exp (Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1-h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x
  := by
  dsimp only
  have hcl := LLFPB4_D_cleared L ε hL hε K hK z hz x hx hbox
  dsimp only at hcl
  set h : ℂ := Complex.I * (ε : ℂ) with hh
  have hD := LLFPB4_denominator_ne_zero K z hz
  have hE : Complex.exp (-Complex.I*z*(L : ℂ)/2) ≠ 0 := Complex.exp_ne_zero _
  have hEe : Complex.exp (-Complex.I*z*(L : ℂ)/2) * Complex.exp (Complex.I*z*(L : ℂ)/2) = 1 := by
    rw [← Complex.exp_add]
    rw [show -Complex.I*z*(L : ℂ)/2 + Complex.I*z*(L : ℂ)/2 = 0 by ring]
    exact Complex.exp_zero
  apply mul_left_cancel₀ (mul_ne_zero hD hE)
  have hw : LLFPB4_denominator K z * (∏ a : Fin n, (1 - h / (z - K a))) =
      ∏ a : Fin n, (z - K a - h) := by
    have := LLFPB4_clear_wanted K z (-h) hz
    unfold LLFPB4_denominator at this ⊢
    simpa [sub_eq_add_neg, neg_div] using this
  have hterm : ∀ j : Fin n,
      LLFPB4_denominator K z * Complex.exp (-Complex.I*z*(L : ℂ)/2) *
        (((h/(z-K j)) * Complex.exp (Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1-h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x) =
      h * (Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a-h)) *
          LLFPB4_chi h (Function.update K j z) x) := by
    intro j
    have hu : LLFPB4_denominator K z * ((h/(z-K j)) *
        (∏ a ∈ Finset.univ.erase j, (1-h/(K j-K a))) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) =
        h * ∏ a ∈ Finset.univ.erase j, (K j-K a-h) := by
      have := LLFPB4_clear_unwanted K j z (-h) hK hz
      unfold LLFPB4_denominator at this ⊢
      simpa [sub_eq_add_neg, neg_div] using this
    have hex : Complex.exp (-Complex.I*z*(L : ℂ)/2) * Complex.exp (Complex.I*K j*(L : ℂ)/2) =
        Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination
      (Complex.exp (-Complex.I*z*(L : ℂ)/2) * Complex.exp (Complex.I*K j*(L : ℂ)/2) *
        LLFPB4_chi h (Function.update K j z) x) * hu +
      (h * (∏ a ∈ Finset.univ.erase j, (K j-K a-h)) *
        LLFPB4_chi h (Function.update K j z) x) * hex
  have hsum : LLFPB4_denominator K z * Complex.exp (-Complex.I*z*(L : ℂ)/2) *
      (∑ j : Fin n, ((h/(z-K j)) * Complex.exp (Complex.I*K j*(L : ℂ)/2) *
          (∏ a ∈ Finset.univ.erase j, (1-h/(K j-K a))) *
          (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) *
            LLFPB4_chi h (Function.update K j z) x) =
      h * ∑ j : Fin n, (Complex.exp (Complex.I*(K j-z)*((L/2 : ℝ) : ℂ)) *
        (∏ a ∈ Finset.univ.erase j, (K j-K a-h)) *
          LLFPB4_chi h (Function.update K j z) x) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => hterm j, ← Finset.mul_sum]
  rw [hcl, mul_add, hsum]
  unfold LLFPB4_denominator at hw ⊢
  linear_combination
    (-(Complex.exp (-Complex.I*z*(L : ℂ)/2) * Complex.exp (Complex.I*z*(L : ℂ)/2) *
      LLFPB4_chi h K x)) * hw +
    (-((∏ a : Fin n, (z-K a-h)) * LLFPB4_chi h K x)) * hEe




/- B4-0014-78: Nonzero real-root scattering denominators -/
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): denominators shown nonzero inside onShell_coefficient_eq_zero_of_multiplicativeBethe (no standalone lemma).
theorem LLFPB4_real_scattering_ne_zero (d ε : ℝ) (hε : 0 < ε) :
    (d : ℂ) + Complex.I * (ε : ℂ) ≠ 0 ∧
    (d : ℂ) - Complex.I * (ε : ℂ) ≠ 0
  := by
  constructor
  · intro h
    exact hε.ne' (by simpa using congrArg Complex.im h)
  · intro h
    have h' := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im] at h'
    exact hε.ne' (by linarith)



/- B4-0014-79: Integer and half-integer labels give the same lattice-frequency dictionary -/
-- CORRECTION NOTE (reviewer 41-80, correction 6, piece 79): `hL` is unused (the statement holds for any `L`);
-- the expected proof is three lines from the accepted `betheQuantumParity_iff_integer_indices` and
-- `betheOccupationFrequency_eq_mul_index`.
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): betheOccupationFrequency_lattice (weaker: only ∃ n, L*p = 2πn), betheOccupationIndex_integer, betheQuantumParity_of_integerLabels.
theorem LLFPB4_parity_lattice_dictionary {N : ℕ} (L : ℝ)
    (hL : 0 < L) (I : Fin N → ℝ)
    (hpar : LiebLiniger.FixedPeriod.Quantum.BetheQuantumParity I) :
    ∃ m : Fin N → ℤ, ∀ a : Fin N,
      I a = (m a : ℝ) + ((a.val : ℝ) + 1) - ((N : ℝ) + 1) / 2 ∧
      LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency L I a =
        2 * Real.pi * (m a : ℝ) / L
  := by
  obtain ⟨m, hm⟩ :=
    (LiebLiniger.FixedPeriod.Quantum.betheQuantumParity_iff_integer_indices I).1 hpar
  refine ⟨m, fun a => ⟨?_, ?_⟩⟩
  · have ha := hm a
    unfold LiebLiniger.FixedPeriod.Quantum.betheOccupationIndex at ha
    linarith
  · rw [LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency_eq_mul_index, hm a]
    ring



/-- Auxiliary (piece 80): Cayley form of the arctangent phase, `exp(2 i arctan(ε/d)) = (d+iε)/(d-iε)`;
valid for every real `ε` and nonzero real `d` (same argument as the reviewed support lemma
`ConsultationBatch003.exp_two_arctan_mul_I`, re-proved here to avoid an extra import). -/
theorem LLFPB4_aux_P08_cayley {d ε : ℝ} (hd : d ≠ 0) :
    Complex.exp (((2 * Real.arctan (ε / d) : ℝ) : ℂ) * Complex.I) =
      ((d : ℂ) + Complex.I * (ε : ℂ)) / ((d : ℂ) - Complex.I * (ε : ℂ)) := by
  set x : ℝ := ε / d with hx
  set t : ℝ := Real.arctan x with ht
  have hs : 0 < 1 + x ^ 2 := by positivity
  have hsq : (Real.sqrt (1 + x ^ 2)) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hs.le
  have hspos : 0 < Real.sqrt (1 + x ^ 2) := Real.sqrt_pos.mpr hs
  have hexp : Complex.exp ((t : ℂ) * Complex.I) =
      (1 + (x : ℂ) * Complex.I) / (Real.sqrt (1 + x ^ 2) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ht,
      Real.cos_arctan, Real.sin_arctan]
    have hne : (Real.sqrt (1 + x ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
    push_cast
    field_simp
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hden : (d : ℂ) - Complex.I * (ε : ℂ) ≠ 0 := by
    intro h
    exact hd (by simpa using congrArg Complex.re h)
  have hsqc : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    exact_mod_cast hsq
  have hsne : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hspos.ne'
  have hxc : (x : ℂ) = (ε : ℂ) / (d : ℂ) := by rw [hx]; push_cast; rfl
  rw [show ((2 * t : ℝ) : ℂ) * Complex.I =
      (t : ℂ) * Complex.I + (t : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, hexp]
  have hsq2 : (1 + (x : ℂ) * Complex.I) / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) *
      ((1 + (x : ℂ) * Complex.I) / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ)) =
      (1 + (x : ℂ) * Complex.I) ^ 2 / ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 := by ring
  have h1 : (1 : ℂ) + ((ε : ℂ) / (d : ℂ)) ^ 2 ≠ 0 := by
    rw [← hxc, ← hsqc]; exact pow_ne_zero 2 hsne
  rw [hsq2, hsqc, hxc, div_eq_div_iff h1 hden]
  field_simp
  ring_nf
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, Complex.I_sq]; ring
  simp only [hI3, Complex.I_sq]
  ring



/- B4-0014-80: Exponential of twice an arctangent is the scattering ratio -/
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): exp_two_arctan_mul_I (same Cayley identity; no ε>0 needed there).
theorem LLFPB4_exp_twice_arctan (d ε : ℝ) (hε : 0 < ε)
    (hd : d ≠ 0) :
    Complex.exp (2 * Complex.I * (Real.arctan (ε / d) : ℂ)) =
      ((d : ℂ) + Complex.I * (ε : ℂ)) /
        ((d : ℂ) - Complex.I * (ε : ℂ))
  := by
  have h := LLFPB4_aux_P08_cayley (ε := ε) hd
  rw [← h]
  congr 1
  push_cast
  ring



/- B4-0014-81: Exponentiating a finite real sum gives the finite scattering product -/
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): exp_two_sum_arctan_mul_I (the Fin N / erase-a specialization).
theorem LLFPB4_exp_arctan_finite_sum {ι : Type} [DecidableEq ι]
    (s : Finset ι) (d : ι → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hd : ∀ a ∈ s, d a ≠ 0) :
    Complex.exp (Complex.I *
      ((2 * ∑ a ∈ s, Real.arctan (ε / d a) : ℝ) : ℂ)) =
      ∏ a ∈ s,
        (((d a : ℂ) + Complex.I * (ε : ℂ)) /
          ((d a : ℂ) - Complex.I * (ε : ℂ)))
  := by
  rw [show Complex.I * ((2 * ∑ a ∈ s, Real.arctan (ε / d a) : ℝ) : ℂ) =
      ∑ a ∈ s, 2 * Complex.I * (Real.arctan (ε / d a) : ℂ) by
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring]
  rw [Complex.exp_sum]
  exact Finset.prod_congr rfl fun a ha => LLFPB4_exp_twice_arctan (d a) ε hε (hd a ha)



/- B4-0014-82: The source arctan equation implies the multiplicative Bethe equation -/
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): multiplicativeBethe_of_source_arctan_strictMono, multiplicativeBethe_of_betheResidual (residual = 0 form via betheResidual_eq_zero_iff).
theorem LLFPB4_source_arctan_to_multiplicative {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I k : Fin N → ℝ)
    (hpar : LiebLiniger.FixedPeriod.Quantum.BetheQuantumParity I)
    (hk : StrictMono k)
    (hres : ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
      (LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency L I) k a = 0) :
    ∀ j : Fin N,
      Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
        ∏ a ∈ Finset.univ.erase j,
          (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
            ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))
  := by
  intro j
  obtain ⟨m, hm⟩ := LLFPB4_parity_lattice_dictionary L hL I hpar
  have hr := hres j
  unfold LiebLiniger.FixedPeriod.Spectral.betheResidual at hr
  have hfreq := (hm j).2
  rw [hfreq] at hr
  have hLk : L * k j = 2 * ∑ b ∈ Finset.univ.erase j, Real.arctan (ε / (k j - k b)) +
      2 * Real.pi * (m j : ℝ) := by
    have : L * (2 * Real.pi * (m j : ℝ) / L) = 2 * Real.pi * (m j : ℝ) := by
      field_simp
    nlinarith only [hr, this]
  have hc : (L : ℂ) * (k j : ℂ) = ((2 * ∑ b ∈ Finset.univ.erase j,
      Real.arctan (ε / (k j - k b)) : ℝ) : ℂ) + (2 * Real.pi * (m j : ℝ) : ℝ) := by
    exact_mod_cast hLk
  have hexp : Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      Complex.exp (Complex.I * ((2 * ∑ b ∈ Finset.univ.erase j,
        Real.arctan (ε / (k j - k b)) : ℝ) : ℂ)) *
      Complex.exp ((m j : ℂ) * (2 * Real.pi * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast at hc ⊢
    linear_combination Complex.I * hc
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [LLFPB4_exp_arctan_finite_sum (Finset.univ.erase j) (fun b => k j - k b) ε hε]
  · refine Finset.prod_congr rfl fun b _ => ?_
    push_cast
    rfl
  · intro b hb
    exact sub_ne_zero.2 fun h => (Finset.mem_erase.1 hb).1 (hk.injective h).symm



/- B4-0014-83: The selected ordered roots are injective -/
-- CORRECTION NOTE (reviewer 81-119, correction 5, piece 83): this injectivity statement is true but trivial
-- (`auxiliaryRoots_spec` + `StrictMono.injective`) and `hp : Monotone labels` is never tied to
-- `betheOccupationFrequency`; the DAG edge 99 -> 83 is vacuous (99 takes `StrictMono k` directly) and is DROPPED.
-- Pro's statement is kept unchanged below; the reviewer's optional restatement (existence of the ordered roots
-- from the label gap condition) follows it as `LLFPB4_bethe_roots_exist`.
theorem LLFPB4_auxiliaryRoots_complex_injective {N : ℕ}
    (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (labels : Fin N → ℝ) (hp : Monotone labels) :
    Function.Injective (fun a : Fin N =>
      (LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots
        L ε hL hε labels hp a : ℂ))
  := by
  intro a b hab
  exact (LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_spec L ε hL hε labels hp).1.injective
    (Complex.ofReal_injective hab)



-- ADDED (reviewer 81-119, correction 5, piece 83 restated): existence of the source's strictly ordered real
-- solution from the quantum-number gap condition. Follows from `Spectral.auxiliaryRoots_spec` once
-- `Monotone (betheOccupationFrequency L I)` is derived from `BetheAdjacentGaps I`
-- (`betheOccupationIndex_monotone_iff`, `betheOccupationFrequency_eq_mul_index`, `0 < 2π/L`).
-- The reviewer's text omitted `0 < L` and `0 < ε`; they are required by `auxiliary_bethe_exists_unique`.
theorem LLFPB4_bethe_roots_exist {N : ℕ} (L ε : ℝ) (hL : 0 < L) (hε : 0 < ε)
    (I : Fin N → ℝ)
    (hg : LiebLiniger.FixedPeriod.Quantum.BetheAdjacentGaps I) :
    ∃ k : Fin N → ℝ, StrictMono k ∧
      ∀ a, LiebLiniger.FixedPeriod.Spectral.betheResidual L ε
        (LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency L I) k a = 0
  := by
  have hmono : Monotone (LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency L I) := by
    have hm := (LiebLiniger.FixedPeriod.Quantum.betheOccupationIndex_monotone_iff I).2 hg
    intro a b hab
    rw [LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency_eq_mul_index,
      LiebLiniger.FixedPeriod.Quantum.betheOccupationFrequency_eq_mul_index]
    exact mul_le_mul_of_nonneg_left (hm hab) (by positivity)
  exact ⟨_, (LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_spec L ε hL hε _ hmono).1,
    (LiebLiniger.FixedPeriod.Spectral.auxiliaryRoots_spec L ε hL hε _ hmono).2⟩



/- B4-0014-84: A nonreal spectral parameter avoids every real root -/
theorem LLFPB4_nonreal_avoids_real_roots {N : ℕ}
    (k : Fin N → ℝ) (ζ : ℂ) (hζ : ζ.im ≠ 0) :
    ζ ∉ Set.range (fun a : Fin N => (k a : ℂ))
  := by
  rintro ⟨a, ha⟩
  apply hζ
  rw [← ha]
  exact Complex.ofReal_im _



/- B4-0014-85: The two unwanted scalar coefficients cancel on shell -/
-- RECONCILE Consultations/Batch003/BetheBridge (ns LiebLiniger.FixedPeriod.ConsultationBatch003): onShell_coefficient_eq_zero_of_multiplicativeBethe (D arbitrary there).
theorem LLFPB4_unwanted_coefficients_cancel {N : ℕ}
    (L ε : ℝ) (hε : 0 < ε) (k : Fin N → ℝ)
    (j : Fin N) (z : ℂ)
    (hz : z ∉ Set.range (fun a : Fin N => (k a : ℂ)))
    (hBethe : Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
          ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) :
    let h := Complex.I * (ε : ℂ)
    let D := ∏ a : Fin N, (z - (k a : ℂ))
    ((-h) / D) * Complex.exp (-Complex.I * (k j : ℂ) * (L : ℂ) / 2) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) + h)) +
      (h / D) * Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ) / 2) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) - h)) = 0
  := by
  intro h D
  have hh : h = Complex.I * (ε : ℂ) := rfl
  have hden : (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) - h)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun a _ h0 => hε.ne' ?_
    have h' := congrArg Complex.im h0
    simp only [hh, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im] at h'
    linarith
  set Pp := ∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) + h) with hPpd
  set Pm := ∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) - h) with hPmd
  set q := Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ) / 2) with hq
  have hqq : Complex.exp (-Complex.I * (k j : ℂ) * (L : ℂ) / 2) * q = 1 := by
    rw [hq, ← Complex.exp_add]
    rw [show -Complex.I * (k j : ℂ) * (L : ℂ) / 2 + Complex.I * (k j : ℂ) * (L : ℂ) / 2 = 0 by ring]
    exact Complex.exp_zero
  have hE : Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) = q * q := by
    rw [hq, ← Complex.exp_add]
    congr 1
    ring
  have hdiv : Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) = Pp / Pm := by
    rw [hBethe, Finset.prod_div_distrib]
  have hP : q * q * Pm = Pp := (eq_div_iff hden).1 (hE.symm.trans hdiv)
  have key : Complex.exp (-Complex.I * (k j : ℂ) * (L : ℂ) / 2) * Pp = q * Pm := by
    linear_combination (-Complex.exp (-Complex.I * (k j : ℂ) * (L : ℂ) / 2)) * hP +
      (q * Pm) * hqq
  linear_combination ((-h) / D) * key



/-- Auxiliary (piece 86): clearing one unwanted D coefficient (the `-h` mirror of piece 08). -/
theorem LLFPB4_aux_P08_clear_unwanted_D {n : ℕ} (K : Fin n → ℂ) (j : Fin n) (z h : ℂ)
    (hK : Function.Injective K) (hz : z ∉ Set.range K) :
    LLFPB4_denominator K z * ((h/(z-K j)) *
      (∏ a ∈ Finset.univ.erase j, (1-h/(K j-K a))) *
      (∏ a ∈ Finset.univ.erase j, (K j-K a)/(z-K a))) =
      h * ∏ a ∈ Finset.univ.erase j, (K j-K a-h) := by
  have := LLFPB4_clear_unwanted K j z (-h) hK hz
  unfold LLFPB4_denominator at this ⊢
  simpa [sub_eq_add_neg, neg_div] using this

/-- Auxiliary (piece 86): on shell the A and D coefficients of `χ_{K[j←z]}` cancel. -/
theorem LLFPB4_aux_P08_unwanted_cancel_coeff {n : ℕ} (L ε : ℝ) (hε : 0 < ε) (k : Fin n → ℝ)
    (hk : Function.Injective (fun a : Fin n => (k a : ℂ))) (z : ℂ)
    (hz : z ∉ Set.range (fun a : Fin n => (k a : ℂ))) (j : Fin n)
    (hB : Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ) - (k a : ℂ) + Complex.I * (ε : ℂ)) /
          ((k j : ℂ) - (k a : ℂ) - Complex.I * (ε : ℂ)))) :
    ((-(Complex.I*(ε : ℂ)) / (z - (k j : ℂ))) * Complex.exp (-Complex.I*(k j : ℂ)*(L : ℂ)/2) *
        (∏ a ∈ Finset.univ.erase j, (1 + Complex.I*(ε : ℂ) / ((k j : ℂ) - (k a : ℂ)))) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ)) / (z - (k a : ℂ)))) +
      ((Complex.I*(ε : ℂ) / (z - (k j : ℂ))) * Complex.exp (Complex.I*(k j : ℂ)*(L : ℂ)/2) *
        (∏ a ∈ Finset.univ.erase j, (1 - Complex.I*(ε : ℂ) / ((k j : ℂ) - (k a : ℂ)))) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ)) / (z - (k a : ℂ)))) = 0 := by
  have hD := LLFPB4_denominator_ne_zero (fun a : Fin n => (k a : ℂ)) z hz
  have u1 := LLFPB4_clear_unwanted (fun a : Fin n => (k a : ℂ)) j z (Complex.I*(ε : ℂ)) hk hz
  have u2 := LLFPB4_aux_P08_clear_unwanted_D (fun a : Fin n => (k a : ℂ)) j z
    (Complex.I*(ε : ℂ)) hk hz
  have h85 := LLFPB4_unwanted_coefficients_cancel L ε hε k j z hz hB
  unfold LLFPB4_denominator at hD u1 u2
  beta_reduce at hD u1 u2
  dsimp only at h85
  set h : ℂ := Complex.I*(ε : ℂ) with hh
  set Dr : ℂ := ∏ a : Fin n, (z - (k a : ℂ)) with hDr
  have q1 : Dr * (-h / Dr) = -h := by field_simp
  have q2 : Dr * (h / Dr) = h := by field_simp
  apply (mul_eq_zero.1 (show Dr * _ = 0 from ?_)).resolve_left hD
  linear_combination
    Complex.exp (-Complex.I*(k j : ℂ)*(L : ℂ)/2) * u1 +
    Complex.exp (Complex.I*(k j : ℂ)*(L : ℂ)/2) * u2 +
    Dr * h85 -
    (Complex.exp (-Complex.I*(k j : ℂ)*(L : ℂ)/2) *
      ∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) + h)) * q1 -
    (Complex.exp (Complex.I*(k j : ℂ)*(L : ℂ)/2) *
      ∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ) - h)) * q2



/- B4-0014-86: Pointwise transfer eigenvalue for the same coordinate wavefunction -/
-- NEW (name proposed); exactly the frozen source transfer scalar.
noncomputable def LLFPB4_eigenvalue {n : ℕ} (L ε : ℝ) (K : Fin n → ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-Complex.I*z*(L : ℂ)/2) *
    (∏ a : Fin n, (1+Complex.I*(ε : ℂ)/(z-K a))) +
  Complex.exp (Complex.I*z*(L : ℂ)/2) *
    (∏ a : Fin n, (1-Complex.I*(ε : ℂ)/(z-K a)))

-- NEW (name proposed); pointwise literal kernel identity before any L² identification.

theorem LLFPB4_transfer_chamber_eigenvalue {n : ℕ} (L ε : ℝ)
    (hL : 0 < L) (hε : 0 < ε) (k : Fin n → ℝ)
    (hk : Function.Injective k) (z : ℂ)
    (hz : z ∉ Set.range (fun a : Fin n => (k a : ℂ)))
    (hBethe : ∀ j, Complex.exp (Complex.I*(k j : ℂ)*(L : ℂ)) =
      ∏ a ∈ Finset.univ.erase j,
        (((k j : ℂ)-(k a : ℂ)+Complex.I*(ε : ℂ)) /
          ((k j : ℂ)-(k a : ℂ)-Complex.I*(ε : ℂ))))
    (x : Fin n → ℝ) (hx : StrictMono x)
    (hbox : ∀ i, -L/2 < x i ∧ x i < L/2) :
    let K : Fin n → ℂ := fun a => (k a : ℂ)
    let h := Complex.I*(ε : ℂ)
    LLFPB4_AKernel L ε z (LLFPB4_wave h K) x +
      LLFPB4_DKernel L ε z (LLFPB4_wave h K) x =
        LLFPB4_eigenvalue L ε K z * LLFPB4_chi h K x
  := by
  have hKinj : Function.Injective (fun a : Fin n => (k a : ℂ)) :=
    fun a b hab => hk (Complex.ofReal_injective hab)
  have hA := LLFPB4_A_rational L ε hL hε _ hKinj z hz x hx hbox
  have hD := LLFPB4_D_rational L ε hL hε _ hKinj z hz x hx hbox
  dsimp only at hA hD ⊢
  rw [hA, hD]
  have hsum : (∑ j : Fin n, ((-(Complex.I*(ε : ℂ)) / (z - (k j : ℂ))) *
        Complex.exp (-Complex.I * (k j : ℂ) * (L : ℂ) / 2) *
        (∏ a ∈ Finset.univ.erase j, (1 + Complex.I*(ε : ℂ) / ((k j : ℂ) - (k a : ℂ)))) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ)) / (z - (k a : ℂ)))) *
          LLFPB4_chi (Complex.I*(ε : ℂ)) (Function.update (fun a : Fin n => (k a : ℂ)) j z) x) +
      (∑ j : Fin n, ((Complex.I*(ε : ℂ) / (z - (k j : ℂ))) *
        Complex.exp (Complex.I * (k j : ℂ) * (L : ℂ) / 2) *
        (∏ a ∈ Finset.univ.erase j, (1 - Complex.I*(ε : ℂ) / ((k j : ℂ) - (k a : ℂ)))) *
        (∏ a ∈ Finset.univ.erase j, ((k j : ℂ) - (k a : ℂ)) / (z - (k a : ℂ)))) *
          LLFPB4_chi (Complex.I*(ε : ℂ)) (Function.update (fun a : Fin n => (k a : ℂ)) j z) x) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← add_mul, LLFPB4_aux_P08_unwanted_cancel_coeff L ε hε k hKinj z hz j (hBethe j), zero_mul]
  unfold LLFPB4_eigenvalue
  linear_combination hsum

end LiebLiniger.FixedPeriod.Quantum
