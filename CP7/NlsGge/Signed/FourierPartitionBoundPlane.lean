import NlsGge.Signed.FourierPartitionBoundAssembly
import NlsGge.Signed.FourierPartitionBoundRatio
import NlsGge.Signed.FourierPartitionBoundCharge
import NlsGge.Signed.EnsembleTransportSpectral
import NlsGge.Signed.FinitePerturbation
import NlsGge.Signed.FourierPartitionBoundShell

/-! CP7 FP-13, plane specialization (no Schur input): energy summability and measurability on the physical Fourier
plane, `planeField = synth`, the splitting `E = E' + δ Q_{2k}`, the charge lower bound in plane terms, and the
product reindexing `Fin (2N+1) → Icc (-N) N`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace NlsGge.Signed.Periodic
open CP7PhysicalPeriodProbe NlsGge.Signed NlsGge.Hierarchy.Positive

/-- The reference with ONE coefficient decreased: `σ_k ↦ σ_k − ε ω_k`. -/
def decreaseCoeff (p b : ℝ) (σ : ℕ → ℝ) (k : ℕ) (ε : ℝ) : ℕ → ℝ :=
  fun j => if j = k then σ j - ε * factorialWeight p b k else σ j

/-- Relative Fourier partition `Z^F_{W;S,L,N} = 𝒵^F_{W,L,N} / ∏_{|n|≤N}(π/a_{n,L})`, `a_{n,L} = S(2πn/L)`. -/
def relativeFourierPartition (β : ℕ → ℝ) (S : ℕ → ℝ) (L : ℝ) (N : ℕ) (hE : EnergySummable β L N) : ℝ :=
  (rawCanonical β L N hE).toReal /
    ∏ i : Fin (2 * N + 1), Real.pi / evenSeries S (physicalFrequency L (mode N i))

theorem decreaseCoeff_eq (p b : ℝ) (σ : ℕ → ℝ) (k : ℕ) (ε : ℝ) :
    decreaseCoeff p b σ k ε = fun j => σ j - (if j = k then ε * factorialWeight p b k else 0) := by
  funext j; unfold decreaseCoeff; split_ifs <;> simp

theorem evenSeries_decreaseCoeff {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} {B : ℝ}
    (hσ : ∀ j, |σ j| ≤ B * factorialWeight p b j) (k : ℕ) (ε r : ℝ) :
    evenSeries (decreaseCoeff p b σ k ε) r = evenSeries σ r - ε * factorialWeight p b k * r ^ (2 * k) := by
  rw [decreaseCoeff_eq]
  have := evenSeries_decrement hp hσ k ε r
  unfold decrementSeq at this
  rw [this]; ring

/-- Energy summability on the physical Fourier plane for every coefficient sequence with the factorial majorant. -/
theorem energySummable_plane {p b : ℝ} (hp : 2 < p) (hb : 0 < b) (L : ℝ) (hL : 0 < L) (β : ℕ → ℝ) (B : ℝ)
    (hβ : ∀ j, |β j| ≤ B * factorialWeight p b j) (N : ℕ) : EnergySummable β L N := by
  intro z
  have h := summable_of_absSummable L hL (planeSmooth L hL N z) β
    (plane_absSummable hp hb L hL β B hβ N z _ (planeSmooth_toFun L hL N z))
  rwa [planeSmooth_toFun] at h

theorem continuous_planeCharge (L : ℝ) (hL : 0 < L) (N j : ℕ) :
    Continuous (fun z : Plane N => periodCharge j L (planeField L N z)) := by
  have h := NlsGge.HierarchyRiccati.Core.continuous_localCharge38 N j
  have hc : Continuous (fun z : Plane N => periodCharge j 1 (planeField 1 N ((Real.sqrt L) • z))) := by
    have : (fun z : Plane N => periodCharge j 1 (planeField 1 N ((Real.sqrt L) • z))) =
        fun z => NlsGge.HierarchyRiccati.Core.localCharge38 (NlsGge.Pilot.planeReal N ((Real.sqrt L) • z)) j := by
      funext z; rw [planeField_one_eq, plane_localCharge_eq_periodCharge]
    rw [this]
    exact h.comp (continuous_const_smul _)
  have : (fun z : Plane N => periodCharge j L (planeField L N z)) =
      fun z => (L ^ (2 * j + 1))⁻¹ * periodCharge j 1 (planeField 1 N ((Real.sqrt L) • z)) := by
    funext z
    rw [plane_charge_unit_scaling L hL N z j]
    field_simp
  rw [this]
  exact continuous_const.mul hc

theorem measurable_planeEnergy (β : ℕ → ℝ) (L : ℝ) (hL : 0 < L) (N : ℕ) :
    Measurable (fun z : Plane N => ∑' j : ℕ, β j * periodCharge j L (planeField L N z)) :=
  Measurable.tsum fun j => (continuous_const.mul (continuous_planeCharge L hL N j)).measurable

theorem planeField_eq_synth (L : ℝ) (N : ℕ) (z : Plane N) :
    planeField L N z = NlsGge.Signed.FourierTailSobolev.synth L N z := by
  funext x
  unfold planeField NlsGge.Signed.FourierTailSobolev.synth NlsGge.Signed.FourierTailSobolev.expSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : physicalFrequency L (mode N i) = NlsGge.InfiniteVolume.freq L ((i.val : ℤ) - (N : ℤ)) := rfl
  rw [this]; ring

section Uniform
open NlsGge.Signed.FourierPartitionShell

/-- `partition_bound_of_ball` with the constant `K` independent of the measure space. -/
theorem partition_bound_uniform.{u} (δ c s C d : ℝ) (hδ : 0 < δ) (hc : 0 < c) (hs : 1 ≤ s) (hC : 0 < C)
    (hd : 0 < d) (hds : d < s) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : Type u) [MeasurableSpace X] (ν : Measure X)
      (E E' q n : X → ℝ) (_hE' : Measurable E') (hn : Measurable n) (hn0 : ∀ x, 0 ≤ n x)
      (_hsplit : ∀ x, E x = E' x + δ * q x) (hq0 : ∀ x, 0 ≤ q x)
      (hq : ∀ x, 1 ≤ n x → c * n x ^ s ≤ q x) (P' : ℝ≥0∞)
      (_hball : ∀ R : ℝ, 1 ≤ R →
        ∫⁻ x in {x | n x < R}, ENNReal.ofReal (Real.exp (-E' x)) ∂ν ≤
          ENNReal.ofReal (Real.exp (C * (1 + R) ^ d)) * P'),
      ∫⁻ x, ENNReal.ofReal (Real.exp (-E x)) ∂ν ≤ ENNReal.ofReal K * P' := by
  have hsum := summable_exp_poly_sub hC (by positivity : 0 < δ * c) hd hds hs
  set g : ℕ → ℝ := fun j => Real.exp (C * ((j : ℝ) + 3) ^ d - δ * c * ((j : ℝ) + 1) ^ s) with hg
  have hg0 : ∀ j, 0 ≤ g j := fun j => (Real.exp_pos _).le
  refine ⟨Real.exp (C * (1 + 1) ^ d) + ∑' j, g j, by positivity, ?_⟩
  intro X _ ν E E' q n hE' hn hn0 hsplit hq0 hq P' hball
  set w : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-E' x)) with hw
  have hwm : Measurable w := by
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hE'.neg)
  have hpt : ∀ x, ENNReal.ofReal (Real.exp (-E x)) = w x * ENNReal.ofReal (Real.exp (-δ * q x)) := by
    intro x
    rw [hw, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, hsplit x]
    congr 2; ring
  have hsh := shell_lintegral_bound ν w hwm n q hn hn0 δ c s hδ hc (by linarith) hq hq0
  simp_rw [hpt]
  refine hsh.trans ?_
  have h1 : ∫⁻ x in {x | n x < 1}, w x ∂ν ≤ ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d)) * P' :=
    hball 1 le_rfl
  have h2 : ∀ j : ℕ, ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
      ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν ≤ ENNReal.ofReal (g j) * P' := by
    intro j
    have hb := hball ((j : ℝ) + 2) (by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)])
    calc ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
          ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν
        ≤ ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
            (ENNReal.ofReal (Real.exp (C * (1 + ((j : ℝ) + 2)) ^ d)) * P') := mul_le_mul' le_rfl hb
      _ = ENNReal.ofReal (g j) * P' := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 3
          have : (1 + ((j : ℝ) + 2)) = (j : ℝ) + 3 := by ring
          rw [this]; ring
  calc ∫⁻ x in {x | n x < 1}, w x ∂ν + ∑' j : ℕ, ENNReal.ofReal (Real.exp (-δ * (c * ((j : ℝ) + 1) ^ s))) *
        ∫⁻ x in {x | n x < (j : ℝ) + 2}, w x ∂ν
      ≤ ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d)) * P' + ∑' j : ℕ, ENNReal.ofReal (g j) * P' :=
        add_le_add h1 (ENNReal.tsum_le_tsum h2)
    _ = ENNReal.ofReal (Real.exp (C * (1 + 1) ^ d) + ∑' j, g j) * P' := by
        rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg hg0 hsum,
          ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hg0), add_mul]

end Uniform

/-- The relative `H¹`-ball bound hypothesis for a reference `τ` (the Schur change-of-variables output):
`∫_{‖u‖_{H¹}<R} e^{-E_τ} ≤ e^{C(1+R)^d} ∏ π/τ(ξ_n)`. -/
def BallBound (L : ℝ) (τ : ℕ → ℝ) (d : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (R : ℝ), 1 ≤ R →
    ∫⁻ z in {z : Plane N | Real.sqrt (NlsGge.Signed.FourierPartitionCharge.h1sq L N z) < R},
        ENNReal.ofReal (Real.exp (-∑' j : ℕ, τ j * periodCharge j L (planeField L N z))) ≤
      ENNReal.ofReal (Real.exp (C * (1 + R) ^ d)) *
        ENNReal.ofReal (∏ i : Fin (2 * N + 1), Real.pi / evenSeries τ (physicalFrequency L (mode N i)))

/-- One reserve step: a ball bound for the decreased reference `τ' = decreaseCoeff τ k (ητ/4)` gives a bound for `τ`
against the Gaussian of `τ'`, uniformly in `N`. -/
theorem reserve_step {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {τ : ℕ → ℝ} {Bτ ητ : ℝ}
    (hτ : IsConvexReferenceWith p b τ Bτ ητ) (L : ℝ) (hL : 0 < L) (k : ℕ) (hk : 1 ≤ k)
    {d : ℝ} (hd : 0 < d) (hdk : d < (k : ℝ) + 1)
    (hball : BallBound L (decreaseCoeff p b τ k (ητ / 4)) d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (N : ℕ) (hE : EnergySummable τ L N),
      rawCanonical τ L N hE ≤ ENNReal.ofReal K * ENNReal.ofReal
        (∏ i : Fin (2 * N + 1),
          Real.pi / evenSeries (decreaseCoeff p b τ k (ητ / 4)) (physicalFrequency L (mode N i))) := by
  have hp0 : 0 < p := by linarith
  have hη : 0 < ητ := hτ.2.1
  set ε : ℝ := ητ / 4 with hε
  have hε0 : 0 < ε := by positivity
  set δ : ℝ := ε * factorialWeight p b k with hδ
  have hδ0 : 0 < δ := mul_pos hε0 (factorialWeight_pos hb k)
  obtain ⟨c, hc, hcb⟩ := NlsGge.Signed.FourierPartitionCharge.charge_k_lower_h1 L hL k hk
  obtain ⟨C, hC, hCb⟩ := hball
  obtain ⟨K, hK0, hKb⟩ := partition_bound_uniform.{0} δ c ((k : ℝ) + 1) C d hδ0 hc (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith) hC hd hdk
  -- the decreased reference is a convex reference
  obtain ⟨hdec, -⟩ := (admissible_finite_perturbation hp hb).2 τ Bτ ητ hτ k ε hε0 (by rw [hε]; linarith)
  have hdec' : IsConvexReferenceWith p b (decreaseCoeff p b τ k ε) (Bτ + ε) (ητ - ε) := by
    rw [decreaseCoeff_eq]; exact hdec
  refine ⟨K, hK0, fun N hE => ?_⟩
  set τ' := decreaseCoeff p b τ k ε with hτ'
  have hE' : EnergySummable τ' L N := energySummable_plane hp hb L hL τ' (Bτ + ε) hdec'.2.2.1 N
  set E : Plane N → ℝ := fun z => ∑' j : ℕ, τ j * periodCharge j L (planeField L N z) with hEdef
  set E' : Plane N → ℝ := fun z => ∑' j : ℕ, τ' j * periodCharge j L (planeField L N z) with hE'def
  set q : Plane N → ℝ := fun z => periodCharge k L (planeField L N z) with hq
  set n : Plane N → ℝ := fun z => Real.sqrt (NlsGge.Signed.FourierPartitionCharge.h1sq L N z) with hn
  have hq0 : ∀ z, 0 ≤ q z := fun z => by
    have := periodCharge_nonneg L hL (planeSmooth L hL N z) k
    rwa [planeSmooth_toFun] at this
  have hsplit : ∀ z, E z = E' z + δ * q z := by
    intro z
    have hs1 := hE' z
    have hfin : Summable (fun j : ℕ => (if j = k then δ else 0) * periodCharge j L (planeField L N z)) :=
      summable_of_ne_finset_zero (s := {k}) fun j hj => by
        have : j ≠ k := by simpa using hj
        simp [this]
    have hτeq : ∀ j, τ j * periodCharge j L (planeField L N z) =
        τ' j * periodCharge j L (planeField L N z) +
          (if j = k then δ else 0) * periodCharge j L (planeField L N z) := by
      intro j
      simp only [hτ', decreaseCoeff, hδ]
      split_ifs <;> ring
    simp only [hEdef, hE'def]
    simp_rw [hτeq]
    rw [hs1.tsum_add hfin]
    congr 1
    rw [tsum_eq_single k]
    · simp [q]
    · intro j hj; simp [hj]
  have hn0 : ∀ z, 0 ≤ n z := fun z => Real.sqrt_nonneg _
  have hh1m : Measurable (fun z : Plane N => NlsGge.Signed.FourierPartitionCharge.h1sq L N z) := by
    unfold NlsGge.Signed.FourierPartitionCharge.h1sq
    fun_prop
  have hnm : Measurable n := Real.continuous_sqrt.measurable.comp hh1m
  have hqn : ∀ z, 1 ≤ n z → c * n z ^ ((k : ℝ) + 1) ≤ q z := by
    intro z hz
    have hh : 1 ≤ NlsGge.Signed.FourierPartitionCharge.h1sq L N z := by
      have := Real.one_le_sqrt.mp hz
      exact this
    have h0 := hcb N z hh
    have hsy : n z ^ ((k : ℝ) + 1) = (NlsGge.Signed.FourierPartitionCharge.h1sq L N z) ^ (((k : ℝ) + 1) / 2) := by
      simp only [hn]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    rw [hsy]
    simpa [q, planeField_eq_synth] using h0
  have := hKb (Plane N) volume E E' q n (measurable_planeEnergy τ' L hL N) hnm hn0 hsplit hq0 hqn
    (ENNReal.ofReal (∏ i : Fin (2 * N + 1),
          Real.pi / evenSeries τ' (physicalFrequency L (mode N i)))) (fun R hR => hCb N R hR)
  exact this

theorem prod_mode (N : ℕ) (f : ℤ → ℝ) :
    ∏ i : Fin (2 * N + 1), f (mode N i) = ∏ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f n := by
  refine Finset.prod_bij (fun i _ => mode N i) (fun i _ => ?_) (fun i _ j _ h => ?_) (fun n hn => ?_)
    (fun i _ => rfl)
  · have := i.2
    unfold mode
    simp only [Finset.mem_Icc]
    omega
  · unfold mode at h
    apply Fin.ext
    omega
  · simp only [Finset.mem_Icc] at hn
    refine ⟨⟨(n + N).toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    unfold mode
    simp only
    omega

theorem reserve_small_gen {p b : ℝ} (hp : 0 < p) {σ : ℕ → ℝ} {B η : ℝ}
    (hW : IsConvexReferenceWith p b σ B η) (k : ℕ) (ε : ℝ) (hεη : ε ≤ η / 2) (hε : 0 < ε) (r : ℝ) :
    ε * factorialWeight p b k * r ^ (2 * k) ≤ evenSeries σ r / 2 := by
  have h1 := hW.le_evenSeries hp r
  have h2 := single_term_le_symbol (p := p) (b := b) hp k r
  have hη : 0 < η := hW.2.1
  have hω := factorialWeight_nonneg p b k
  have hr : 0 ≤ r ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg r) k
  have h3 : ε * (factorialWeight p b k * r ^ (2 * k)) ≤ (η / 2) * factorialSymbol p b r :=
    mul_le_mul hεη h2 (mul_nonneg hω hr) (by linarith)
  nlinarith

/-- The reserve changes the free Gaussian product by a uniformly bounded factor. -/
theorem ratio_plane {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {σ : ℕ → ℝ} {B η : ℝ}
    (hW : IsConvexReferenceWith p b σ B η) (L : ℝ) (hL : 0 < L) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hεη : ε ≤ η / 2) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ N : ℕ,
      ∏ i : Fin (2 * N + 1), Real.pi / evenSeries (decreaseCoeff p b σ k ε) (physicalFrequency L (mode N i)) ≤
        c * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries σ (physicalFrequency L (mode N i)) := by
  have hp0 : 0 < p := by linarith
  have hδ : 0 < ε * factorialWeight p b k := mul_pos hε (factorialWeight_pos hb k)
  obtain ⟨c, hc1, hc⟩ := NlsGge.Signed.FourierPartitionRatio.reserve_product_ratio hp0 hb ⟨B, η, hW⟩ L hL k
    (ε * factorialWeight p b k) hδ (reserve_small_gen hp0 hW k ε hεη hε)
  have hS0 : ∀ r, 0 < evenSeries σ r := fun r => IsConvexReference.evenSeries_pos hp0 ⟨B, η, hW⟩ r
  refine ⟨c, hc1, fun N => ?_⟩
  have hpt : ∀ i : Fin (2 * N + 1),
      Real.pi / evenSeries (decreaseCoeff p b σ k ε) (physicalFrequency L (mode N i)) =
        (evenSeries σ (physicalFrequency L (mode N i)) /
          (evenSeries σ (physicalFrequency L (mode N i)) - ε * factorialWeight p b k *
            (physicalFrequency L (mode N i)) ^ (2 * k))) *
        (Real.pi / evenSeries σ (physicalFrequency L (mode N i))) := by
    intro i
    rw [evenSeries_decreaseCoeff hp0 hW.2.2.1]
    have h0 := hS0 (physicalFrequency L (mode N i))
    have h1 := reserve_small_gen hp0 hW k ε hεη hε (physicalFrequency L (mode N i))
    have h2 : 0 < evenSeries σ (physicalFrequency L (mode N i)) - ε * factorialWeight p b k *
        (physicalFrequency L (mode N i)) ^ (2 * k) := by linarith
    field_simp
  simp_rw [hpt]
  rw [Finset.prod_mul_distrib]
  have hP : 0 ≤ ∏ i : Fin (2 * N + 1), Real.pi / evenSeries σ (physicalFrequency L (mode N i)) :=
    Finset.prod_nonneg fun i _ => div_nonneg Real.pi_pos.le (hS0 _).le
  refine mul_le_mul_of_nonneg_right ?_ hP
  rw [prod_mode N (fun n => evenSeries σ (physicalFrequency L n) /
    (evenSeries σ (physicalFrequency L n) - ε * factorialWeight p b k * (physicalFrequency L n) ^ (2 * k)))]
  have := hc (Finset.Icc (-(N : ℤ)) (N : ℤ))
  exact this

theorem ref_dec {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {τ : ℕ → ℝ} {B η : ℝ} (hτ : IsConvexReferenceWith p b τ B η)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) (hεη : ε ≤ η / 2) :
    IsConvexReferenceWith p b (decreaseCoeff p b τ k ε) (B + ε) (η - ε) := by
  obtain ⟨hdec, -⟩ := (admissible_finite_perturbation hp hb).2 τ B η hτ k ε hε hεη
  rw [decreaseCoeff_eq]; exact hdec

theorem relative_bound {p b : ℝ} (hp : 2 < p) (hb : 0 < b) {τ : ℕ → ℝ} {Bτ ητ : ℝ}
    (hτ : IsConvexReferenceWith p b τ Bτ ητ) (L : ℝ) (hL : 0 < L) (k : ℕ) (hk : 1 ≤ k)
    {d : ℝ} (hd : 0 < d) (hdk : d < (k : ℝ) + 1)
    (hball : BallBound L (decreaseCoeff p b τ k (ητ / 4)) d)
    (Sstar : ℕ → ℝ) (hS : ∀ r, 0 < evenSeries Sstar r) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ N : ℕ, ∏ i : Fin (2 * N + 1),
        Real.pi / evenSeries (decreaseCoeff p b τ k (ητ / 4)) (physicalFrequency L (mode N i)) ≤
      c * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries Sstar (physicalFrequency L (mode N i))) :
    ∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable τ L N, rawCanonical τ L N hE < ⊤ ∧
      relativeFourierPartition τ Sstar L N hE ≤ C := by
  obtain ⟨K, hK0, hK⟩ := reserve_step hp hb hτ L hL k hk hd hdk hball
  refine ⟨K * c, fun N => ?_⟩
  have hE := energySummable_plane hp hb L hL τ Bτ hτ.2.2.1 N
  refine ⟨hE, ?_, ?_⟩
  · exact lt_of_le_of_lt (hK N hE) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  · have hraw := hK N hE
    set F : ℝ := ∏ i : Fin (2 * N + 1),
      Real.pi / evenSeries (decreaseCoeff p b τ k (ητ / 4)) (physicalFrequency L (mode N i)) with hF
    set G : ℝ := ∏ i : Fin (2 * N + 1), Real.pi / evenSeries Sstar (physicalFrequency L (mode N i)) with hG
    have hGpos : 0 < G := Finset.prod_pos fun i _ => div_pos Real.pi_pos (hS _)
    have hp0 : 0 < p := by linarith
    have hF0 : 0 ≤ F := Finset.prod_nonneg fun i _ => div_nonneg Real.pi_pos.le
      (IsConvexReference.evenSeries_pos hp0 ⟨_, _, ref_dec hp hb hτ k (ητ / 4) (by linarith [hτ.2.1])
        (by linarith [hτ.2.1])⟩ _).le
    have h1 : (rawCanonical τ L N hE).toReal ≤ K * F := by
      have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hraw
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0, ENNReal.toReal_ofReal hF0] at this
    unfold relativeFourierPartition
    rw [div_le_iff₀ hGpos]
    calc (rawCanonical τ L N hE).toReal ≤ K * F := h1
      _ ≤ K * (c * G) := mul_le_mul_of_nonneg_left (hc N) hK0
      _ = K * c * G := by ring

/-- **Conditional FP-13** (`thm:FP-13`): the conclusion of the source proposition, derived from the relative `H¹`-ball
bound for convex references (output of the Schur change of variables) with an exponent `d` depending only on `p`. -/
theorem fourier_partition_upper_bound_of_ball (p b : ℝ) (hp : 2 < p) (hb : 0 < b) (σ : ℕ → ℝ)
    (hσ : IsConvexReference p b σ) (L : ℝ) (hL : 0 < L)
    (hball : ∃ d : ℝ, 0 < d ∧ ∀ τ : ℕ → ℝ, IsConvexReference p b τ → BallBound L τ d) :
    (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable σ L N, rawCanonical σ L N hE < ⊤ ∧
        relativeFourierPartition σ σ L N hE ≤ C) ∧
    (∀ (k : ℕ) (B η : ℝ), IsConvexReferenceWith p b σ B η → ∀ ε : ℝ, 0 < ε → ε ≤ η / 2 →
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) (decreaseCoeff p b σ k ε) L N hE ≤ C) ∧
      (∃ C : ℝ, ∀ N : ℕ, ∃ hE : EnergySummable (decreaseCoeff p b σ k ε) L N,
        rawCanonical (decreaseCoeff p b σ k ε) L N hE < ⊤ ∧
        relativeFourierPartition (decreaseCoeff p b σ k ε) σ L N hE ≤ C)) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨d, hd, hB⟩ := hball
  set k : ℕ := ⌈d⌉₊ + 1 with hkdef
  have hk1 : 1 ≤ k := by omega
  have hdk : d < (k : ℝ) + 1 := by
    have := Nat.le_ceil d
    rw [hkdef]; push_cast; linarith
  have hpos : ∀ {τ : ℕ → ℝ} {B η : ℝ}, IsConvexReferenceWith p b τ B η → ∀ r, 0 < evenSeries τ r :=
    fun {τ B η} h r => IsConvexReference.evenSeries_pos hp0 ⟨B, η, h⟩ r
  refine ⟨?_, ?_⟩
  · obtain ⟨B, η, hW⟩ := hσ
    have hη := hW.2.1
    have hdec := ref_dec hp hb hW k (η / 4) (by positivity) (by linarith)
    obtain ⟨c, hc1, hc⟩ := ratio_plane hp hb hW L hL k (η / 4) (by positivity) (by linarith)
    exact relative_bound hp hb hW L hL k hk1 hd hdk (hB _ ⟨_, _, hdec⟩) σ (hpos hW) c (by linarith) hc
  · intro k0 B0 η0 hW0 ε hε hεη
    have hη0 := hW0.2.1
    have hβ := ref_dec hp hb hW0 k0 ε hε hεη
    set β' := decreaseCoeff p b σ k0 ε with hβ'
    have hη' : 0 < η0 - ε := hβ.2.1
    have hε2 : 0 < (η0 - ε) / 4 := by positivity
    have hβ'' := ref_dec hp hb hβ k ((η0 - ε) / 4) hε2 (by linarith)
    obtain ⟨c1, hc1, hr1⟩ := ratio_plane hp hb hβ L hL k ((η0 - ε) / 4) hε2 (by linarith)
    obtain ⟨c2, hc2, hr2⟩ := ratio_plane hp hb hW0 L hL k0 ε hε hεη
    have hball' := hB _ ⟨_, _, hβ''⟩
    refine ⟨?_, ?_⟩
    · exact relative_bound hp hb hβ L hL k hk1 hd hdk hball' β' (hpos hβ) c1 (by linarith) hr1
    · refine relative_bound hp hb hβ L hL k hk1 hd hdk hball' σ (hpos hW0) (c1 * c2) (by positivity)
        (fun N => ?_)
      have hP : 0 ≤ ∏ i : Fin (2 * N + 1), Real.pi / evenSeries β' (physicalFrequency L (mode N i)) :=
        Finset.prod_nonneg fun i _ => div_nonneg Real.pi_pos.le (hpos hβ _).le
      calc _ ≤ c1 * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries β' (physicalFrequency L (mode N i)) := hr1 N
        _ ≤ c1 * (c2 * ∏ i : Fin (2 * N + 1), Real.pi / evenSeries σ (physicalFrequency L (mode N i))) :=
          mul_le_mul_of_nonneg_left (hr2 N) (by linarith)
        _ = _ := by ring

end NlsGge.Signed.Periodic
