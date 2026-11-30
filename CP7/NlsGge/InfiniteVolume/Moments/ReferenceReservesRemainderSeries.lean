import Mathlib.Analysis.Normed.Group.FunctionSeries
import NlsGge.Sobolev.WeightedHilbert

/-!
# The weighted tail step in the spectral remainder argument

These generic series lemmas allow the summable energy majorant to vary with
the field. A uniform bound for its sum and a decaying multiplier suffice;
no common summable majorant of the individual energies is assumed.
They do not assert the missing spectral estimate or a Birkhoff realization.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Filter Set Metric
open scoped Topology

namespace NlsGge.InfiniteVolume.Moments.ReferenceReserves

/-- Absolute convergence follows from a bounded multiplier of a genuine
nonnegative summable energy sequence. Individual terms can have either sign. -/
theorem summable_abs_of_energy_majorant {ι : Type*}
    (f a d : ι → ℝ) (C D : ℝ) (hC : 0 ≤ C) (_hD : 0 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (has : Summable a)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hf : ∀ i, |f i| ≤ C * d i * a i) :
    Summable (fun i => |f i|) := by
  apply Summable.of_nonneg_of_le (fun i => abs_nonneg (f i)) _
    (has.mul_left (C * D))
  intro i
  exact (hf i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hd i).2 hC) (ha i))

/-- An explicit tail bound, using the total energy only after summability
has been established. The finite exceptional set includes every low mode. -/
theorem abs_tsum_compl_le_energy {ι : Type*}
    (f a d : ι → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (ha : ∀ i, 0 ≤ a i) (has : Summable a)
    (hfs : Summable (fun i => |f i|)) (F : Finset ι)
    (hd : ∀ i, i ∉ F → d i ≤ D)
    (hf : ∀ i, |f i| ≤ C * d i * a i) :
    |∑' i : {i // i ∉ F}, f i| ≤ C * D * ∑' i, a i := by
  have htail := hfs.subtype (fun i => i ∉ F)
  have hat := has.subtype (fun i => i ∉ F)
  have hbound : (∑' i : {i // i ∉ F}, |f i|) ≤
      ∑' i : {i // i ∉ F}, (C * D) * a i := by
    apply htail.tsum_le_tsum _ (hat.mul_left (C * D))
    intro i
    exact (hf i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd i i.property) hC) (ha i))
  have hsub : (∑' i : {i // i ∉ F}, a i) ≤ ∑' i, a i :=
    has.tsum_subtype_le a {i | i ∉ F} ha
  rw [tsum_mul_left] at hbound
  calc
    |∑' i : {i // i ∉ F}, f i| ≤ ∑' i : {i // i ∉ F}, |f i| := by
      have hn : Summable (fun i : {i // i ∉ F} => ‖f i‖) := by
        simpa only [Real.norm_eq_abs, Function.comp_def] using htail
      simpa only [Real.norm_eq_abs] using
        (norm_tsum_le_tsum_norm (f := fun i : {i // i ∉ F} => f i) hn)
    _ ≤ C * D * ∑' i : {i // i ∉ F}, a i := hbound
    _ ≤ C * D * ∑' i, a i :=
      mul_le_mul_of_nonneg_left hsub (mul_nonneg hC hD)

/-- Uniform convergence on an energy-bounded family from a multiplier
tending to zero at infinity. The energy sequence may depend on the field. -/
theorem tendstoUniformlyOn_tsum_of_energy_bound {ι X : Type*}
    (f a : ι → X → ℝ) (d : ι → ℝ) (s : Set X)
    (C D M : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : ∀ x ∈ s, ∀ i, 0 ≤ a i x)
    (has : ∀ x ∈ s, Summable (fun i => a i x))
    (henergy : ∀ x ∈ s, (∑' i, a i x) ≤ M)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hdecay : Tendsto d cofinite (𝓝 0))
    (hf : ∀ x ∈ s, ∀ i, |f i x| ≤ C * d i * a i x) :
    TendstoUniformlyOn (fun F : Finset ι => fun x => ∑ i ∈ F, f i x)
      (fun x => ∑' i, f i x) atTop s := by
  classical
  refine tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  let δ := ε / (C * M + 1)
  have hCM : 0 ≤ C * M := mul_nonneg hC hM
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hevent : ∀ᶠ i in cofinite, d i < δ :=
    (tendsto_order.mp hdecay).2 δ hδ
  have hfinite : {i | ¬d i < δ}.Finite := eventually_cofinite.mp hevent
  let F := hfinite.toFinset
  filter_upwards [eventually_ge_atTop F] with G hFG x hx
  have hfs := summable_abs_of_energy_majorant (fun i => f i x)
    (fun i => a i x) d C D hC hD (ha x hx) (has x hx) hd (hf x hx)
  have htail := abs_tsum_compl_le_energy (fun i => f i x)
    (fun i => a i x) d C δ hC hδ.le (ha x hx) (has x hx) hfs G
    (fun i hi => le_of_lt (by
      by_contra h
      have hiF : i ∈ F := by simpa only [F, Set.Finite.mem_toFinset, mem_ofPred_eq] using h
      exact hi (hFG hiF))) (hf x hx)
  have hnorm : Summable (fun i => ‖f i x‖) := by
    simpa only [Real.norm_eq_abs] using hfs
  have hsreal : Summable (fun i => f i x) := hnorm.of_norm
  rw [dist_eq_norm, ← hsreal.sum_add_tsum_subtype_compl G,
    add_sub_cancel_left, Real.norm_eq_abs]
  calc
    |∑' i : {i // i ∉ G}, f i x| ≤ C * δ * ∑' i, a i x := htail
    _ ≤ C * δ * M := mul_le_mul_of_nonneg_left (henergy x hx) (mul_nonneg hC hδ.le)
    _ < ε := by
      dsimp [δ]
      have hden : 0 < C * M + 1 := by positivity
      have hid : C * (ε / (C * M + 1)) * M = ε * (C * M) / (C * M + 1) := by ring
      rw [hid, div_lt_iff₀ hden]
      nlinarith only [hε]

/-- Continuity of the full series follows from the preceding uniform tail
argument and continuity of each summand on the same carrier. -/
theorem continuousOn_tsum_of_energy_bound {ι X : Type*} [TopologicalSpace X]
    (f a : ι → X → ℝ) (d : ι → ℝ) (s : Set X)
    (C D M : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (ha : ∀ x ∈ s, ∀ i, 0 ≤ a i x)
    (has : ∀ x ∈ s, Summable (fun i => a i x))
    (henergy : ∀ x ∈ s, (∑' i, a i x) ≤ M)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ D)
    (hdecay : Tendsto d cofinite (𝓝 0))
    (hf : ∀ x ∈ s, ∀ i, |f i x| ≤ C * d i * a i x)
    (hc : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑' i, f i x) s := by
  apply (tendstoUniformlyOn_tsum_of_energy_bound f a d s C D M
    hC hD hM ha has henergy hd hdecay hf).continuousOn
  exact Frequently.of_forall (fun F => continuousOn_finsetSum F (fun i _ => hc i))

/-- The same continuity criterion on the genuine weighted Hilbert carrier.
The energy majorant is its actual squared norm, rather than a totalized
series used without a summability proof. -/
theorem continuousOn_tsum_of_weighted_energy_bound {X : Type*} [TopologicalSpace X]
    (w : ℤ → ℝ) [Fact (∀ n, 0 < w n)]
    (z : X → NlsGge.Pilot.WeightedHilbert w) (f : ℤ → X → ℝ)
    (d : ℤ → ℝ) (s : Set X) (C D M : ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hz : ∀ x ∈ s, ‖z x‖ ≤ M)
    (hd : ∀ n, 0 ≤ d n ∧ d n ≤ D)
    (hdecay : Tendsto d cofinite (𝓝 0))
    (hf : ∀ x ∈ s, ∀ n, |f n x| ≤ C * d n * (w n * ‖(z x : ℤ → ℂ) n‖ ^ 2))
    (hc : ∀ n, ContinuousOn (f n) s) :
    ContinuousOn (fun x => ∑' n, f n x) s := by
  apply continuousOn_tsum_of_energy_bound f
    (fun n x => w n * ‖(z x : ℤ → ℂ) n‖ ^ 2) d s C D (M ^ 2)
    hC hD (sq_nonneg M)
    (fun _ _ n => mul_nonneg (Fact.out (p := ∀ n, 0 < w n) n).le (sq_nonneg _))
    (fun x _ => (NlsGge.Pilot.weightedHilbert_hasSum w (z x)).summable)
    (fun x hx => ?_) hd hdecay hf hc
  rw [← NlsGge.Pilot.weightedHilbert_norm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) hM).mpr (hz x hx)

end NlsGge.InfiniteVolume.Moments.ReferenceReserves
