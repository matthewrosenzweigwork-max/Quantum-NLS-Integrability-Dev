import NlsGge.Probability.LocalPositiveMeasures
import NlsGge.InfiniteVolume.Probability.RieszRepresentation
import NlsGge.Probability.MeasureConvergence
import NlsGge.Probability.RadonNikodym
import NlsGge.Probability.MeasureUniqueness
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.LinearAlgebra.Countable
import Mathlib.Topology.MetricSpace.Polish

open MeasureTheory
open Filter
open scoped CompactlySupported Topology

namespace NlsGge.InfiniteVolume.Probability

/-- The real-valued tent with rational breakpoints `a < b < c`. -/
noncomputable def rationalTentValue (a b c : ℚ) (x : ℝ) : ℝ :=
  max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b)))

/-- A compactly supported rational tent. -/
noncomputable def rationalTent (a b c : ℚ) (hab : a < b) (hbc : b < c) : C_c(ℝ, ℝ) := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  refine ⟨⟨rationalTentValue a b c, ?_⟩, ?_⟩
  · fun_prop [rationalTentValue]
  · have hcompact : IsCompact (Set.Icc (a : ℝ) c) := isCompact_Icc
    apply HasCompactSupport.of_support_subset_isCompact hcompact
    apply Function.support_subset_iff'.mpr
    intro x hxIcc
    have hnot : x < (a : ℝ) ∨ (c : ℝ) < x := by
      rcases lt_or_ge x (a : ℝ) with hleft | hleft
      · exact Or.inl hleft
      · rcases lt_or_ge (c : ℝ) x with hright | hright
        · exact Or.inr hright
        · exact False.elim (hxIcc ⟨hleft, hright⟩)
    rcases hnot with hleft | hright
    · have hleft' : (x - (a : ℝ)) / ((b : ℝ) - a) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · linarith
        · exact le_of_lt (sub_pos.mpr habR)
      have hmin : min ((x - (a : ℝ)) / ((b : ℝ) - a))
          (((c : ℝ) - x) / ((c : ℝ) - b)) ≤ 0 :=
        (min_le_left _ _).trans hleft'
      simp [rationalTentValue, max_eq_left hmin]
    · have hright' : ((c : ℝ) - x) / ((c : ℝ) - b) ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · linarith
        · exact le_of_lt (sub_pos.mpr hbcR)
      have hmin : min ((x - (a : ℝ)) / ((b : ℝ) - a))
          (((c : ℝ) - x) / ((c : ℝ) - b)) ≤ 0 :=
        (min_le_right _ _).trans hright'
      simp [rationalTentValue, max_eq_left hmin]

/-- Rational finite linear combinations of rational tents. -/
noncomputable def rationalPLTestSpace : Submodule ℚ (C_c(ℝ, ℝ)) :=
  Submodule.span ℚ {f | ∃ a b c : ℚ, ∃ hab : a < b, ∃ hbc : b < c,
    f = rationalTent a b c hab hbc}

def rationalIntervalUnion (F : Finset (ℚ × ℚ)) : Set ℝ :=
  ⋃ p ∈ (F : Set (ℚ × ℚ)), Set.Ioo (p.1 : ℝ) (p.2 : ℝ)

noncomputable def coordinateTopology (A : Set (C_c(ℝ, ℝ))) :
    TopologicalSpace LocalPositiveMeasure :=
  TopologicalSpace.generateFrom
    {s | ∃ f : C_c(ℝ, ℝ), f ∈ A ∧ ∃ U : Set ℝ, IsOpen U ∧
      s = {μ : LocalPositiveMeasure | testIntegral f μ ∈ U}}

theorem coordinateTopology_eq_induced_coordinates (A : Set (C_c(ℝ, ℝ))) :
    coordinateTopology A = TopologicalSpace.induced
      (fun μ : LocalPositiveMeasure => fun f : {f : C_c(ℝ, ℝ) // f ∈ A} =>
        testIntegral f.1 μ) inferInstance := by
  letI : TopologicalSpace LocalPositiveMeasure := coordinateTopology A
  rw [induced_to_pi]
  apply le_antisymm
  · apply le_iInf
    intro f
    rw [← TopologicalSpace.generateFrom_setOfPred_isOpen (inferInstance : TopologicalSpace ℝ)]
    apply le_induced_generateFrom
    intro U hU
    unfold coordinateTopology
    exact TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨f.1, f.2, U, hU, rfl⟩
  · apply le_generateFrom
    intro s hs
    rcases hs with ⟨f, hf, U, hU, rfl⟩
    have hopen : IsOpen[TopologicalSpace.induced
        (fun μ : LocalPositiveMeasure => testIntegral f μ) inferInstance]
        {μ : LocalPositiveMeasure | testIntegral f μ ∈ U} := isOpen_induced hU
    exact hopen.mono (iInf_le (fun g : {f : C_c(ℝ, ℝ) // f ∈ A} =>
      TopologicalSpace.induced (fun μ : LocalPositiveMeasure => testIntegral g.1 μ)
        inferInstance) ⟨f, hf⟩)

theorem vagueTopology_le_coordinateTopology (A : Set (C_c(ℝ, ℝ))) :
    vagueTopology ≤ coordinateTopology A := by
  unfold coordinateTopology
  apply le_generateFrom
  intro s hs
  rcases hs with ⟨f, hf, U, hU, rfl⟩
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, U, hU, rfl⟩

lemma rationalTentValue_nonneg (a b c : ℚ) (x : ℝ) :
    0 ≤ rationalTentValue a b c x := by
  exact le_max_left _ _

lemma rationalTentValue_le_one (a b c : ℚ) (hab : a < b) (hbc : b < c) (x : ℝ) :
    rationalTentValue a b c x ≤ 1 := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hmin : min ((x - a) / (b - a)) ((c - x) / (c - b)) ≤ 1 := by
    rcases le_total x b with hxb | hbx
    · exact (min_le_left _ _).trans <|
        (div_le_one (sub_pos.mpr habR)).2 (by linarith)
    · exact (min_le_right _ _).trans <|
        (div_le_one (sub_pos.mpr hbcR)).2 (by linarith)
  calc
    max 0 (min ((x - a) / (b - a)) ((c - x) / (c - b))) ≤ max 0 1 :=
      max_le_max le_rfl hmin
    _ = 1 := by norm_num

lemma rationalTentValue_eq_left (a b c : ℚ) (hab : a < b) (hbc : b < c)
    {x : ℝ} (hax : (a : ℝ) ≤ x) (hxb : x ≤ b) :
    rationalTentValue a b c x = (x - a) / (b - a) := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hfirst0 : 0 ≤ (x - a) / (b - a) :=
    div_nonneg (sub_nonneg.mpr hax) (le_of_lt (sub_pos.mpr habR))
  have hfirst1 : (x - a) / (b - a) ≤ 1 :=
    (div_le_one (sub_pos.mpr habR)).2 (by linarith)
  have hsecond1 : 1 ≤ (c - x) / (c - b) :=
    (one_le_div (sub_pos.mpr hbcR)).2 (by linarith)
  simp [rationalTentValue, max_eq_right hfirst0,
    min_eq_left (hfirst1.trans hsecond1)]

lemma rationalTentValue_eq_right (a b c : ℚ) (hab : a < b) (hbc : b < c)
    {x : ℝ} (hbx : (b : ℝ) ≤ x) (hxc : x ≤ c) :
    rationalTentValue a b c x = (c - x) / (c - b) := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hfirst1 : 1 ≤ (x - a) / (b - a) :=
    (one_le_div (sub_pos.mpr habR)).2 (by linarith)
  have hsecond0 : 0 ≤ (c - x) / (c - b) :=
    div_nonneg (sub_nonneg.mpr hxc) (le_of_lt (sub_pos.mpr hbcR))
  have hsecond1 : (c - x) / (c - b) ≤ 1 :=
    (div_le_one (sub_pos.mpr hbcR)).2 (by linarith)
  simp [rationalTentValue, max_eq_right hsecond0,
    min_eq_right (hsecond1.trans hfirst1)]

lemma rationalTentValue_adjacent_sum_eq_one (a b c d : ℚ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) {x : ℝ}
    (hbx : (b : ℝ) ≤ x) (hxc : x ≤ c) :
    rationalTentValue a b c x + rationalTentValue b c d x = 1 := by
  rw [rationalTentValue_eq_right a b c hab hbc hbx hxc,
    rationalTentValue_eq_left b c d hbc hcd hbx hxc]
  have hden : (c : ℝ) - b ≠ 0 := by
    exact ne_of_gt (sub_pos.mpr (by exact_mod_cast hbc))
  field_simp
  <;> ring

lemma rationalTentValue_adjacent_weighted_eq (a b c d : ℚ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) {x : ℝ}
    (hbx : (b : ℝ) ≤ x) (hxc : x ≤ c) (u v : ℚ) :
    (u : ℝ) * rationalTentValue a b c x +
      (v : ℝ) * rationalTentValue b c d x =
        ((c - x) / (c - b)) * u + ((x - b) / (c - b)) * v := by
  rw [rationalTentValue_eq_right a b c hab hbc hbx hxc,
    rationalTentValue_eq_left b c d hbc hcd hbx hxc]
  ring

/-- A two-node affine interpolant preserves a uniform nodal error bound. -/
lemma abs_convexInterpolation_sub_le
    (α β u v fu fv fx δ ε : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hweights : α + β = 1)
    (hu : |u - fu| ≤ δ) (hv : |v - fv| ≤ δ)
    (hfu : |fu - fx| ≤ ε) (hfv : |fv - fx| ≤ ε) :
    |α * u + β * v - fx| ≤ δ + ε := by
  have hdecomp : α * u + β * v - fx =
      α * (u - fu) + α * (fu - fx) + β * (v - fv) + β * (fv - fx) := by
    calc
      α * u + β * v - fx = α * u + β * v - (α + β) * fx := by
        rw [hweights]
        ring
      _ = α * (u - fu) + α * (fu - fx) + β * (v - fv) + β * (fv - fx) := by ring
  rw [hdecomp]
  have htri :
      |α * (u - fu) + α * (fu - fx) + β * (v - fv) + β * (fv - fx)| ≤
        |α * (u - fu)| + |α * (fu - fx)| +
          |β * (v - fv)| + |β * (fv - fx)| := by
    calc
      _ ≤ |α * (u - fu) + α * (fu - fx) + β * (v - fv)| +
          |β * (fv - fx)| := abs_add_le _ _
      _ ≤ |α * (u - fu) + α * (fu - fx)| + |β * (v - fv)| +
          |β * (fv - fx)| := by gcongr; exact abs_add_le _ _
      _ ≤ |α * (u - fu)| + |α * (fu - fx)| + |β * (v - fv)| +
          |β * (fv - fx)| := by gcongr; exact abs_add_le _ _
  have hu' : |α * (u - fu)| ≤ α * δ := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left hu hα
  have hv' : |β * (v - fv)| ≤ β * δ := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hv hβ
  have hfu' : |α * (fu - fx)| ≤ α * ε := by
    rw [abs_mul, abs_of_nonneg hα]
    exact mul_le_mul_of_nonneg_left hfu hα
  have hfv' : |β * (fv - fx)| ≤ β * ε := by
    rw [abs_mul, abs_of_nonneg hβ]
    exact mul_le_mul_of_nonneg_left hfv hβ
  calc
    |α * (u - fu) + α * (fu - fx) + β * (v - fv) + β * (fv - fx)| ≤
        α * δ + α * ε + β * δ + β * ε := by nlinarith [htri, hu', hv', hfu', hfv']
    _ = δ + ε := by calc
      α * δ + α * ε + β * δ + β * ε = (α + β) * (δ + ε) := by ring
      _ = δ + ε := by rw [hweights, one_mul]

lemma abs_adjacentTent_interpolant_error (a b c d : ℚ)
    (hab : a < b) (hbc : b < c) (hcd : c < d) {x : ℝ}
    (hbx : (b : ℝ) ≤ x) (hxc : x ≤ c) (u v : ℚ) (f : ℝ → ℝ)
    (δ ε : ℝ) (hu : |(u : ℝ) - f b| ≤ δ) (hv : |(v : ℝ) - f c| ≤ δ)
    (hfb : |f b - f x| ≤ ε) (hfc : |f c - f x| ≤ ε) :
    |(u : ℝ) * rationalTentValue a b c x +
      (v : ℝ) * rationalTentValue b c d x - f x| ≤ δ + ε := by
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  let α : ℝ := ((c : ℝ) - x) / ((c : ℝ) - b)
  let β : ℝ := (x - (b : ℝ)) / ((c : ℝ) - b)
  have hα : 0 ≤ α := by
    dsimp [α]
    exact div_nonneg (sub_nonneg.mpr hxc) (le_of_lt (sub_pos.mpr hbcR))
  have hβ : 0 ≤ β := by
    dsimp [β]
    exact div_nonneg (sub_nonneg.mpr hbx) (le_of_lt (sub_pos.mpr hbcR))
  have hweights : α + β = 1 := by
    dsimp [α, β]
    have hden : (c : ℝ) - b ≠ 0 := ne_of_gt (sub_pos.mpr hbcR)
    field_simp
    <;> ring
  have hbound := abs_convexInterpolation_sub_le α β (u : ℝ) (v : ℝ)
    (f b) (f c) (f x) δ ε hα hβ hweights hu hv hfb hfc
  have hvalue := rationalTentValue_adjacent_weighted_eq a b c d
    hab hbc hcd hbx hxc u v
  calc
    |(u : ℝ) * rationalTentValue a b c x +
        (v : ℝ) * rationalTentValue b c d x - f x| =
      |α * (u : ℝ) + β * (v : ℝ) - f x| := by
        rw [hvalue]
    _ ≤ δ + ε := hbound

def rationalGridPoint (N : ℕ) (i : ℤ) : ℚ := (i : ℚ) / (N : ℚ)

lemma rationalGridPoint_strictMono {N : ℕ} (hN : 0 < N) {i j : ℤ} (hij : i < j) :
    rationalGridPoint N i < rationalGridPoint N j := by
  unfold rationalGridPoint
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) hNq

lemma rationalGridPoint_cast (N : ℕ) (i : ℤ) :
    (rationalGridPoint N i : ℝ) = (i : ℝ) / (N : ℝ) := by
  simp [rationalGridPoint]

lemma rationalGridPoint_succ_cast (N : ℕ) (i : ℤ) :
    (rationalGridPoint N (i + 1) : ℝ) =
      (rationalGridPoint N i : ℝ) + 1 / (N : ℝ) := by
  rw [rationalGridPoint_cast, rationalGridPoint_cast]
  push_cast
  ring

lemma rationalGridPoint_pred_cast (N : ℕ) (i : ℤ) :
    (rationalGridPoint N (i - 1) : ℝ) =
      (rationalGridPoint N i : ℝ) - 1 / (N : ℝ) := by
  rw [rationalGridPoint_cast, rationalGridPoint_cast]
  push_cast
  ring

theorem exists_rationalGrid_cell_in_interval (N : ℕ) (hN : 0 < N) (L : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (-(L : ℝ)) (L : ℝ)) :
    ∃ j : ℤ,
      (rationalGridPoint N j : ℝ) ≤ x ∧
      x ≤ rationalGridPoint N (j + 1) ∧
      j ∈ Finset.Icc (-(((L + 2) * N : ℕ) : ℤ)) (((L + 2) * N : ℕ) : ℤ) ∧
      j + 1 ∈ Finset.Icc (-(((L + 2) * N : ℕ) : ℤ)) (((L + 2) * N : ℕ) : ℤ) := by
  let B : ℕ := (L + 2) * N
  let j : ℤ := ⌊(N : ℝ) * x⌋
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hN)
  have hBcast : (B : ℝ) = ((L : ℝ) + 2) * (N : ℝ) := by
    dsimp [B]
    push_cast
    ring
  have hscaledLower : -(B : ℝ) ≤ (N : ℝ) * x := by
    have hmul := mul_le_mul_of_nonneg_left hx.1 (le_of_lt hNreal)
    rw [hBcast]
    nlinarith
  have hscaledUpper : (N : ℝ) * x + 1 ≤ (B : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hx.2 (le_of_lt hNreal)
    rw [hBcast]
    nlinarith
  have hjfloor : (j : ℝ) ≤ (N : ℝ) * x := by
    dsimp [j]
    exact Int.floor_le _
  have hfloorlt : (N : ℝ) * x < (j : ℝ) + 1 := by
    dsimp [j]
    exact Int.lt_floor_add_one _
  have hcellLeft : (rationalGridPoint N j : ℝ) ≤ x := by
    rw [rationalGridPoint_cast]
    apply (div_le_iff₀ hNreal).2
    nlinarith
  have hcellRight : x ≤ rationalGridPoint N (j + 1) := by
    rw [rationalGridPoint_cast]
    apply (le_div_iff₀ hNreal).2
    calc
      x * (N : ℝ) = (N : ℝ) * x := by ring
      _ ≤ (j : ℝ) + 1 := hfloorlt.le
      _ = ((j + 1 : ℤ) : ℝ) := by simp
  have hjLower : -(B : ℤ) ≤ j := by
    rw [Int.le_floor]
    exact_mod_cast hscaledLower
  have hj1Upper : j + 1 ≤ (B : ℤ) := by
    have hreal : (j : ℝ) + 1 ≤ (B : ℝ) := by nlinarith [hjfloor, hscaledUpper]
    exact_mod_cast hreal
  have hjUpper : j ≤ (B : ℤ) := by omega
  have hj1Lower : -(B : ℤ) ≤ j + 1 := by omega
  refine ⟨j, hcellLeft, hcellRight, ?_, ?_⟩
  · exact Finset.mem_Icc.mpr ⟨hjLower, hjUpper⟩
  · exact Finset.mem_Icc.mpr ⟨hj1Lower, hj1Upper⟩

theorem exists_nat_interval_containing_tsupport (f : C_c(ℝ, ℝ)) :
    ∃ m : ℕ, tsupport f ⊆ Set.Icc (-(m : ℝ)) (m : ℝ) := by
  have hcompact : IsCompact (tsupport f) := f.hasCompactSupport
  have hbounded : BddAbove (abs '' tsupport f) :=
    hcompact.bddAbove_image continuous_abs.continuousOn
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨m, hm⟩ := exists_nat_gt (max C 1)
  refine ⟨m, ?_⟩
  intro x hx
  have hax : |x| ≤ C := hC ⟨x, hx, rfl⟩
  have hmC : C ≤ (m : ℝ) := le_of_lt (le_max_left C 1 |>.trans_lt hm)
  have hxm : |x| ≤ (m : ℝ) := hax.trans hmC
  exact abs_le.mp hxm

lemma compactlySupported_eq_zero_of_not_mem_tsupport (f : C_c(ℝ, ℝ))
    {x : ℝ} (hx : x ∉ tsupport f) : f x = 0 := by
  by_contra hfx
  have hs : x ∈ Function.support (f : ℝ → ℝ) := by
    change f x ≠ 0
    exact hfx
  exact hx (subset_closure hs)

noncomputable def rationalApproxTo (δ y : ℝ) (hδ : 0 < δ) : ℚ :=
  Classical.choose (exists_rat_btwn (show y - δ < y + δ by linarith))

lemma rationalApproxTo_spec (δ y : ℝ) (hδ : 0 < δ) :
    |(rationalApproxTo δ y hδ : ℝ) - y| < δ := by
  dsimp [rationalApproxTo]
  have hq := Classical.choose_spec
    (exists_rat_btwn (show y - δ < y + δ by linarith))
  rw [abs_lt]
  constructor <;> linarith

noncomputable def rationalGridTent (N : ℕ) (hN : 0 < N) (i : ℤ) : C_c(ℝ, ℝ) :=
  rationalTent (rationalGridPoint N (i - 1)) (rationalGridPoint N i)
    (rationalGridPoint N (i + 1))
    (rationalGridPoint_strictMono hN (by omega))
    (rationalGridPoint_strictMono hN (by omega))

/-- Evaluation of a grid tent is the underlying rational tent formula. -/
lemma rationalGridTent_apply_eq_value (N : ℕ) (hN : 0 < N) (i : ℤ) (x : ℝ) :
    (rationalGridTent N hN i : ℝ → ℝ) x =
      rationalTentValue (rationalGridPoint N (i - 1)) (rationalGridPoint N i)
        (rationalGridPoint N (i + 1)) x := by
  rfl

/-- The right-hand tent of a cell has its three nodes in normalized adjacent-index form. -/
lemma rationalGridTent_succ_apply_eq_value (N : ℕ) (hN : 0 < N) (j : ℤ) (x : ℝ) :
    (rationalGridTent N hN (j + 1) : ℝ → ℝ) x =
      rationalTentValue (rationalGridPoint N j) (rationalGridPoint N (j + 1))
        (rationalGridPoint N (j + 2)) x := by
  rw [rationalGridTent_apply_eq_value]
  rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega]

theorem rationalGridTent_mem_rationalPLTestSpace
    (N : ℕ) (hN : 0 < N) (i : ℤ) :
    rationalGridTent N hN i ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) := by
  change rationalGridTent N hN i ∈ Submodule.span ℚ _
  apply Submodule.subset_span
  exact ⟨rationalGridPoint N (i - 1), rationalGridPoint N i,
    rationalGridPoint N (i + 1),
    rationalGridPoint_strictMono hN (by omega),
    rationalGridPoint_strictMono hN (by omega), rfl⟩

noncomputable def rationalGridSpline (N : ℕ) (hN : 0 < N)
    (S : Finset ℤ) (q : ℤ → ℚ) : C_c(ℝ, ℝ) :=
  ∑ i ∈ S, (q i) • rationalGridTent N hN i

theorem rationalGridSpline_mem_rationalPLTestSpace
    (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (q : ℤ → ℚ) :
    rationalGridSpline N hN S q ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) := by
  classical
  unfold rationalGridSpline
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (rationalGridTent_mem_rationalPLTestSpace N hN i)

lemma sum_eq_two_of_eq_zero_outside (S : Finset ℤ) (f : ℤ → ℝ) (j : ℤ)
    (hj : j ∈ S) (hj1 : j + 1 ∈ S)
    (hzero : ∀ i ∈ S, i ≠ j → i ≠ j + 1 → f i = 0) :
    ∑ i ∈ S, f i = f j + f (j + 1) := by
  classical
  have hnext : j + 1 ∈ S.erase j :=
    Finset.mem_erase.mpr ⟨by omega, hj1⟩
  rw [← Finset.add_sum_erase S f hj]
  rw [← Finset.add_sum_erase (S.erase j) f hnext]
  have hrest : ∑ i ∈ (S.erase j).erase (j + 1), f i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rcases Finset.mem_erase.mp hi with ⟨hine1, hi⟩
    rcases Finset.mem_erase.mp hi with ⟨hine0, hiS⟩
    exact hzero i hiS hine0 hine1
  simp [hrest, add_comm, add_left_comm, add_assoc]

lemma rationalGridPoint_mono {N : ℕ} (hN : 0 < N) {i j : ℤ} (hij : i ≤ j) :
    rationalGridPoint N i ≤ rationalGridPoint N j := by
  unfold rationalGridPoint
  have hNq : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNq.le

lemma rationalTentValue_eq_zero_of_le_left (a b c : ℚ) (hab : a < b) (hbc : b < c)
    {x : ℝ} (hx : x ≤ a) : rationalTentValue a b c x = 0 := by
  have habR : (a : ℝ) < b := by exact_mod_cast hab
  have hfirst : (x - a) / (b - a) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt (sub_pos.mpr habR))
  have hmin : min ((x - a) / (b - a)) ((c - x) / (c - b)) ≤ 0 :=
    (min_le_left _ _).trans hfirst
  simp [rationalTentValue, max_eq_left hmin]

lemma rationalTentValue_eq_zero_of_right_le (a b c : ℚ) (hab : a < b) (hbc : b < c)
    {x : ℝ} (hx : c ≤ x) : rationalTentValue a b c x = 0 := by
  have hbcR : (b : ℝ) < c := by exact_mod_cast hbc
  have hsecond : (c - x) / (c - b) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_of_lt (sub_pos.mpr hbcR))
  have hmin : min ((x - a) / (b - a)) ((c - x) / (c - b)) ≤ 0 :=
    (min_le_right _ _).trans hsecond
  simp [rationalTentValue, max_eq_left hmin]

lemma rationalGridTent_eq_zero_of_center_mem_interval
    (N : ℕ) (hN : 0 < N) (m : ℕ) (i : ℤ) (x : ℝ)
    (hi : (rationalGridPoint N i : ℝ) ∈ Set.Icc (-(m : ℝ)) (m : ℝ))
    (hx : x ∉ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)) :
    (rationalGridTent N hN i : ℝ → ℝ) x = 0 := by
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.succ_le_iff.mpr hN)
  have hstep : 1 / (N : ℝ) ≤ 1 := (div_le_one hNreal).2 hN1
  have hleftBound : -(m : ℝ) - 1 ≤ (rationalGridPoint N (i - 1) : ℝ) := by
    rw [rationalGridPoint_pred_cast]
    linarith [hi.1]
  have hrightBound : (rationalGridPoint N (i + 1) : ℝ) ≤ (m : ℝ) + 1 := by
    rw [rationalGridPoint_succ_cast]
    linarith [hi.2]
  have hxout : x < -(m : ℝ) - 1 ∨ (m : ℝ) + 1 < x := by
    by_contra h
    push_neg at h
    exact hx ⟨h.1, h.2⟩
  rw [rationalGridTent_apply_eq_value]
  rcases hxout with hxleft | hxright
  · apply rationalTentValue_eq_zero_of_le_left _ _ _
      (rationalGridPoint_strictMono hN (by omega))
      (rationalGridPoint_strictMono hN (by omega))
    exact (le_of_lt hxleft).trans hleftBound
  · apply rationalTentValue_eq_zero_of_right_le _ _ _
      (rationalGridPoint_strictMono hN (by omega))
      (rationalGridPoint_strictMono hN (by omega))
    exact hrightBound.trans (le_of_lt hxright)

theorem rationalGridSpline_apply_on_cell
    (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (q : ℤ → ℚ) (j : ℤ) (x : ℝ)
    (hj : j ∈ S) (hj1 : j + 1 ∈ S)
    (hx : (rationalGridPoint N j : ℝ) ≤ x ∧
      x ≤ rationalGridPoint N (j + 1)) :
    (rationalGridSpline N hN S q : ℝ → ℝ) x =
      (q j : ℝ) * (rationalGridTent N hN j : ℝ → ℝ) x +
        (q (j + 1) : ℝ) * (rationalGridTent N hN (j + 1) : ℝ → ℝ) x := by
  classical
  simp only [rationalGridSpline, CompactlySupportedContinuousMap.sum_apply,
    CompactlySupportedContinuousMap.smul_apply]
  apply sum_eq_two_of_eq_zero_outside S
    (fun i => (q i : ℝ) * (rationalGridTent N hN i : ℝ → ℝ) x) j hj hj1
  intro i hiS hneq hneq1
  by_cases hil : i < j
  · have hri : rationalGridPoint N (i + 1) ≤ rationalGridPoint N j :=
      rationalGridPoint_mono hN (by omega)
    have hriR : (rationalGridPoint N (i + 1) : ℝ) ≤ rationalGridPoint N j := by
      exact_mod_cast hri
    have hright : (rationalGridPoint N (i + 1) : ℝ) ≤ x := hriR.trans hx.1
    have hz : (rationalGridTent N hN i : ℝ → ℝ) x = 0 := by
      change rationalTentValue (rationalGridPoint N (i - 1))
        (rationalGridPoint N i) (rationalGridPoint N (i + 1)) x = 0
      exact rationalTentValue_eq_zero_of_right_le _ _ _
        (rationalGridPoint_strictMono hN (by omega))
        (rationalGridPoint_strictMono hN (by omega)) hright
    simp [hz]
  · have hji : j + 1 < i := by omega
    have hli : rationalGridPoint N (j + 1) ≤ rationalGridPoint N (i - 1) :=
      rationalGridPoint_mono hN (by omega)
    have hliR : (rationalGridPoint N (j + 1) : ℝ) ≤ rationalGridPoint N (i - 1) := by
      exact_mod_cast hli
    have hleft : x ≤ (rationalGridPoint N (i - 1) : ℝ) := hx.2.trans hliR
    have hz : (rationalGridTent N hN i : ℝ → ℝ) x = 0 := by
      change rationalTentValue (rationalGridPoint N (i - 1))
        (rationalGridPoint N i) (rationalGridPoint N (i + 1)) x = 0
      exact rationalTentValue_eq_zero_of_le_left _ _ _
        (rationalGridPoint_strictMono hN (by omega))
        (rationalGridPoint_strictMono hN (by omega)) hleft
    simp [hz]

/-- On a grid cell, the finite grid spline has the expected convex interpolation error. -/
theorem abs_rationalGridSpline_sub_le_on_cell
    (N : ℕ) (hN : 0 < N) (S : Finset ℤ) (q : ℤ → ℚ) (j : ℤ) (x : ℝ)
    (hj : j ∈ S) (hj1 : j + 1 ∈ S)
    (hx : (rationalGridPoint N j : ℝ) ≤ x ∧
      x ≤ rationalGridPoint N (j + 1))
    (f : ℝ → ℝ) (δ ε : ℝ)
    (hqj : |(q j : ℝ) - f (rationalGridPoint N j)| ≤ δ)
    (hqj1 : |(q (j + 1) : ℝ) - f (rationalGridPoint N (j + 1))| ≤ δ)
    (hfj : |f (rationalGridPoint N j) - f x| ≤ ε)
    (hfj1 : |f (rationalGridPoint N (j + 1)) - f x| ≤ ε) :
    |(rationalGridSpline N hN S q : ℝ → ℝ) x - f x| ≤ δ + ε := by
  have hcell := rationalGridSpline_apply_on_cell N hN S q j x hj hj1 hx
  rw [rationalGridTent_apply_eq_value, rationalGridTent_succ_apply_eq_value] at hcell
  have happrox := abs_adjacentTent_interpolant_error
    (rationalGridPoint N (j - 1)) (rationalGridPoint N j)
    (rationalGridPoint N (j + 1)) (rationalGridPoint N (j + 2))
    (rationalGridPoint_strictMono hN (by omega))
    (rationalGridPoint_strictMono hN (by omega))
    (rationalGridPoint_strictMono hN (by omega))
    (by exact_mod_cast hx.1) (by exact_mod_cast hx.2)
    (q j) (q (j + 1)) f δ ε hqj hqj1 hfj hfj1
  rw [hcell]
  exact happrox

/-- Rational grid splines approximate a compactly supported continuous function on one fixed
compact interval, with all approximants in the rational tent span. -/
theorem exists_rationalPL_uniform_approx_on_tsupport
    (f : C_c(ℝ, ℝ)) (m : ℕ)
    (hm : tsupport f ⊆ Set.Icc (-(m : ℝ)) (m : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(ℝ, ℝ),
      g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x ∉ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1), g x = 0) ∧
      ∀ x : ℝ, |f x - g x| ≤ ε := by
  let η : ℝ := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hfUC : UniformContinuous (f : ℝ → ℝ) :=
    CompactlySupportedContinuousMapClass.uniformContinuous f
  obtain ⟨ρ, hρ, hmod⟩ := Metric.uniformContinuous_iff.mp hfUC η hη
  obtain ⟨N, hNlarge⟩ := exists_nat_gt (1 / ρ)
  have hNreal : (0 : ℝ) < (N : ℝ) := by
    have hrecip : (0 : ℝ) < 1 / ρ := by positivity
    exact hrecip.trans hNlarge
  have hN : 0 < N := by exact_mod_cast hNreal
  have hmesh : 1 / (N : ℝ) < ρ := by
    have hprod : 1 < (N : ℝ) * ρ := (div_lt_iff₀ hρ).mp hNlarge
    apply (div_lt_iff₀ hNreal).2
    nlinarith [hprod]
  let R : ℕ := (m + 1 + 2) * N
  let S : Finset ℤ := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let q : ℤ → ℚ := fun i =>
    if h : (rationalGridPoint N i : ℝ) ∈ Set.Icc (-(m : ℝ)) (m : ℝ) then
      rationalApproxTo η (f (rationalGridPoint N i)) hη else 0
  let g : C_c(ℝ, ℝ) := rationalGridSpline N hN S q
  have hqcenter : ∀ i : ℤ, q i ≠ 0 →
      (rationalGridPoint N i : ℝ) ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := by
    intro i hqi
    by_contra hcenter
    have hzero : q i = 0 := by
      dsimp [q]
      rw [if_neg hcenter]
    exact hqi hzero
  have hgmem : g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) := by
    dsimp [g]
    exact rationalGridSpline_mem_rationalPLTestSpace N hN S q
  have hgzero : ∀ x ∉ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1), g x = 0 := by
    intro x hx
    dsimp [g, rationalGridSpline]
    simp only [CompactlySupportedContinuousMap.sum_apply,
      CompactlySupportedContinuousMap.smul_apply]
    apply Finset.sum_eq_zero
    intro i hi
    by_cases hqi : q i = 0
    · simp [hqi]
    · have htent := rationalGridTent_eq_zero_of_center_mem_interval N hN m i x
        (hqcenter i hqi) hx
      simp [htent]
  have hqbound : ∀ i : ℤ,
      |(q i : ℝ) - f (rationalGridPoint N i)| ≤ η := by
    intro i
    by_cases hcenter : (rationalGridPoint N i : ℝ) ∈
        Set.Icc (-(m : ℝ)) (m : ℝ)
    · have happrox := rationalApproxTo_spec η
        (f (rationalGridPoint N i)) hη
      dsimp [q]
      rw [if_pos hcenter]
      exact happrox.le
    · have hnot : ((rationalGridPoint N i : ℚ) : ℝ) ∉ tsupport f := by
        intro hts
        exact hcenter (hm hts)
      have hfzero := compactlySupported_eq_zero_of_not_mem_tsupport f hnot
      dsimp [q]
      rw [if_neg hcenter]
      rw [hfzero]
      simpa using hη.le
  have happrox : ∀ x : ℝ, |f x - g x| ≤ ε := by
    intro x
    let K : Set ℝ := Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)
    by_cases hx : x ∈ K
    · have hxK : -(m : ℝ) - 1 ≤ x ∧ x ≤ (m : ℝ) + 1 := by
        simpa [K] using hx
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
      have hxWide : x ∈ Set.Icc (-((m + 1 : ℕ) : ℝ)) ((m + 1 : ℕ) : ℝ) := by
        rw [Set.mem_Icc]
        constructor
        · rw [hcast]
          linarith [hxK.1]
        · rw [hcast]
          exact hxK.2
      obtain ⟨j, hleft, hright, hj, hj1⟩ :=
        exists_rationalGrid_cell_in_interval N hN (m + 1) x hxWide
      have hjS : j ∈ S := by simpa [S, R, Nat.add_assoc] using hj
      have hj1S : j + 1 ∈ S := by simpa [S, R, Nat.add_assoc] using hj1
      have hwidth : (rationalGridPoint N (j + 1) : ℝ) -
          (rationalGridPoint N j : ℝ) = 1 / (N : ℝ) := by
        rw [rationalGridPoint_succ_cast]
        ring
      have hmesh_nonneg : 0 ≤ 1 / (N : ℝ) := by positivity
      have hleftErr : |(rationalGridPoint N j : ℝ) - x| ≤ 1 / (N : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [hleft, hright, hwidth]
      have hrightErr : |(rationalGridPoint N (j + 1) : ℝ) - x| ≤
          1 / (N : ℝ) := by
        rw [abs_le]
        constructor <;> nlinarith [hleft, hright, hwidth]
      have hdistLeft : dist (rationalGridPoint N j : ℝ) x < ρ := by
        simpa only [Real.dist_eq] using lt_of_le_of_lt hleftErr hmesh
      have hdistRight : dist (rationalGridPoint N (j + 1) : ℝ) x < ρ := by
        simpa only [Real.dist_eq] using lt_of_le_of_lt hrightErr hmesh
      have hmodLeft := hmod hdistLeft
      have hmodRight := hmod hdistRight
      have hmodLeft' : |f (rationalGridPoint N j) - f x| < η := by
        simpa only [Real.dist_eq] using hmodLeft
      have hmodRight' : |f (rationalGridPoint N (j + 1)) - f x| < η := by
        simpa only [Real.dist_eq] using hmodRight
      have hfleft : |f (rationalGridPoint N j) - f x| ≤ η := by
        exact hmodLeft'.le
      have hfright : |f (rationalGridPoint N (j + 1)) - f x| ≤ η := by
        exact hmodRight'.le
      have hcell := abs_rationalGridSpline_sub_le_on_cell N hN S q j x
        hjS hj1S ⟨hleft, hright⟩ (f : ℝ → ℝ) η η
        (hqbound j) (hqbound (j + 1)) hfleft hfright
      change |(rationalGridSpline N hN S q : ℝ → ℝ) x - f x| ≤ η + η at hcell
      change |f x - (rationalGridSpline N hN S q : ℝ → ℝ) x| ≤ ε
      calc
        |f x - (rationalGridSpline N hN S q : ℝ → ℝ) x| =
            |(rationalGridSpline N hN S q : ℝ → ℝ) x - f x| := by
              rw [abs_sub_comm]
        _ ≤ η + η := hcell
        _ ≤ ε := by dsimp [η]; linarith
    · have hfzero : f x = 0 := by
        have hKSupport : tsupport f ⊆ K := by
          intro y hy
          have hyM := hm hy
          change -(m : ℝ) - 1 ≤ y ∧ y ≤ (m : ℝ) + 1
          exact ⟨by linarith [hyM.1], by linarith [hyM.2]⟩
        apply compactlySupported_eq_zero_of_not_mem_tsupport f
        intro hts
        exact hx (hKSupport hts)
      have hxK : x ∉ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1) := by
        simpa [K] using hx
      have hg0 := hgzero x hxK
      simpa [hfzero, hg0] using hε.le
  exact ⟨g, hgmem, hgzero, happrox⟩

lemma rationalTent_nonneg (a b c : ℚ) (hab : a < b) (hbc : b < c) (x : ℝ) :
    0 ≤ (rationalTent a b c hab hbc : ℝ → ℝ) x := by
  change 0 ≤ rationalTentValue a b c x
  exact rationalTentValue_nonneg _ _ _ _

lemma rationalTent_le_one (a b c : ℚ) (hab : a < b) (hbc : b < c) (x : ℝ) :
    (rationalTent a b c hab hbc : ℝ → ℝ) x ≤ 1 := by
  change rationalTentValue a b c x ≤ 1
  exact rationalTentValue_le_one _ _ _ hab hbc _

theorem exists_rationalPL_cutoff (m : ℕ) (hm : 1 ≤ m) :
    ∃ ψ : C_c(ℝ, ℝ),
      ψ ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x ∈ Set.Icc (-(m : ℝ)) (m : ℝ), ψ x = 1) ∧
      (∀ x : ℝ, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
      tsupport ψ ⊆ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1) := by
  have hmQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hm)
  have hla : -(m : ℚ) - 1 < -(m : ℚ) := by linarith
  have hlb : -(m : ℚ) < (m : ℚ) := by linarith
  have hra : -(m : ℚ) < (m : ℚ) := by linarith
  have hrb : (m : ℚ) < (m : ℚ) + 1 := by linarith
  let left : C_c(ℝ, ℝ) :=
    rationalTent (-(m : ℚ) - 1) (-(m : ℚ)) (m : ℚ) hla hlb
  let right : C_c(ℝ, ℝ) :=
    rationalTent (-(m : ℚ)) (m : ℚ) ((m : ℚ) + 1) hra hrb
  let ψ : C_c(ℝ, ℝ) := left + right
  have hmCast : ((m : ℚ) : ℝ) = (m : ℝ) := by norm_num
  have hminusCast : ((-(m : ℚ) : ℚ) : ℝ) = -(m : ℝ) := by simp [hmCast]
  have hleftCast : ((-(m : ℚ) - 1 : ℚ) : ℝ) = -(m : ℝ) - 1 := by
    simp [hmCast]
  have hrightCast : (((m : ℚ) + 1 : ℚ) : ℝ) = (m : ℝ) + 1 := by
    simp [hmCast]
  have hleft_mem : left ∈ rationalPLTestSpace := by
    change left ∈ Submodule.span ℚ _
    apply Submodule.subset_span
    exact ⟨-(m : ℚ) - 1, -(m : ℚ), (m : ℚ), hla, hlb, rfl⟩
  have hright_mem : right ∈ rationalPLTestSpace := by
    change right ∈ Submodule.span ℚ _
    apply Submodule.subset_span
    exact ⟨-(m : ℚ), (m : ℚ), (m : ℚ) + 1, hra, hrb, rfl⟩
  have hmem : ψ ∈ rationalPLTestSpace := by
    dsimp [ψ]
    exact rationalPLTestSpace.add_mem hleft_mem hright_mem
  have hplateau : ∀ x ∈ Set.Icc (-(m : ℝ)) (m : ℝ), ψ x = 1 := by
    intro x hx
    have hmx : ((-(m : ℚ) : ℚ) : ℝ) ≤ x := by
      rw [hminusCast]
      exact hx.1
    have hxm : x ≤ ((m : ℚ) : ℝ) := by rw [hmCast]; exact hx.2
    have hleftval : (left : ℝ → ℝ) x = ((m : ℝ) - x) / (2 * (m : ℝ)) := by
      change rationalTentValue _ _ _ x = _
      rw [rationalTentValue_eq_right _ _ _ hla hlb hmx hxm]
      rw [hmCast, hminusCast]
      field_simp
      <;> ring
    have hrightval : (right : ℝ → ℝ) x = (x + (m : ℝ)) / (2 * (m : ℝ)) := by
      change rationalTentValue _ _ _ x = _
      rw [rationalTentValue_eq_left _ _ _ hra hrb hmx hxm]
      rw [hminusCast, hmCast]
      field_simp
      <;> ring
    change (left : ℝ → ℝ) x + (right : ℝ → ℝ) x = 1
    rw [hleftval, hrightval]
    field_simp
    <;> ring
  have hnonneg : ∀ x : ℝ, 0 ≤ ψ x := by
    intro x
    change 0 ≤ (left : ℝ → ℝ) x + (right : ℝ → ℝ) x
    exact add_nonneg
      (rationalTent_nonneg _ _ _ hla hlb x)
      (rationalTent_nonneg _ _ _ hra hrb x)
  have hleone : ∀ x : ℝ, ψ x ≤ 1 := by
    intro x
    by_cases hleft : x ≤ -(m : ℝ)
    · have hrightzero : (right : ℝ → ℝ) x = 0 := by
        change rationalTentValue _ _ _ x = 0
        apply rationalTentValue_eq_zero_of_le_left _ _ _ hra hrb
        simpa [hminusCast] using hleft
      change (left : ℝ → ℝ) x + (right : ℝ → ℝ) x ≤ 1
      rw [hrightzero, add_zero]
      exact rationalTent_le_one _ _ _ hla hlb x
    · by_cases hmid : x ≤ (m : ℝ)
      · have hx : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ) :=
          ⟨le_of_not_ge hleft, hmid⟩
        rw [hplateau x hx]
      · have hleftzero : (left : ℝ → ℝ) x = 0 := by
          change rationalTentValue _ _ _ x = 0
          apply rationalTentValue_eq_zero_of_right_le _ _ _ hla hlb
          rw [hmCast]
          exact le_of_lt (lt_of_not_ge hmid)
        change (left : ℝ → ℝ) x + (right : ℝ → ℝ) x ≤ 1
        rw [hleftzero, zero_add]
        exact rationalTent_le_one _ _ _ hra hrb x
  have hsupp : Function.support (ψ : ℝ → ℝ) ⊆
      Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1) := by
    apply Function.support_subset_iff'.mpr
    intro x hx
    have hxout : x < -(m : ℝ) - 1 ∨ (m : ℝ) + 1 < x := by
      by_cases h₁ : x < -(m : ℝ) - 1
      · exact Or.inl h₁
      · by_cases h₂ : (m : ℝ) + 1 < x
        · exact Or.inr h₂
        · exact False.elim (hx ⟨le_of_not_gt h₁, le_of_not_gt h₂⟩)
    rcases hxout with hleft | hright
    · have hzleft : (left : ℝ → ℝ) x = 0 := by
        change rationalTentValue _ _ _ x = 0
        apply rationalTentValue_eq_zero_of_le_left _ _ _ hla hlb
        rw [hleftCast]
        exact le_of_lt hleft
      have hzright : (right : ℝ → ℝ) x = 0 := by
        change rationalTentValue _ _ _ x = 0
        apply rationalTentValue_eq_zero_of_le_left _ _ _ hra hrb
        rw [hminusCast]
        linarith
      change (left : ℝ → ℝ) x + (right : ℝ → ℝ) x = 0
      rw [hzleft, hzright, add_zero]
    · have hzleft : (left : ℝ → ℝ) x = 0 := by
        change rationalTentValue _ _ _ x = 0
        apply rationalTentValue_eq_zero_of_right_le _ _ _ hla hlb
        rw [hmCast]
        linarith
      have hzright : (right : ℝ → ℝ) x = 0 := by
        change rationalTentValue _ _ _ x = 0
        apply rationalTentValue_eq_zero_of_right_le _ _ _ hra hrb
        rw [hrightCast]
        exact le_of_lt hright
      change (left : ℝ → ℝ) x + (right : ℝ → ℝ) x = 0
      rw [hzleft, hzright, add_zero]
  have htsupp : tsupport ψ ⊆ Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1) := by
    change closure (Function.support (ψ : ℝ → ℝ)) ⊆ _
    exact closure_minimal hsupp isClosed_Icc
  exact ⟨ψ, hmem, hplateau, fun x => ⟨hnonneg x, hleone x⟩, htsupp⟩

theorem exists_rationalPL_cutoff_on_compact {K : Set ℝ} (hK : IsCompact K) :
    ∃ χ : C_c(ℝ, ℝ), χ ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ ∀ x ∈ K, χ x = 1 := by
  have hbounded : BddAbove (abs '' K) := hK.bddAbove_image continuous_abs.continuousOn
  obtain ⟨C, hC⟩ := hbounded
  obtain ⟨m, hmC⟩ := exists_nat_gt (max C 1)
  have hm : 1 ≤ m := by
    exact_mod_cast (le_of_lt (lt_of_le_of_lt (le_max_right C 1) hmC))
  obtain ⟨χ, hχ, hplateau, hrange, _⟩ := exists_rationalPL_cutoff m hm
  refine ⟨χ, hχ, hrange, ?_⟩
  intro x hx
  have habs : |x| ≤ C := hC ⟨x, hx, rfl⟩
  have hCm : C ≤ (m : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left C 1) hmC)
  have habsm : |x| ≤ (m : ℝ) := habs.trans hCm
  have hxIcc : x ∈ Set.Icc (-(m : ℝ)) (m : ℝ) := abs_le.mp habsm
  exact hplateau x hxIcc

theorem localPositiveMeasure_measure_le_testIntegral
    (μ : LocalPositiveMeasure) {K : Set ℝ} (hK : IsCompact K)
    (f : C_c(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) (hfK : ∀ x ∈ K, f x = 1) :
    μ.1 K ≤ ENNReal.ofReal (testIntegral f μ) := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  let L : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    CompactlySupportedContinuousMap.integralPositiveLinearMap μ.1
  have hrepr : RealRMK.rieszMeasure L = μ.1 := by
    simpa [L] using
      (RealRMK.rieszMeasure_integralPositiveLinearMap (μ := μ.1))
  have hbound : RealRMK.rieszMeasure L K ≤ ENNReal.ofReal (L f) :=
    RealRMK.rieszMeasure_le_of_eq_one L hf hK hfK
  rw [hrepr] at hbound
  simpa [L, testIntegral] using hbound

theorem localPositiveMeasure_realMass_le_testIntegral
    (μ : LocalPositiveMeasure) {K : Set ℝ} (hK : IsCompact K)
    (f : C_c(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) (hfK : ∀ x ∈ K, f x = 1) :
    μ.1.real K ≤ testIntegral f μ := by
  have hbound := localPositiveMeasure_measure_le_testIntegral μ hK f hf hfK
  have hnonneg : 0 ≤ testIntegral f μ := by
    exact integral_nonneg hf
  rw [measureReal_def]
  calc
    (μ.1 K).toReal ≤ (ENNReal.ofReal (testIntegral f μ)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    _ = testIntegral f μ := ENNReal.toReal_ofReal hnonneg

theorem abs_testIntegral_sub_le_of_compact_bound
    (μ : LocalPositiveMeasure) {K : Set ℝ} (hK : IsCompact K)
    (f g : C_c(ℝ, ℝ)) (hfzero : ∀ x ∉ K, f x = 0)
    (hgzero : ∀ x ∉ K, g x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hfg : ∀ x, |f x - g x| ≤ ε) :
    |testIntegral f μ - testIntegral g μ| ≤ ε * μ.1.real K := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  have hfint : Integrable (f : ℝ → ℝ) μ.1 := testIntegral_integrable f μ
  have hgint : Integrable (g : ℝ → ℝ) μ.1 := testIntegral_integrable g μ
  have hsub : testIntegral f μ - testIntegral g μ =
      ∫ x, (f - g) x ∂μ.1 := by
    exact (integral_sub hfint hgint).symm
  have hnorm : Integrable (fun x : ℝ => ‖(f - g) x‖) μ.1 := (hfint.sub hgint).norm
  have hconstOn : IntegrableOn (fun _ : ℝ => ε) K μ.1 :=
    continuousOn_const.integrableOn_compact hK
  have hconst : Integrable (K.indicator (fun _ : ℝ => ε)) μ.1 :=
    hconstOn.integrable_indicator hK.measurableSet
  have hpoint : ∀ x, ‖(f - g) x‖ ≤ K.indicator (fun _ : ℝ => ε) x := by
    intro x
    by_cases hx : x ∈ K
    · simp only [Set.indicator_of_mem hx]
      change |f x - g x| ≤ ε
      exact hfg x
    · have hzero : (f - g) x = 0 := by simp [hfzero x hx, hgzero x hx]
      simp [hx, hzero]
  have hmono :
      ∫ x, ‖(f - g) x‖ ∂μ.1 ≤
        ∫ x, K.indicator (fun _ : ℝ => ε) x ∂μ.1 :=
    integral_mono_ae hnorm hconst (ae_of_all μ.1 hpoint)
  calc
    |testIntegral f μ - testIntegral g μ| = ‖∫ x, (f - g) x ∂μ.1‖ := by
      rw [hsub, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖(f - g) x‖ ∂μ.1 := norm_integral_le_integral_norm _
    _ ≤ ∫ x, K.indicator (fun _ : ℝ => ε) x ∂μ.1 := hmono
    _ = ε * μ.1.real K := by
      rw [integral_indicator hK.measurableSet, setIntegral_const]
      simp only [smul_eq_mul, mul_comm]

theorem continuous_testIntegral_coordinate
    (A : Set (C_c(ℝ, ℝ))) (f : C_c(ℝ, ℝ)) (hf : f ∈ A) :
    @Continuous LocalPositiveMeasure ℝ (coordinateTopology A) inferInstance
      (fun μ => testIntegral f μ) := by
  letI : TopologicalSpace LocalPositiveMeasure := coordinateTopology A
  rw [continuous_def]
  intro U hU
  change IsOpen {μ : LocalPositiveMeasure | testIntegral f μ ∈ U}
  exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, hf, U, hU, rfl⟩

theorem continuous_testIntegral_of_uniform_approx_under
    (A : Set (C_c(ℝ, ℝ))) (t : TopologicalSpace LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ A →
      @Continuous LocalPositiveMeasure ℝ t inferInstance
        (fun μ => testIntegral g μ))
    {K : Set ℝ} (hK : IsCompact K)
    (f χ : C_c(ℝ, ℝ)) (hfzero : ∀ x ∉ K, f x = 0)
    (hχA : χ ∈ A) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hχK : ∀ x ∈ K, χ x = 1)
    (happrox : ∀ ε > 0, ∃ g : C_c(ℝ, ℝ), g ∈ A ∧
      (∀ x ∉ K, g x = 0) ∧ (∀ x, |f x - g x| ≤ ε)) :
    @Continuous LocalPositiveMeasure ℝ t inferInstance
      (fun μ => testIntegral f μ) := by
  letI : TopologicalSpace LocalPositiveMeasure := t
  rw [continuous_iff_continuousAt]
  intro μ₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let M : ℝ := testIntegral χ μ₀ + 1
  have hχ₀ : 0 ≤ testIntegral χ μ₀ := integral_nonneg hχnonneg
  have hM : 0 < M := by dsimp [M]; linarith
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : δ * M = ε / 4 := by
    dsimp [δ]
    field_simp
  obtain ⟨g, hgA, hgzero, hfg⟩ := happrox δ hδ
  have hgcont : Continuous (fun μ => testIntegral g μ) := hcoord g hgA
  have hχcont : Continuous (fun μ => testIntegral χ μ) := hcoord χ hχA
  have hcoord : ∀ᶠ μ in 𝓝 μ₀,
      dist (testIntegral g μ) (testIntegral g μ₀) < ε / 2 := by
    have hball : Metric.ball (testIntegral g μ₀) (ε / 2) ∈
        𝓝 (testIntegral g μ₀) := Metric.ball_mem_nhds _ (by positivity)
    simpa only [Metric.mem_ball] using hgcont.continuousAt.eventually hball
  have hcutoff : ∀ᶠ μ in 𝓝 μ₀, testIntegral χ μ < M := by
    have hIio : Set.Iio M ∈ 𝓝 (testIntegral χ μ₀) := by
      apply isOpen_Iio.mem_nhds
      change testIntegral χ μ₀ < testIntegral χ μ₀ + 1
      exact lt_add_of_pos_right _ zero_lt_one
    simpa only [Set.mem_Iio] using hχcont.continuousAt.eventually hIio
  filter_upwards [hcoord, hcutoff] with μ hcoordμ hcutoffμ
  have hmassμ : μ.1.real K ≤ testIntegral χ μ :=
    localPositiveMeasure_realMass_le_testIntegral μ hK χ hχnonneg hχK
  have hmass₀ : μ₀.1.real K ≤ testIntegral χ μ₀ :=
    localPositiveMeasure_realMass_le_testIntegral μ₀ hK χ hχnonneg hχK
  have hErrμ := abs_testIntegral_sub_le_of_compact_bound μ hK f g hfzero hgzero
    hδ.le hfg
  have hErr₀ := abs_testIntegral_sub_le_of_compact_bound μ₀ hK f g hfzero hgzero
    hδ.le hfg
  have hErrμ' : |testIntegral f μ - testIntegral g μ| ≤ ε / 4 := by
    calc
      |testIntegral f μ - testIntegral g μ| ≤ δ * μ.1.real K := hErrμ
      _ ≤ δ * M := mul_le_mul_of_nonneg_left
        (le_of_lt (hmassμ.trans_lt hcutoffμ)) hδ.le
      _ = ε / 4 := hδM
  have hErr₀' : |testIntegral f μ₀ - testIntegral g μ₀| ≤ ε / 4 := by
    calc
      |testIntegral f μ₀ - testIntegral g μ₀| ≤ δ * μ₀.1.real K := hErr₀
      _ ≤ δ * M := mul_le_mul_of_nonneg_left
        (hmass₀.trans (by dsimp [M]; linarith)) hδ.le
      _ = ε / 4 := hδM
  have hcoord' : |testIntegral g μ - testIntegral g μ₀| < ε / 2 := by
    simpa only [Real.dist_eq] using hcoordμ
  have hErr₀'' : |testIntegral g μ₀ - testIntegral f μ₀| ≤ ε / 4 := by
    simpa only [abs_sub_comm] using hErr₀'
  have htriangle (a b c : ℝ) : |a - c| ≤ |a - b| + |b - c| := by
    rw [show a - c = (a - b) + (b - c) by ring]
    exact abs_add_le _ _
  have htri₁ := htriangle (testIntegral f μ) (testIntegral g μ)
    (testIntegral f μ₀)
  have htri₂ := htriangle (testIntegral g μ) (testIntegral g μ₀)
    (testIntegral f μ₀)
  have hfinal : |testIntegral f μ - testIntegral f μ₀| < ε := by
    nlinarith [htri₁, htri₂, hErrμ', hErr₀'', hcoord']
  simpa only [Real.dist_eq] using hfinal

theorem continuous_testIntegral_of_uniform_approx
    (A : Set (C_c(ℝ, ℝ))) {K : Set ℝ} (hK : IsCompact K)
    (f χ : C_c(ℝ, ℝ)) (hfzero : ∀ x ∉ K, f x = 0)
    (hχA : χ ∈ A) (hχnonneg : ∀ x, 0 ≤ χ x)
    (hχK : ∀ x ∈ K, χ x = 1)
    (happrox : ∀ ε > 0, ∃ g : C_c(ℝ, ℝ), g ∈ A ∧
      (∀ x ∉ K, g x = 0) ∧ (∀ x, |f x - g x| ≤ ε)) :
    @Continuous LocalPositiveMeasure ℝ (coordinateTopology A) inferInstance
      (fun μ => testIntegral f μ) := by
  exact continuous_testIntegral_of_uniform_approx_under A (coordinateTopology A)
    (fun g hg => continuous_testIntegral_coordinate A g hg)
    hK f χ hfzero hχA hχnonneg hχK happrox

theorem rationalPLTestSpace_countable :
    (rationalPLTestSpace : Set (C_c(ℝ, ℝ))).Countable := by
  classical
  let I : Type := {p : (ℚ × ℚ) × ℚ // p.1.1 < p.1.2 ∧ p.1.2 < p.2}
  let g : I → C_c(ℝ, ℝ) := fun p =>
    rationalTent p.val.1.1 p.val.1.2 p.val.2 p.property.1 p.property.2
  have hI : Countable I := inferInstance
  letI : Countable I := hI
  have hrange : Set.range g =
      {f : C_c(ℝ, ℝ) | ∃ a b c : ℚ, ∃ hab : a < b, ∃ hbc : b < c,
        f = rationalTent a b c hab hbc} := by
    ext f
    constructor
    · rintro ⟨i, hi⟩
      rcases i with ⟨⟨⟨a, b⟩, c⟩, hab, hbc⟩
      subst f
      exact ⟨a, b, c, hab, hbc, rfl⟩
    · rintro ⟨a, b, c, hab, hbc, rfl⟩
      exact ⟨⟨((a, b), c), ⟨hab, hbc⟩⟩, rfl⟩
  have hspan : rationalPLTestSpace = Submodule.span ℚ (Set.range g) := by
    unfold rationalPLTestSpace
    rw [hrange]
  rw [show (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) =
      (Submodule.span ℚ (Set.range g) : Set (C_c(ℝ, ℝ))) by rw [hspan]]
  exact Set.countable_coe_iff.mp
    (inferInstance : Countable (Submodule.span ℚ (Set.range g)))

theorem continuous_testIntegral (f : C_c(ℝ, ℝ)) :
    Continuous (testIntegral f : LocalPositiveMeasure → ℝ) := by
  rw [continuous_def]
  intro U hU
  change IsOpen {μ : LocalPositiveMeasure | testIntegral f μ ∈ U}
  apply TopologicalSpace.isOpen_generateFrom_of_mem
  exact ⟨f, U, hU, rfl⟩

theorem rationalPLCoordinateTopology_le_vagueTopology_of_uniform_approx
    (happrox : ∀ f : C_c(ℝ, ℝ), ∃ K : Set ℝ, IsCompact K ∧
      (∀ x ∉ K, f x = 0) ∧
      ∀ ε > 0, ∃ g : C_c(ℝ, ℝ),
        g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
        (∀ x ∉ K, g x = 0) ∧ (∀ x, |f x - g x| ≤ ε)) :
    coordinateTopology (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ≤ vagueTopology := by
  let A : Set (C_c(ℝ, ℝ)) := rationalPLTestSpace
  letI : TopologicalSpace LocalPositiveMeasure := coordinateTopology A
  unfold coordinateTopology
  apply le_generateFrom
  intro s hs
  rcases hs with ⟨f, U, hU, rfl⟩
  obtain ⟨K, hK, hfzero, happrox_f⟩ := happrox f
  obtain ⟨χ, hχA, hχrange, hχK⟩ := exists_rationalPL_cutoff_on_compact hK
  have hχnonneg : ∀ x, 0 ≤ χ x := fun x => (hχrange x).1
  have hcont : @Continuous LocalPositiveMeasure ℝ (coordinateTopology A) inferInstance
      (fun μ => testIntegral f μ) :=
    continuous_testIntegral_of_uniform_approx_under A (coordinateTopology A)
      (fun g hg => continuous_testIntegral_coordinate A g hg)
      hK f χ hfzero hχA hχnonneg hχK happrox_f
  exact hcont.isOpen_preimage U hU

theorem rationalPL_uniform_approx_all (f : C_c(ℝ, ℝ)) :
    ∃ K : Set ℝ, IsCompact K ∧
      (∀ x ∉ K, f x = 0) ∧
      ∀ ε > 0, ∃ g : C_c(ℝ, ℝ),
        g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) ∧
        (∀ x ∉ K, g x = 0) ∧ (∀ x, |f x - g x| ≤ ε) := by
  obtain ⟨m, hm⟩ := exists_nat_interval_containing_tsupport f
  let K : Set ℝ := Set.Icc (-(m : ℝ) - 1) ((m : ℝ) + 1)
  have hK : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc
  have hsupport : tsupport f ⊆ K := by
    intro x hx
    have hxM := hm hx
    change -(m : ℝ) - 1 ≤ x ∧ x ≤ (m : ℝ) + 1
    exact ⟨by linarith [hxM.1], by linarith [hxM.2]⟩
  have hfzero : ∀ x ∉ K, f x = 0 := by
    intro x hx
    apply compactlySupported_eq_zero_of_not_mem_tsupport f
    intro hts
    exact hx (hsupport hts)
  refine ⟨K, hK, hfzero, ?_⟩
  intro ε hε
  obtain ⟨g, hgmem, hgzero, herror⟩ :=
    exists_rationalPL_uniform_approx_on_tsupport f m hm hε
  exact ⟨g, hgmem, hgzero, herror⟩

theorem vagueTopology_eq_rationalPLCoordinateTopology :
    vagueTopology = coordinateTopology (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) := by
  apply le_antisymm
  · exact vagueTopology_le_coordinateTopology _
  · exact rationalPLCoordinateTopology_le_vagueTopology_of_uniform_approx
      rationalPL_uniform_approx_all

abbrev RationalPLIndex :=
  {f : C_c(ℝ, ℝ) // f ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ)))}

noncomputable def rationalPLCoordinateMap (μ : LocalPositiveMeasure) :
    RationalPLIndex → ℝ := fun f => testIntegral f.1 μ

theorem vagueTopology_eq_rationalPLCoordinateMap_induced :
    vagueTopology = TopologicalSpace.induced rationalPLCoordinateMap inferInstance := by
  rw [vagueTopology_eq_rationalPLCoordinateTopology,
    coordinateTopology_eq_induced_coordinates]
  rfl

theorem rationalPLCoordinateMap_isInducing :
    @Topology.IsInducing LocalPositiveMeasure (RationalPLIndex → ℝ) vagueTopology inferInstance
      rationalPLCoordinateMap :=
  ⟨vagueTopology_eq_rationalPLCoordinateMap_induced⟩

theorem rationalPLCoordinateMap_secondCountable :
    @SecondCountableTopology LocalPositiveMeasure vagueTopology := by
  letI : Countable RationalPLIndex := by
    exact rationalPLTestSpace_countable
  exact rationalPLCoordinateMap_isInducing.secondCountableTopology

theorem rationalPLCoordinateMap_injective :
    Function.Injective rationalPLCoordinateMap := by
  intro μ ν hcoord
  apply Subtype.ext
  have hμreg : μ.1.Regular := by
    letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
    infer_instance
  have hνreg : ν.1.Regular := by
    letI : IsFiniteMeasureOnCompacts ν.1 := ν.2
    infer_instance
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  by_contra hneq
  have hd : 0 < |testIntegral f μ - testIntegral f ν| :=
    abs_pos.mpr (sub_ne_zero.mpr hneq)
  obtain ⟨K, hK, hfzero, happrox⟩ := rationalPL_uniform_approx_all f
  let M : ℝ := μ.1.real K + ν.1.real K + 1
  let δ : ℝ := |testIntegral f μ - testIntegral f ν| / (2 * M)
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨g, hg, hgzero, hgerr⟩ := happrox δ hδ
  have hcoordg : testIntegral g μ = testIntegral g ν := by
    have h := congrFun hcoord ⟨g, hg⟩
    change testIntegral g μ = testIntegral g ν at h
    exact h
  have hboundμ := abs_testIntegral_sub_le_of_compact_bound μ hK f g
    hfzero hgzero (le_of_lt hδ) hgerr
  have hboundν := abs_testIntegral_sub_le_of_compact_bound ν hK f g
    hfzero hgzero (le_of_lt hδ) hgerr
  have hdecomp : testIntegral f μ - testIntegral f ν =
      (testIntegral f μ - testIntegral g μ) +
        (testIntegral g ν - testIntegral f ν) := by
    rw [hcoordg]
    ring
  have hmass : μ.1.real K + ν.1.real K ≤ M := by
    dsimp [M]
    linarith
  have hprod : δ * (μ.1.real K + ν.1.real K) ≤ δ * M :=
    mul_le_mul_of_nonneg_left hmass (le_of_lt hδ)
  have hδM : δ * M = |testIntegral f μ - testIntegral f ν| / 2 := by
    dsimp [δ]
    field_simp [ne_of_gt hM]
  have hcontr : |testIntegral f μ - testIntegral f ν| ≤
      |testIntegral f μ - testIntegral f ν| / 2 := by
    calc
      |testIntegral f μ - testIntegral f ν| =
          |(testIntegral f μ - testIntegral g μ) +
            (testIntegral g ν - testIntegral f ν)| := by rw [hdecomp]
      _ ≤ |testIntegral f μ - testIntegral g μ| +
          |testIntegral g ν - testIntegral f ν| := abs_add_le _ _
      _ = |testIntegral f μ - testIntegral g μ| +
          |testIntegral f ν - testIntegral g ν| := by
            congr 1
            rw [show testIntegral g ν - testIntegral f ν =
              -(testIntegral f ν - testIntegral g ν) by ring, abs_neg]
      _ ≤ δ * μ.1.real K + δ * ν.1.real K := add_le_add hboundμ hboundν
      _ = δ * (μ.1.real K + ν.1.real K) := by ring
      _ ≤ δ * M := hprod
      _ = |testIntegral f μ - testIntegral f ν| / 2 := hδM
  linarith

theorem rationalPLCoordinateMap_isEmbedding :
    @Topology.IsEmbedding LocalPositiveMeasure (RationalPLIndex → ℝ) vagueTopology inferInstance
      rationalPLCoordinateMap :=
  ⟨rationalPLCoordinateMap_isInducing, rationalPLCoordinateMap_injective⟩

theorem rationalPLCoordinateCodomain_polish :
    Nonempty (PolishSpace (RationalPLIndex → ℝ)) := by
  letI : Countable RationalPLIndex := rationalPLTestSpace_countable
  exact ⟨inferInstance⟩

theorem localPositiveMeasure_regular (μ : LocalPositiveMeasure) : μ.1.Regular := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  infer_instance

theorem localPositiveMeasure_open_measure_eq_iSup (μ : LocalPositiveMeasure)
    (O : Set ℝ) (hO : IsOpen O) :
    μ.1 O =
      ⨆ f : {f : C_c(ℝ, ℝ) //
        (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
        ENNReal.ofReal (testIntegral f.1 μ) := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  have hμreg : μ.1.Regular := localPositiveMeasure_regular μ
  let L : C_c(ℝ, ℝ) →ₚ[ℝ] ℝ :=
    CompactlySupportedContinuousMap.integralPositiveLinearMap μ.1
  obtain ⟨ν, hνreg, hνrep, hνopen, hνuniq⟩ :=
    positiveFunctional_radonRepresentation L
  have hrep : ∀ f : C_c(ℝ, ℝ), ∫ x, f x ∂μ.1 = L f := by
    intro f
    change (∫ x, f x ∂μ.1) = ∫ x, f x ∂μ.1
    rfl
  have hμν : μ.1 = ν := hνuniq μ.1 hμreg hrep
  calc
    μ.1 O = ν O := by rw [hμν]
    _ = ⨆ f : {f : C_c(ℝ, ℝ) //
        (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
        ENNReal.ofReal (L f.1) := hνopen O hO
    _ = ⨆ f : {f : C_c(ℝ, ℝ) //
        (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
        ENNReal.ofReal (testIntegral f.1 μ) := by
      refine iSup_congr fun f => ?_
      change ENNReal.ofReal (∫ x, f.1 x ∂μ.1) =
        ENNReal.ofReal (∫ x, f.1 x ∂μ.1)
      rfl

theorem lowerSemicontinuous_localPositiveMeasure_openEvaluation
    (O : Set ℝ) (hO : IsOpen O) :
    LowerSemicontinuous (fun μ : LocalPositiveMeasure => μ.1 O) := by
  have heq : (fun μ : LocalPositiveMeasure => μ.1 O) =
      fun μ => ⨆ f : {f : C_c(ℝ, ℝ) //
        (∀ x : ℝ, 0 ≤ f x ∧ f x ≤ 1) ∧ tsupport f ⊆ O},
        ENNReal.ofReal (testIntegral f.1 μ) := by
    funext μ
    exact localPositiveMeasure_open_measure_eq_iSup μ O hO
  rw [heq]
  apply lowerSemicontinuous_iSup
  intro f
  exact (ENNReal.continuous_ofReal.comp (continuous_testIntegral f.1)).lowerSemicontinuous

theorem measurable_localPositiveMeasure_openEvaluation
    (O : Set ℝ) (hO : IsOpen O) :
    Measurable (fun μ : LocalPositiveMeasure => μ.1 O) :=
  (lowerSemicontinuous_localPositiveMeasure_openEvaluation O hO).measurable

theorem measurable_rationalIntervalUnion_evaluation (F : Finset (ℚ × ℚ)) :
    Measurable (fun μ : LocalPositiveMeasure => μ.1 (rationalIntervalUnion F)) := by
  apply measurable_localPositiveMeasure_openEvaluation
  unfold rationalIntervalUnion
  apply isOpen_iUnion
  intro p
  apply isOpen_iUnion
  intro hp
  exact isOpen_Ioo

/-- The set of measures satisfying one fixed bounded small-set estimate. -/
noncomputable def rationalACSmallSet (m k ℓ : ℕ) : Set LocalPositiveMeasure :=
  by
    classical
    exact ⋂ F : Finset (ℚ × ℚ),
      if hF : rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) ∧
          volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) then
        {μ : LocalPositiveMeasure |
          μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ))}
      else Set.univ

/-- The exact countable bounded-small-open-set condition from PB-14. -/
noncomputable def rationalACCriterionSet : Set LocalPositiveMeasure :=
  by
    classical
    exact ⋂ m : ℕ, ⋂ k : ℕ,
      if hm : 1 ≤ m then
        if hk : 1 ≤ k then
          ⋃ ℓ : ℕ,
            if hℓ : 1 ≤ ℓ then rationalACSmallSet m k ℓ else ∅
        else Set.univ
      else Set.univ

theorem mem_rationalACSmallSet_iff (μ : LocalPositiveMeasure) (m k ℓ : ℕ) :
    μ ∈ rationalACSmallSet m k ℓ ↔
      ∀ F : Finset (ℚ × ℚ),
        (rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) ∧
          volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ))) →
        μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
  classical
  simp [rationalACSmallSet]

theorem mem_rationalACCriterionSet_iff (μ : LocalPositiveMeasure) :
    μ ∈ rationalACCriterionSet ↔
      ∀ m k : ℕ, 1 ≤ m → 1 ≤ k →
        ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ F : Finset (ℚ × ℚ),
          rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) →
          volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) →
          μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
  classical
  simp [rationalACCriterionSet, mem_rationalACSmallSet_iff]

theorem measurable_rationalACSmallSet (m k ℓ : ℕ) :
    MeasurableSet (rationalACSmallSet m k ℓ) := by
  classical
  unfold rationalACSmallSet
  refine MeasurableSet.iInter fun F => ?_
  by_cases hF : rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) ∧
      volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ))
  · rw [dif_pos hF]
    exact measurableSet_preimage (measurable_rationalIntervalUnion_evaluation F)
      isClosed_Iic.measurableSet
  · rw [dif_neg hF]
    exact MeasurableSet.univ

theorem measurable_rationalACCriterionSet :
    MeasurableSet rationalACCriterionSet := by
  classical
  unfold rationalACCriterionSet
  refine MeasurableSet.iInter fun m => ?_
  refine MeasurableSet.iInter fun k => ?_
  by_cases hm : 1 ≤ m
  · rw [dif_pos hm]
    by_cases hk : 1 ≤ k
    · rw [dif_pos hk]
      refine MeasurableSet.iUnion fun ℓ => ?_
      by_cases hℓ : 1 ≤ ℓ
      · rw [dif_pos hℓ]
        exact measurable_rationalACSmallSet m k ℓ
      · rw [dif_neg hℓ]
        exact MeasurableSet.empty
    · rw [dif_neg hk]
      exact MeasurableSet.univ
  · rw [dif_neg hm]
    exact MeasurableSet.univ

theorem cauchySeq_testIntegral_of_rationalCoordinates
    (μs : ℕ → LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
      CauchySeq (fun n => testIntegral g (μs n)))
    (f : C_c(ℝ, ℝ)) :
    CauchySeq (fun n => testIntegral f (μs n)) := by
  obtain ⟨K, hK, hfzero, happrox⟩ := rationalPL_uniform_approx_all f
  obtain ⟨χ, hχA, hχrange, hχK⟩ := exists_rationalPL_cutoff_on_compact hK
  have hχnonneg : ∀ x, 0 ≤ χ x := fun x => (hχrange x).1
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcoord χ hχA)
  have hmass_event : ∀ᶠ n in atTop, (μs n).1.real K ≤ |a| + 2 := by
    have hu : Set.Iio (a + 1) ∈ 𝓝 a := by
      have hmem : a ∈ Set.Iio (a + 1) := by simp [Set.mem_Iio]
      exact (isOpen_Iio : IsOpen (Set.Iio (a + 1))).mem_nhds hmem
    have hevent : ∀ᶠ n in atTop, testIntegral χ (μs n) < a + 1 := ha.eventually hu
    filter_upwards [hevent] with n hn
    have hmass := localPositiveMeasure_realMass_le_testIntegral (μs n) hK χ
      hχnonneg hχK
    linarith [le_abs_self a]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let M : ℝ := |a| + 2
  have hM : 0 < M := by dsimp [M]; positivity
  let δ : ℝ := ε / (4 * M)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : δ * M = ε / 4 := by
    dsimp [δ]
    field_simp
  obtain ⟨g, hg, hgzero, hfg⟩ := happrox δ hδ
  rcases (Metric.cauchySeq_iff.mp (hcoord g hg)) (ε / 2) (by positivity) with
    ⟨Ncoord, hNcoord⟩
  rcases Filter.eventually_atTop.mp hmass_event with ⟨Nmass, hNmass⟩
  let N := max Ncoord Nmass
  refine ⟨N, ?_⟩
  intro n hn m hm
  have hncoord : Ncoord ≤ n := le_trans (le_max_left _ _) hn
  have hmcoord : Ncoord ≤ m := le_trans (le_max_left _ _) hm
  have hnmcoord := hNcoord n hncoord m hmcoord
  have hnmass : (μs n).1.real K ≤ M := hNmass n (le_trans (le_max_right _ _) hn)
  have hmmass : (μs m).1.real K ≤ M := hNmass m (le_trans (le_max_right _ _) hm)
  have hErrn := abs_testIntegral_sub_le_of_compact_bound (μs n) hK f g
    hfzero hgzero hδ.le hfg
  have hErrm := abs_testIntegral_sub_le_of_compact_bound (μs m) hK f g
    hfzero hgzero hδ.le hfg
  have hErrn' : |testIntegral f (μs n) - testIntegral g (μs n)| ≤ δ * M :=
    hErrn.trans (mul_le_mul_of_nonneg_left hnmass hδ.le)
  have hErrm' : |testIntegral f (μs m) - testIntegral g (μs m)| ≤ δ * M :=
    hErrm.trans (mul_le_mul_of_nonneg_left hmmass hδ.le)
  have hErrm'' : |testIntegral g (μs m) - testIntegral f (μs m)| ≤ δ * M := by
    simpa only [abs_sub_comm] using hErrm'
  have hmid : |testIntegral g (μs n) - testIntegral g (μs m)| < ε / 2 := by
    simpa only [Real.dist_eq] using hnmcoord
  have hdecomp : testIntegral f (μs n) - testIntegral f (μs m) =
      (testIntegral f (μs n) - testIntegral g (μs n)) +
        (testIntegral g (μs n) - testIntegral g (μs m)) +
        (testIntegral g (μs m) - testIntegral f (μs m)) := by ring
  have htri : |testIntegral f (μs n) - testIntegral f (μs m)| ≤
      |testIntegral f (μs n) - testIntegral g (μs n)| +
        |testIntegral g (μs n) - testIntegral g (μs m)| +
        |testIntegral g (μs m) - testIntegral f (μs m)| := by
    rw [hdecomp]
    calc
      |(testIntegral f (μs n) - testIntegral g (μs n)) +
          (testIntegral g (μs n) - testIntegral g (μs m)) +
          (testIntegral g (μs m) - testIntegral f (μs m))| ≤
          |(testIntegral f (μs n) - testIntegral g (μs n)) +
            (testIntegral g (μs n) - testIntegral g (μs m))| +
            |testIntegral g (μs m) - testIntegral f (μs m)| := abs_add_le _ _
      _ ≤ |testIntegral f (μs n) - testIntegral g (μs n)| +
          |testIntegral g (μs n) - testIntegral g (μs m)| +
          |testIntegral g (μs m) - testIntegral f (μs m)| := by
        gcongr
        exact abs_add_le _ _
  have hfinal : |testIntegral f (μs n) - testIntegral f (μs m)| < ε := by
    calc
      |testIntegral f (μs n) - testIntegral f (μs m)| <
        δ * M + ε / 2 + δ * M := by nlinarith [htri, hErrn', hErrm'', hmid]
      _ = ε := by rw [hδM]; ring
  simpa only [Real.dist_eq] using hfinal

noncomputable def rationalCoordinateSequenceLimit
    (μs : ℕ → LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
      CauchySeq (fun n => testIntegral g (μs n)))
    (f : C_c(ℝ, ℝ)) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete
    (cauchySeq_testIntegral_of_rationalCoordinates μs hcoord f))

theorem tendsto_testIntegral_to_rationalCoordinateSequenceLimit
    (μs : ℕ → LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
      CauchySeq (fun n => testIntegral g (μs n)))
    (f : C_c(ℝ, ℝ)) :
    Tendsto (fun n => testIntegral f (μs n)) atTop
      (𝓝 (rationalCoordinateSequenceLimit μs hcoord f)) := by
  exact Classical.choose_spec (cauchySeq_tendsto_of_complete
    (cauchySeq_testIntegral_of_rationalCoordinates μs hcoord f))

noncomputable def rationalCoordinateLimitPositiveFunctional
    (μs : ℕ → LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
      CauchySeq (fun n => testIntegral g (μs n))) :
    C_c(ℝ, ℝ) →ₚ[ℝ] ℝ := by
  let L : C_c(ℝ, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := rationalCoordinateSequenceLimit μs hcoord
      map_add' := by
        intro f g
        have hlim := (tendsto_testIntegral_to_rationalCoordinateSequenceLimit
          μs hcoord f).add (tendsto_testIntegral_to_rationalCoordinateSequenceLimit
            μs hcoord g)
        have hseq : (fun n => testIntegral (f + g) (μs n)) =
            (fun n => testIntegral f (μs n) + testIntegral g (μs n)) := by
          funext n
          letI : IsFiniteMeasureOnCompacts (μs n).1 := (μs n).2
          change (∫ x, (f + g) x ∂(μs n).1) =
            (∫ x, f x ∂(μs n).1) + (∫ x, g x ∂(μs n).1)
          exact integral_add (testIntegral_integrable f (μs n))
            (testIntegral_integrable g (μs n))
        have hlim' : Tendsto (fun n => testIntegral (f + g) (μs n)) atTop
            (𝓝 (rationalCoordinateSequenceLimit μs hcoord f +
              rationalCoordinateSequenceLimit μs hcoord g)) := by
          rw [hseq]
          exact hlim
        exact tendsto_nhds_unique
          (tendsto_testIntegral_to_rationalCoordinateSequenceLimit μs hcoord (f + g)) hlim'
      map_smul' := by
        intro c f
        have hlim := (tendsto_const_nhds : Tendsto (fun _ : ℕ => c) atTop (𝓝 c)).mul
          (tendsto_testIntegral_to_rationalCoordinateSequenceLimit μs hcoord f)
        have hseq : (fun n => testIntegral (c • f) (μs n)) =
            (fun n => c * testIntegral f (μs n)) := by
          funext n
          letI : IsFiniteMeasureOnCompacts (μs n).1 := (μs n).2
          change (∫ x, c • f x ∂(μs n).1) =
            c • (∫ x, f x ∂(μs n).1)
          rw [integral_smul]
        have hlim' : Tendsto (fun n => testIntegral (c • f) (μs n)) atTop
            (𝓝 (c * rationalCoordinateSequenceLimit μs hcoord f)) := by
          rw [hseq]
          exact hlim
        simpa only [smul_eq_mul, RingHom.id_apply] using tendsto_nhds_unique
          (tendsto_testIntegral_to_rationalCoordinateSequenceLimit μs hcoord (c • f)) hlim' }
  exact PositiveLinearMap.mk₀ L (by
    intro f hf
    have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := fun x => hf x
    have hnonneg : ∀ n, 0 ≤ testIntegral f (μs n) := by
      intro n
      exact integral_nonneg hf_nonneg
    exact isClosed_Ici.mem_of_tendsto
      (tendsto_testIntegral_to_rationalCoordinateSequenceLimit μs hcoord f)
      (Filter.Eventually.of_forall hnonneg))

theorem exists_localPositiveMeasure_realizing_rationalCoordinateSequenceLimit
    (μs : ℕ → LocalPositiveMeasure)
    (hcoord : ∀ g : C_c(ℝ, ℝ), g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
      CauchySeq (fun n => testIntegral g (μs n))) :
    ∃ μ : LocalPositiveMeasure, ∀ f : C_c(ℝ, ℝ),
      testIntegral f μ = rationalCoordinateSequenceLimit μs hcoord f := by
  let L := rationalCoordinateLimitPositiveFunctional μs hcoord
  obtain ⟨ν, hνreg, hνrep, _, _⟩ := positiveFunctional_radonRepresentation L
  letI : ν.Regular := hνreg
  let μ : LocalPositiveMeasure := ⟨ν, inferInstance⟩
  refine ⟨μ, ?_⟩
  intro f
  change (∫ x, f x ∂ν) = rationalCoordinateSequenceLimit μs hcoord f
  exact hνrep f

theorem rationalPLCoordinateMap_range_isClosed :
    IsClosed (Set.range rationalPLCoordinateMap) := by
  letI : PolishSpace (RationalPLIndex → ℝ) :=
    Classical.choice rationalPLCoordinateCodomain_polish
  haveI : FirstCountableTopology (RationalPLIndex → ℝ) := inferInstance
  have hseq : IsSeqClosed (Set.range rationalPLCoordinateMap) := by
    intro seq y hmem hlim
    classical
    have hex : ∀ n : ℕ, ∃ μ : LocalPositiveMeasure,
        rationalPLCoordinateMap μ = seq n := by
      intro n
      rcases hmem n with ⟨μ, hμ⟩
      exact ⟨μ, hμ⟩
    let μs : ℕ → LocalPositiveMeasure := fun n => Classical.choose (hex n)
    have hμs : ∀ n : ℕ, rationalPLCoordinateMap (μs n) = seq n := by
      intro n
      exact Classical.choose_spec (hex n)
    have hcoord : ∀ g : C_c(ℝ, ℝ),
        g ∈ (rationalPLTestSpace : Set (C_c(ℝ, ℝ))) →
        CauchySeq (fun n => testIntegral g (μs n)) := by
      intro g hg
      let q : RationalPLIndex := ⟨g, hg⟩
      have heq : (fun n => rationalPLCoordinateMap (μs n) q) =
          (fun n => seq n q) := by
        funext n
        exact congrFun (hμs n) q
      have hq : Tendsto (fun n => rationalPLCoordinateMap (μs n) q) atTop
          (𝓝 (y q)) := by
        rw [heq]
        exact (continuous_apply q).continuousAt.tendsto.comp hlim
      have hq' : Tendsto (fun n => testIntegral g (μs n)) atTop (𝓝 (y q)) := by
        simpa [rationalPLCoordinateMap, q] using hq
      exact hq'.cauchySeq
    obtain ⟨ν, hν⟩ :=
      exists_localPositiveMeasure_realizing_rationalCoordinateSequenceLimit μs hcoord
    have hcoord_eq (q : RationalPLIndex) :
        rationalCoordinateSequenceLimit μs hcoord q.1 = y q := by
      have hleft := tendsto_testIntegral_to_rationalCoordinateSequenceLimit μs hcoord q.1
      have hright : Tendsto (fun n => testIntegral q.1 (μs n)) atTop (𝓝 (y q)) := by
        have heq : (fun n => rationalPLCoordinateMap (μs n) q) =
            (fun n => seq n q) := by
          funext n
          exact congrFun (hμs n) q
        have hq : Tendsto (fun n => rationalPLCoordinateMap (μs n) q) atTop
            (𝓝 (y q)) := by
          rw [heq]
          exact (continuous_apply q).continuousAt.tendsto.comp hlim
        simpa [rationalPLCoordinateMap] using hq
      exact tendsto_nhds_unique hleft hright
    have hmap : rationalPLCoordinateMap ν = y := by
      funext q
      calc
        rationalPLCoordinateMap ν q = testIntegral q.1 ν := rfl
        _ = rationalCoordinateSequenceLimit μs hcoord q.1 := hν q.1
        _ = y q := hcoord_eq q
    exact ⟨ν, hmap⟩
  exact hseq.isClosed

theorem rationalPLCoordinateMap_source_polish :
    Nonempty (PolishSpace LocalPositiveMeasure) := by
  letI : PolishSpace (RationalPLIndex → ℝ) :=
    Classical.choice rationalPLCoordinateCodomain_polish
  have hclosed : IsClosed (Set.range rationalPLCoordinateMap) :=
    rationalPLCoordinateMap_range_isClosed
  have hemb : Topology.IsClosedEmbedding rationalPLCoordinateMap :=
    ⟨rationalPLCoordinateMap_isEmbedding, hclosed⟩
  exact ⟨hemb.polishSpace⟩

theorem absolutelyContinuous_implies_rationalSmallSetCriterion
    (μ : LocalPositiveMeasure) (hμ : μ.1 ≪ (volume : Measure ℝ))
    (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ∃ ℓ : ℕ, 1 ≤ ℓ ∧ ∀ F : Finset (ℚ × ℚ),
      rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) →
      volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) →
      μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
  let K : Set ℝ := Set.Icc (-(m : ℝ)) (m : ℝ)
  have hK : IsCompact K := by
    dsimp [K]
    exact isCompact_Icc
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  let ρ : Measure ℝ := μ.1.restrict K
  let volK : Measure ℝ := (volume : Measure ℝ).restrict K
  have hρfinite : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    change (μ.1.restrict K) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have hvolKfinite : IsFiniteMeasure volK := by
    refine ⟨?_⟩
    change ((volume : Measure ℝ).restrict K) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  letI : IsFiniteMeasure ρ := hρfinite
  letI : IsFiniteMeasure volK := hvolKfinite
  have hρvolK : ρ ≪ volK := by
    change μ.1.restrict K ≪ (volume : Measure ℝ).restrict K
    exact hμ.restrict K
  obtain ⟨f, hfmeas, hfnonneg, hfint, hfset, _, _⟩ :=
    NlsGge.Probability.finite_measure_radon_nikodym volK ρ hρvolK
  have hlinfinite :
      (∫⁻ x, ENNReal.ofReal (f x) ∂volK) ≠ ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfint (ae_of_all volK hfnonneg)]
    exact ENNReal.ofReal_ne_top
  have hε : ENNReal.ofReal (1 / (k : ℝ)) ≠ 0 := by
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    have hkR : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk)
    positivity
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_pos_setLIntegral_lt_of_measure_lt (μ := volK) hlinfinite hε
  by_cases hδtop : δ = ⊤
  · refine ⟨1, by norm_num, ?_⟩
    intro F hFI hFvol
    have hFsubsetK : rationalIntervalUnion F ⊆ K := by
      intro x hx
      exact ⟨le_of_lt (hFI hx).1, le_of_lt (hFI hx).2⟩
    have hFopen : IsOpen (rationalIntervalUnion F) := by
      unfold rationalIntervalUnion
      apply isOpen_iUnion
      intro p
      apply isOpen_iUnion
      intro hp
      exact isOpen_Ioo
    have hFmeas : MeasurableSet (rationalIntervalUnion F) := hFopen.measurableSet
    have hFsmall : volK (rationalIntervalUnion F) < δ := by
      rw [hδtop]
      exact measure_lt_top volK (rationalIntervalUnion F)
    have hfintF : Integrable f (volK.restrict (rationalIntervalUnion F)) :=
      hfint.mono_measure Measure.restrict_le_self
    have hfsetF := hfset (rationalIntervalUnion F) hFmeas
    have hμrestrict : ρ (rationalIntervalUnion F) = μ.1 (rationalIntervalUnion F) := by
      change μ.1.restrict K (rationalIntervalUnion F) = μ.1 (rationalIntervalUnion F)
      rw [Measure.restrict_apply hFmeas]
      rw [Set.inter_eq_left.mpr hFsubsetK]
    have hvolKintegral :
        ENNReal.ofReal (∫ x in rationalIntervalUnion F, f x ∂volK) =
          ∫⁻ x in rationalIntervalUnion F, ENNReal.ofReal (f x) ∂volK :=
      ofReal_integral_eq_lintegral_ofReal hfintF
        (ae_of_all _ fun x => hfnonneg x)
    rw [← hμrestrict, hfsetF, hvolKintegral]
    exact (hδ (rationalIntervalUnion F) hFsmall).le
  · have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδpos.ne.symm hδtop
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδreal
    let ℓ : ℕ := n + 1
    have hℓ : 1 ≤ ℓ := by dsimp [ℓ]; omega
    have hthreshold : ENNReal.ofReal (1 / (ℓ : ℝ)) < δ := by
      rw [ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hδtop]
      simpa [ℓ] using hn
    refine ⟨ℓ, hℓ, ?_⟩
    intro F hFI hFvol
    have hFsubsetK : rationalIntervalUnion F ⊆ K := by
      intro x hx
      exact ⟨le_of_lt (hFI hx).1, le_of_lt (hFI hx).2⟩
    have hFopen : IsOpen (rationalIntervalUnion F) := by
      unfold rationalIntervalUnion
      apply isOpen_iUnion
      intro p
      apply isOpen_iUnion
      intro hp
      exact isOpen_Ioo
    have hFmeas : MeasurableSet (rationalIntervalUnion F) := hFopen.measurableSet
    have hvolK_eq : volK (rationalIntervalUnion F) = volume (rationalIntervalUnion F) := by
      change (volume.restrict K) (rationalIntervalUnion F) = volume (rationalIntervalUnion F)
      rw [Measure.restrict_apply hFmeas]
      rw [Set.inter_eq_left.mpr hFsubsetK]
    have hFsmall : volK (rationalIntervalUnion F) < δ := by
      rw [hvolK_eq]
      exact hFvol.trans hthreshold
    have hfintF : Integrable f (volK.restrict (rationalIntervalUnion F)) :=
      hfint.mono_measure Measure.restrict_le_self
    have hfsetF := hfset (rationalIntervalUnion F) hFmeas
    have hμrestrict : ρ (rationalIntervalUnion F) = μ.1 (rationalIntervalUnion F) := by
      change μ.1.restrict K (rationalIntervalUnion F) = μ.1 (rationalIntervalUnion F)
      rw [Measure.restrict_apply hFmeas]
      rw [Set.inter_eq_left.mpr hFsubsetK]
    have hvolKintegral :
        ENNReal.ofReal (∫ x in rationalIntervalUnion F, f x ∂volK) =
          ∫⁻ x in rationalIntervalUnion F, ENNReal.ofReal (f x) ∂volK :=
      ofReal_integral_eq_lintegral_ofReal hfintF
        (ae_of_all _ fun x => hfnonneg x)
    rw [← hμrestrict, hfsetF, hvolKintegral]
    exact (hδ (rationalIntervalUnion F) hFsmall).le

theorem localPositiveMeasure_open_le_of_rationalSmallCriterion
    (μ : LocalPositiveMeasure) (m k ℓ : ℕ)
    (hcrit : ∀ F : Finset (ℚ × ℚ),
      rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) →
      volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) →
      μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)))
    (O : Set ℝ) (hO : IsOpen O)
    (hOI : O ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ))
    (hvolO : volume O < ENNReal.ofReal (1 / (ℓ : ℝ))) :
    μ.1 O ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
  letI : IsFiniteMeasureOnCompacts μ.1 := μ.2
  letI : μ.1.Regular := localPositiveMeasure_regular μ
  rw [IsOpen.measure_eq_iSup_isCompact hO μ.1]
  refine iSup_le fun K => iSup_le fun hKO => iSup_le fun hK => ?_
  let J : Set (ℚ × ℚ) :=
    {p | Set.Ioo (p.1 : ℝ) (p.2 : ℝ) ⊆ O}
  have hcover : K ⊆ ⋃ p : J, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ) := by
    intro x hxK
    have hxO : x ∈ O := hKO hxK
    rcases mem_nhds_iff_exists_Ioo_subset.mp (hO.mem_nhds hxO) with
      ⟨a, b, hxab, habO⟩
    rcases exists_rat_btwn hxab.1 with ⟨qa, haq, haqx⟩
    rcases exists_rat_btwn hxab.2 with ⟨qb, hxbq, hbq⟩
    have hqO : Set.Ioo (qa : ℝ) qb ⊆ O := by
      intro y hy
      apply habO
      exact ⟨haq.trans hy.1, hy.2.trans hbq⟩
    let p : J := ⟨(qa, qb), hqO⟩
    change x ∈ ⋃ p : J, Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ)
    exact Set.mem_iUnion.mpr ⟨p, ⟨haqx, hxbq⟩⟩
  obtain ⟨t, htcover⟩ := hK.elim_finite_subcover
    (fun p : J => Set.Ioo (p.1.1 : ℝ) (p.1.2 : ℝ))
    (fun _ => isOpen_Ioo) hcover
  let F : Finset (ℚ × ℚ) := t.image fun p : J => (p.1 : ℚ × ℚ)
  have hKF : K ⊆ rationalIntervalUnion F := by
    intro x hxK
    rcases Set.mem_iUnion.mp (htcover hxK) with ⟨p, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hpT, hxI⟩
    have hpF : (p.1 : ℚ × ℚ) ∈ F := Finset.mem_image.mpr ⟨p, hpT, rfl⟩
    change x ∈ ⋃ q ∈ (F : Set (ℚ × ℚ)), Set.Ioo (q.1 : ℝ) (q.2 : ℝ)
    exact Set.mem_iUnion.mpr ⟨p.1, Set.mem_iUnion.mpr ⟨hpF, hxI⟩⟩
  have hFO : rationalIntervalUnion F ⊆ O := by
    intro x hx
    change x ∈ ⋃ p ∈ (F : Set (ℚ × ℚ)), Set.Ioo (p.1 : ℝ) (p.2 : ℝ) at hx
    rcases Set.mem_iUnion.mp hx with ⟨p, hx⟩
    rcases Set.mem_iUnion.mp hx with ⟨hpF, hxp⟩
    rcases Finset.mem_image.mp hpF with ⟨q, hqt, hqp⟩
    subst p
    exact q.2 hxp
  have hFsubset : rationalIntervalUnion F ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) :=
    hFO.trans hOI
  have hFvol : volume (rationalIntervalUnion F) < ENNReal.ofReal (1 / (ℓ : ℝ)) :=
    (measure_mono hFO).trans_lt hvolO
  have hμF : μ.1 (rationalIntervalUnion F) ≤ ENNReal.ofReal (1 / (k : ℝ)) :=
    hcrit F hFsubset hFvol
  exact (measure_mono hKF).trans hμF

theorem rationalSmallSetCriterion_implies_absolutelyContinuous
    (μ : LocalPositiveMeasure) (hμ : μ ∈ rationalACCriterionSet) :
    μ.1 ≪ (volume : Measure ℝ) := by
  intro A hvolA
  have hboundedNull (m : ℕ) (hm : 1 ≤ m) :
      μ.1 (A ∩ Set.Ioo (-(m : ℝ)) (m : ℝ)) = 0 := by
    let B : Set ℝ := A ∩ Set.Ioo (-(m : ℝ)) (m : ℝ)
    have hvolB : volume B = 0 := by
      apply le_antisymm
      · calc
          volume B ≤ volume A := measure_mono Set.inter_subset_left
          _ = 0 := hvolA
      · exact bot_le
    have hbound : ∀ k : ℕ, 1 ≤ k →
        μ.1 B ≤ ENNReal.ofReal (1 / (k : ℝ)) := by
      intro k hk
      obtain ⟨ℓ, hℓ, hcrit⟩ :=
        (mem_rationalACCriterionSet_iff μ).mp hμ m k hm hk
      have hℓposR : 0 < (ℓ : ℝ) := by
        exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hℓ)
      have hsmallB : volume B < ENNReal.ofReal (1 / (ℓ : ℝ)) := by
        rw [hvolB]
        exact ENNReal.ofReal_pos.mpr (one_div_pos.mpr hℓposR)
      obtain ⟨U, hBU, hUopen, hUvol⟩ :=
        Set.exists_isOpen_lt_of_lt B (ENNReal.ofReal (1 / (ℓ : ℝ))) hsmallB
      let O := U ∩ Set.Ioo (-(m : ℝ)) (m : ℝ)
      have hOopen : IsOpen O := hUopen.inter isOpen_Ioo
      have hBO : B ⊆ O := by
        intro x hx
        exact ⟨hBU hx, hx.2⟩
      have hOI : O ⊆ Set.Ioo (-(m : ℝ)) (m : ℝ) := Set.inter_subset_right
      have hOvol : volume O < ENNReal.ofReal (1 / (ℓ : ℝ)) :=
        (measure_mono Set.inter_subset_left).trans_lt hUvol
      have hμO := localPositiveMeasure_open_le_of_rationalSmallCriterion
        μ m k ℓ hcrit O hOopen hOI hOvol
      exact (measure_mono hBO).trans hμO
    have hBzero : μ.1 B = 0 := by
      apply le_antisymm
      · apply ENNReal.le_of_forall_pos_le_add
        intro ε hε _
        have hεreal : 0 < (ε : ℝ) := by exact_mod_cast hε
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hεreal
        let k : ℕ := n + 1
        have hk : 1 ≤ k := by dsimp [k]; omega
        have hstrict : ENNReal.ofReal (1 / (k : ℝ)) < (ε : ENNReal) := by
          rw [ENNReal.ofReal_lt_coe_iff (by positivity)]
          simpa [k] using hn
        simpa using ((hbound k hk).trans_lt hstrict).le
      · exact bot_le
    simpa [B] using hBzero
  have hAeq : A = ⋃ m : ℕ, A ∩ Set.Ioo (-(m : ℝ)) (m : ℝ) := by
    ext x
    constructor
    · intro hxA
      obtain ⟨m, hmx⟩ := exists_nat_gt |x|
      have hxm : x ∈ Set.Ioo (-(m : ℝ)) (m : ℝ) := by
        exact abs_lt.mp (by exact_mod_cast hmx)
      exact Set.mem_iUnion.mpr ⟨m, ⟨hxA, hxm⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨m, hx⟩
      exact hx.1
  rw [hAeq, measure_iUnion_null_iff]
  intro m
  by_cases hm : 1 ≤ m
  · exact hboundedNull m hm
  · have hm0 : m = 0 := by omega
    subst m
    simp

theorem localPositiveMeasure_absolutelyContinuous_iff_rationalSmallCriterion
    (μ : LocalPositiveMeasure) :
    μ.1 ≪ (volume : Measure ℝ) ↔ μ ∈ rationalACCriterionSet := by
  constructor
  · intro hμ
    exact (mem_rationalACCriterionSet_iff μ).mpr fun m k hm hk =>
      let ⟨ℓ, hℓ, hcrit⟩ := absolutelyContinuous_implies_rationalSmallSetCriterion μ hμ m k hm hk
      ⟨ℓ, hℓ, hcrit⟩
  · exact rationalSmallSetCriterion_implies_absolutelyContinuous μ

end NlsGge.InfiniteVolume.Probability
