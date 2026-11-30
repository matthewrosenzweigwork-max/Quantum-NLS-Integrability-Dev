import NlsGge.InfiniteVolume.PositiveEnergy.PolarizedBound

/-!
# MO-15 (W6c, part 3): the derivative of the finite-plane localized remainder (trigonometric multiplier)

For a finite Fourier plane with coefficient family `γ + t η` and a trigonometric-polynomial multiplier,
`|d/dt R_j|_{t=0}| ≤ ∑_{n0,b} polBound`, the slot-polarized word majorant.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff Classical

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol
open NlsGge.InfiniteVolume.PositiveEnergy.OffDiag

noncomputable section

variable {ι κ : Type*}

/-- the polarized majorant for seed mode `n0` and multiplier mode `(qb, w)` -/
def polBound [Fintype ι] (L : ℝ) (γ η : ι → ℂ) (ξ : ι → ℝ) (qb w : ℝ) (j : ℕ) (n0 : ι) : ℝ :=
  ∑ k ∈ Finset.Icc 1 j, ∑ p : Paths k, ∑ lab : Fin (2 * k) → ι, ∑ i₀ : Fin (2 * k + 2),
    polSector L ξ qb w j k p n0 lab (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀)

section
variable [Fintype ι]

/-- the word pair admits a certified triple -/
def HasTriple (j : ℕ) (x : (Fin j → Letter ι) × (Fin j → Letter ι)) : Prop :=
  ∃ k, offLen x = 2 * k ∧ ∃ (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k))),
    v ∈ words j k ∧ ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1 ∧
      ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2

theorem wordTerm_aff_zero_of_not (L : ℝ) (γ η : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (j : ℕ)
    (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι)) (hx : ¬ HasTriple j x) (t : ℝ) :
    wordTerm L (aff γ η t) ξ d qφ j n0 b x = 0 := by
  by_contra h
  obtain ⟨⟨k, hk⟩, h2⟩ := triple_of_ne_zero L (aff γ η t) ξ d qφ j n0 b x h
  exact hx ⟨k, hk, h2 k hk⟩

theorem wordTerm_aff_hasDerivAt {L : ℝ} (hL : 0 ≤ L) (γ η : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι))
    {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι) (v : Fin (2 * j) → Option (Fin (2 * k)))
    (hv : v ∈ words j k) (e1 : ((List.ofFn v).take j).map (toLetter p lab) = List.ofFn x.1)
    (e2 : ((List.ofFn v).drop j).map (toLetter p lab) = List.ofFn x.2) :
    ∃ D : ℂ, HasDerivAt (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) D 0 ∧
      ‖D‖ ≤ L * ‖d b‖ * |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| *
        ∑ i₀ : Fin (2 * k + 2), slotG ξ (qφ b) n0 p lab
          (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) := by
  obtain ⟨D, hD, hb⟩ := tripleTerm'_hasDerivAt hL γ η ξ d qφ b n0 p lab v
  refine ⟨D, ?_, hb⟩
  have : (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) =
      fun t : ℝ => tripleTerm' L (aff γ η t) ξ d qφ b n0 p lab v :=
    funext fun t => wordTerm_eq_tripleTerm' L (aff γ η t) ξ d qφ b n0 p lab v hv x e1 e2
  rw [this]; exact hD

theorem wordTerm_aff_differentiableAt {L : ℝ} (hL : 0 ≤ L) (γ η : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι)) :
    DifferentiableAt ℝ (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0 := by
  by_cases hx : HasTriple j x
  · obtain ⟨k, -, p, lab, v, hv, e1, e2⟩ := hx
    obtain ⟨D, hD, -⟩ := wordTerm_aff_hasDerivAt hL γ η ξ d qφ j n0 b x p lab v hv e1 e2
    exact hD.differentiableAt
  · have : (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) = fun _ => 0 :=
      funext fun t => wordTerm_aff_zero_of_not L γ η ξ d qφ j n0 b x hx t
    rw [this]; exact differentiableAt_const _

theorem deriv_wordTerm_zero_of_not {L : ℝ} (γ η : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) (x : (Fin j → Letter ι) × (Fin j → Letter ι))
    (hx : ¬ HasTriple j x) :
    deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0 = 0 := by
  have : (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) = fun _ => 0 :=
    funext fun t => wordTerm_aff_zero_of_not L γ η ξ d qφ j n0 b x hx t
  rw [this]; simp

theorem alphaPol_nonneg (γ η : ι → ℂ) {N : ℕ} (i₀ : Fin N) (i : Fin N) (n : ι) :
    0 ≤ alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀ i n := by
  unfold alphaPol; split_ifs <;> exact norm_nonneg _

theorem slotG_nonneg (ξ : ι → ℝ) (qb : ℝ) (n0 : ι) {k : ℕ} (p : Paths k) (lab : Fin (2 * k) → ι)
    (α : Fin (2 * k + 2) → ι → ℝ) (hα : ∀ i n, 0 ≤ α i n) : 0 ≤ slotG ξ qb n0 p lab α := by
  unfold slotG
  refine mul_nonneg (mul_nonneg (hα _ _) (Finset.prod_nonneg fun r _ => hα _ _))
    (Finset.sum_nonneg fun n _ => ?_)
  split_ifs
  · exact hα _ _
  · exact le_rfl

/-- fibre-sum bound of the derivative moduli of the off-diagonal word terms for fixed `(n0, b)` -/
theorem deriv_offdiag_sum_bound {L : ℝ} (hL : 0 ≤ L) (γ η : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ)
    (qφ : κ → ℝ) (j : ℕ) (n0 : ι) (b : κ) :
    ∑ x ∈ Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
      ‖deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0‖ ≤
      polBound L γ η ξ (qφ b) ‖d b‖ j n0 := by
  set E := Finset.univ.filter (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x)
  set S := E.filter (fun x => HasTriple j x) with hS
  have h1 : ∑ x ∈ E, ‖deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0‖ =
      ∑ x ∈ S, ‖deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0‖ := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro x hx hxS
    have : ¬ HasTriple j x := fun h => hxS (Finset.mem_filter.mpr ⟨hx, h⟩)
    rw [deriv_wordTerm_zero_of_not γ η ξ d qφ j n0 b x this]; simp
  have hmaps : ∀ x ∈ S, offLen x / 2 ∈ Finset.Icc 1 j := by
    intro x hx
    obtain ⟨hxE, k, hk, -⟩ := Finset.mem_filter.mp hx
    have hpos := (Finset.mem_filter.mp hxE).2
    have hle := offLen_le x
    rw [Finset.mem_Icc]
    omega
  rw [h1, ← Finset.sum_fiberwise_of_maps_to hmaps]
  unfold polBound
  refine Finset.sum_le_sum fun k hk => ?_
  have hk1 := (Finset.mem_Icc.mp hk).1
  have hk2 := (Finset.mem_Icc.mp hk).2
  set Gf : Paths k → (Fin (2 * k) → ι) → (Fin (2 * j) → Option (Fin (2 * k))) → ℝ :=
    fun p lab v => L * ‖d b‖ * |midMultiplier (qφ b) (grade p) (xiOf ξ n0 p lab) v| *
      ∑ i₀ : Fin (2 * k + 2), slotG ξ (qφ b) n0 p lab
        (alphaPol (fun n => ‖γ n‖) (fun n => ‖η n‖) i₀) with hGf
  have hGnn : ∀ p lab v, 0 ≤ Gf p lab v := fun p lab v =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i₀ _ =>
      slotG_nonneg ξ _ n0 p lab _ (fun i n => alphaPol_nonneg γ η i₀ i n))
  have hfib := sum_fiber_le (j := j) (k := k)
    (S.filter (fun x => offLen x / 2 = k))
    (fun x => ‖deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0‖) Gf hGnn
    (fun x hx => by
      obtain ⟨hxS, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨-, k', hk', p, lab, v, hv, e1, e2⟩ := Finset.mem_filter.mp hxS
      have : k' = k := by omega
      subst this
      exact ⟨p, lab, v, hv, e1, e2⟩)
    (fun x p lab v hv e1 e2 => by
      obtain ⟨D, hD, hb⟩ := wordTerm_aff_hasDerivAt hL γ η ξ d qφ j n0 b x p lab v hv e1 e2
      rw [hD.deriv]
      exact hb)
  refine hfib.trans ?_
  refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun lab _ => ?_
  simp only [hGf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i₀ _ => ?_
  exact sum_words_slot_le L hL ξ (qφ b) ‖d b‖ (norm_nonneg _) n0 hk1 hk2 p lab _
    (fun i n => alphaPol_nonneg γ η i₀ i n)

/-- **finite-plane derivative bound, trigonometric multiplier** -/
theorem finite_plane_deriv_le [Fintype κ] {L : ℝ} (hL : 0 < L) (γ η : ι → ℂ) (ξ : ι → ℝ)
    (hξ : ∀ n, OnLattice L (ξ n)) (d : κ → ℂ) (qφ : κ → ℝ) (hq : ∀ b, OnLattice L (qφ b))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφp : Function.Periodic φ L)
    (hφd : ∀ x, (φ x : ℂ) = ∑ b, d b * planeWave (qφ b) x) (j : ℕ) {g' : ℝ}
    (hg : HasDerivAt (fun t : ℝ =>
      NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries (aff γ η t) ξ)) g' 0) :
    |g'| ≤ ∑ n0 : ι, ∑ b : κ, polBound L γ η ξ (qφ b) ‖d b‖ j n0 := by
  have hcx : ∀ t : ℝ,
      ((NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries (aff γ η t) ξ) : ℝ) : ℂ) =
      ∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          wordTerm L (aff γ η t) ξ d qφ j n0 b x := fun t =>
    localizedRemainder_fourier_eq (aff γ η t) ξ d qφ hL hξ hq hφ hφp hφd j
  have h1 := hg.ofReal_comp
  have h2 : HasDerivAt (fun t : ℝ => ∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          wordTerm L (aff γ η t) ξ d qφ j n0 b x)
      (∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          deriv (fun t : ℝ => wordTerm L (aff γ η t) ξ d qφ j n0 b x) 0) 0 := by
    refine HasDerivAt.fun_sum fun n0 _ => HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun x _ => ?_
    exact (wordTerm_aff_differentiableAt hL.le γ η ξ d qφ j n0 b x).hasDerivAt
  have h1' : HasDerivAt (fun t : ℝ => ∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          wordTerm L (aff γ η t) ξ d qφ j n0 b x) (g' : ℂ) 0 := by
    have : (fun t : ℝ => ∑ n0 : ι, ∑ b : κ, ∑ x ∈ Finset.univ.filter
        (fun x : (Fin j → Letter ι) × (Fin j → Letter ι) => 0 < offLen x),
          wordTerm L (aff γ η t) ξ d qφ j n0 b x) = fun t : ℝ =>
        ((NlsGge.InfiniteVolume.PositiveEnergy.localizedRemainder j φ L (fourierSeries (aff γ η t) ξ) : ℝ) : ℂ) :=
      funext fun t => (hcx t).symm
    rw [this]; exact h1
  have heq := h1'.unique h2
  have hnorm : |g'| = ‖(g' : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, heq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n0 _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (norm_sum_le _ _).trans ?_
  exact deriv_offdiag_sum_bound hL.le γ η ξ d qφ j n0 b

end

end

end FourierWords
end NlsGge.Hierarchy.Positive
