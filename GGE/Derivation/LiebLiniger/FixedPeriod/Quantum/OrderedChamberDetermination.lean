import LiebLiniger.FixedPeriod.Quantum.OrderedCoordinateDTerm
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! The concrete last local normalization step for Q1-016: a.e. agreement on
the increasing chamber determines an actual symmetric sector operator. The
collision set is proved null for the original unnormalized interval measure,
and no operator equality is assumed. Coordinate reversal is a genuine measure-
preserving permutation. UNCOMPILED author candidate. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace LiebLiniger.FixedPeriod.Quantum

private theorem exists_increasing_coordinate_permutation {n : ℕ}
    (x : Fin n → ℝ) (hx : Function.Injective x) :
    ∃ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) := by
  classical
  let s : Finset ℝ := Finset.univ.image x
  have hc : s.card = n := by
    dsimp only [s]
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin]
  let e : Fin n ≃ s := Equiv.ofBijective
    (fun i => ⟨x i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j hij => hx (congrArg Subtype.val hij), by
      intro z
      obtain ⟨i, hi, hiz⟩ := Finset.mem_image.mp z.property
      exact ⟨i, Subtype.ext hiz⟩⟩
  let o : Fin n ≃o s := s.orderIsoOfFin hc
  let σ : Equiv.Perm (Fin n) := o.toEquiv.trans e.symm
  refine ⟨σ, ?_⟩
  have hsort : x ∘ σ = fun i => (o i : ℝ) := by
    funext i
    exact congrArg Subtype.val (e.apply_symm_apply (o i))
  rw [hsort]
  exact (s.orderEmbOfFin hc).strictMono

/-- Almost every tuple for any nonatomic sigma-finite real measure has distinct
coordinates. No probability normalization, n>0, or positive-mass premise is used. -/
theorem ae_injective_real_coordinates (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (n : ℕ) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), Function.Injective x := by
  induction n with
  | zero => exact Filter.Eventually.of_forall fun x => Function.injective_of_subsingleton x
  | succ n ih =>
    let ν := Measure.pi fun _ : Fin n => μ
    let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
    have hy : ∀ᵐ z : ℝ × (Fin n → ℝ) ∂μ.prod ν, Function.Injective z.2 :=
      Measure.quasiMeasurePreserving_snd.ae ih
    have hcross : ∀ᵐ z : ℝ × (Fin n → ℝ) ∂μ.prod ν,
        ∀ j : Fin n, z.1 ≠ z.2 j := by
      apply Filter.eventually_all.mpr
      intro j
      apply (Measure.ae_prod_iff_ae_ae (by measurability)).mpr
      exact Filter.Eventually.of_forall fun t =>
        (Measure.ae_eval_ne (fun _ : Fin n => μ) j t).mono fun y hyt => Ne.symm hyt
    have he : ∀ᵐ z : ℝ × (Fin n → ℝ) ∂μ.prod ν, Function.Injective (E.symm z) := by
      filter_upwards [hy, hcross] with z hz hyz
      have hcons : Function.Injective (Fin.cons z.1 z.2) :=
        Fin.cons_injective_of_injective (by
          rintro ⟨j, hj⟩
          exact hyz j hj.symm) hz
      simpa only [E, MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv, Fin.insertNth_zero, Fin.zero_succAbove, Equiv.coe_fn_mk,
        cast_eq] using hcons
    have hp := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => μ) (0 : Fin (n + 1))).quasiMeasurePreserving.ae he
    simpa only [E, MeasurableEquiv.symm_apply_apply] using hp

/-- Two genuine globally symmetric functions which agree almost everywhere on
the increasing chamber agree almost everywhere on the whole finite product.
The shared measure is retained literally, including the empty product. -/
theorem ae_eq_of_ordered_chamber_real (μ : Measure ℝ) [SigmaFinite μ]
    [NullSingletonClass μ] (n : ℕ) (f g : (Fin n → ℝ) → ℂ)
    (hf : ∀ σ : Equiv.Perm (Fin n), ∀ x, f (x ∘ σ) = f x)
    (hg : ∀ σ : Equiv.Perm (Fin n), ∀ x, g (x ∘ σ) = g x)
    (hordered : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ), StrictMono x → f x = g x) :
    f =ᵐ[Measure.pi fun _ : Fin n => μ] g := by
  have hp : ∀ᵐ x ∂(Measure.pi fun _ : Fin n => μ),
      ∀ σ : Equiv.Perm (Fin n), StrictMono (x ∘ σ) → f (x ∘ σ) = g (x ∘ σ) := by
    apply Filter.eventually_all.mpr
    intro σ
    have h := (coordinatePermutation_measurePreserving μ σ).quasiMeasurePreserving.ae hordered
    exact h.mono fun x hx => by
      have he : coordinatePermutation σ x = x ∘ σ := by
        funext i
        exact coordinatePermutation_apply σ x i
      simpa only [he] using hx
  filter_upwards [hp, ae_injective_real_coordinates μ n] with x hx hxi
  obtain ⟨σ, hσ⟩ := exists_increasing_coordinate_permutation x hxi
  simpa only [hf σ x, hg σ x] using hx σ hσ

/-- A genuine completed symmetric interval vector is determined by its
constructed representative on the increasing physical chamber. -/
theorem symmetricIntervalSector_eq_of_ordered_chamber (L : ℝ) (n : ℕ)
    (u v : SymmetricSector (transferIntervalMeasure L) n)
    (huv : ∀ᵐ x ∂transferCoordinateMeasure L n, StrictMono x →
      symmetricSectorRepresentative (transferIntervalMeasure L) n u x =
        symmetricSectorRepresentative (transferIntervalMeasure L) n v x) : u = v := by
  apply Subtype.ext
  apply Lp.ext
  letI : NullSingletonClass (transferIntervalMeasure L) := by
    change NullSingletonClass ((volume : Measure ℝ).restrict (Set.Icc (-L / 2) (L / 2)))
    infer_instance
  have h := ae_eq_of_ordered_chamber_real (transferIntervalMeasure L) n
    (symmetricSectorRepresentative (transferIntervalMeasure L) n u)
    (symmetricSectorRepresentative (transferIntervalMeasure L) n v)
    (symmetricSectorRepresentative_permutation (transferIntervalMeasure L) n u)
    (symmetricSectorRepresentative_permutation (transferIntervalMeasure L) n v) huv
  filter_upwards [h, symmetricSectorRepresentative_ae (transferIntervalMeasure L) n u,
    symmetricSectorRepresentative_ae (transferIntervalMeasure L) n v] with x hx hu hv
  exact hu.symm.trans (hx.trans hv)

/-- Equality on the actual increasing interval chamber determines equality of
bounded operators on the SAME physical mass-L circle sector. This is the
extensionality theorem needed to land an independently realized transfer formula;
the actual external transfer operator is not manufactured by this declaration. -/
theorem physicalSectorOperator_eq_of_ordered_chamber (L : ℝ) [Fact (0 < L)]
    (n : ℕ) (A B : SymmetricSector (volume : Measure (AddCircle L)) n →L[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) n)
    (hAB : ∀ f : SymmetricSector (volume : Measure (AddCircle L)) n,
      ∀ᵐ x ∂transferCoordinateMeasure L n, StrictMono x →
        physicalTransferWavefunction L n (A f) x = physicalTransferWavefunction L n (B f) x) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro f
  apply (circleIntervalSymmetricSectorEquiv L n).injective
  exact symmetricIntervalSector_eq_of_ordered_chamber L n _ _ (hAB f)

/-- The imported decreasing chamber is the increasing chamber after reversal.
This is a permutation of coordinates, not a spatial reflection x↦−x, so neither
endpoints nor the physical x−y phase change sign. -/
theorem strictAnti_coordinate_reverse_iff (n : ℕ) (x : Fin n → ℝ) :
    StrictAnti (x ∘ Fin.rev) ↔ StrictMono x := by
  constructor
  · intro hx i j hij
    have h := hx (Fin.rev_lt_rev.mpr hij)
    simpa only [Function.comp_apply, Fin.rev_rev] using h
  · intro hx i j hij
    exact hx (Fin.rev_lt_rev.mpr hij)

/-- Reversing the chamber preserves the literal physical product measure. -/
theorem coordinateReverse_measurePreserving (L : ℝ) (n : ℕ) :
    MeasurePreserving (fun x : Fin n → ℝ => x ∘ Fin.rev)
      (transferCoordinateMeasure L n) (transferCoordinateMeasure L n) := by
  have h := coordinatePermutation_measurePreserving (transferIntervalMeasure L)
    (Fin.revPerm (n := n))
  have he : (fun x : Fin n → ℝ => x ∘ Fin.rev) = coordinatePermutation Fin.revPerm := by
    funext x i
    exact (coordinatePermutation_apply Fin.revPerm x i).symm
  rw [he]
  exact h
end LiebLiniger.FixedPeriod.Quantum
