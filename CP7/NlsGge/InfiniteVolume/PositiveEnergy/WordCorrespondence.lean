import NlsGge.InfiniteVolume.PositiveEnergy.WaveIntegrals
import NlsGge.Hierarchy.Positive.MidpointWordRaw

/-!
# MO-15 adapters (A2, E1, operator part): labelled letter words versus the certified carrier

Proof-internal helper of `thm:MO-15`.  A (path `p`, raw word `v`, labels `lab`) triple of the certified
carrier determines a word of `Letter ι`; the fold of `letterOp` along it equals a scalar multiple of
the certified `midWordAction`.
-/

set_option autoImplicit false
open scoped ComplexConjugate ContDiff

namespace NlsGge.Hierarchy.Positive
namespace FourierWords

open DerivativePlacement WordSymbol

noncomputable section

theorem letterAction_smul {k : ℕ} (grade : ℕ → ℕ) (xi : ℕ → ℝ) (o : Option (Fin (2 * k)))
    (a : ℂ) (h : GradedField) :
    letterAction grade xi o (fun m x => a * h m x) =
      fun m x => a * letterAction grade xi o h m x := by
  funext m x
  rcases o with _ | r
  · simp only [letterAction]
    rw [show (fun y => a * h m y) = fun y => a * h m y from rfl, deriv_const_mul_field']
    ring
  · simp only [letterAction]
    split_ifs
    · cases m <;> simp [Hierarchy.Positive.lowerGrade] <;> ring
    · ring

variable {ι : Type*} {k : ℕ}

/-- up step at path position `r` -/
def upAt (p : Paths k) (r : ℕ) : Bool := decide (grade p (r + 1) = grade p r + 1)

/-- signed frequencies of the labelled word -/
def xiOf (ξ : ι → ℝ) (n0 : ι) (p : Paths k) (lab : Fin (2 * k) → ι) (t : ℕ) : ℝ :=
  if t = 0 then ξ n0 else
    if h : t - 1 < 2 * k then
      (if upAt p (t - 1) then ξ (lab ⟨t - 1, h⟩) else -ξ (lab ⟨t - 1, h⟩)) else 0

def toLetter (p : Paths k) (lab : Fin (2 * k) → ι) : Option (Fin (2 * k)) → Letter ι :=
  Option.map fun r => (lab r, upAt p r.val)

def coefOf (c : ι → ℂ) (p : Paths k) (lab : Fin (2 * k) → ι) : Option (Fin (2 * k)) → ℂ
  | none => 1
  | some r => if upAt p r.val then c (lab r) else conj (c (lab r))

theorem letterOp_toLetter (c : ι → ℂ) (ξ : ι → ℝ) (n0 : ι) (p : Paths k) (lab : Fin (2 * k) → ι)
    (o : Option (Fin (2 * k))) (h : GradedField) :
    letterOp c ξ (toLetter p lab o) h =
      fun m x => coefOf c p lab o * letterAction (grade p) (xiOf ξ n0 p lab) o h m x := by
  funext m x
  rcases o with _ | r
  · simp [toLetter, letterOp, coefOf, letterAction, diagOp]
  · have hx : xiOf ξ n0 p lab (r.val + 1) =
        if upAt p r.val then ξ (lab r) else -ξ (lab r) := by
      simp [xiOf, r.isLt]
    by_cases hu : grade p (r.val + 1) = grade p r.val + 1
    · have hb : upAt p r.val = true := by simp [upAt, hu]
      simp only [toLetter, Option.map_some, letterOp, coefOf, hb, if_true, letterAction, hu, upOp, hx]
    · have hb : upAt p r.val = false := by simp [upAt, hu]
      simp only [toLetter, Option.map_some, letterOp, coefOf, hb, letterAction, hu, downOp, hx]
      simp

theorem foldl_letterAction_smul (grade : ℕ → ℕ) (xi : ℕ → ℝ) (l : List (Option (Fin (2 * k))))
    (a : ℂ) (h : GradedField) :
    l.foldl (fun g o => letterAction grade xi o g) (fun m x => a * h m x) =
      fun m x => a * l.foldl (fun g o => letterAction grade xi o g) h m x := by
  induction l generalizing h with
  | nil => rfl
  | cons o l ih =>
      simp only [List.foldl_cons]
      rw [letterAction_smul, ih]

theorem foldl_toLetter (c : ι → ℂ) (ξ : ι → ℝ) (n0 : ι) (p : Paths k) (lab : Fin (2 * k) → ι)
    (l : List (Option (Fin (2 * k)))) (h : GradedField) :
    (l.map (toLetter p lab)).foldl (fun g a => letterOp c ξ a g) h =
      fun m x => (l.map (coefOf c p lab)).prod *
        l.foldl (fun g o => letterAction (grade p) (xiOf ξ n0 p lab) o g) h m x := by
  induction l generalizing h with
  | nil => funext m x; simp
  | cons o l ih =>
      simp only [List.map_cons, List.foldl_cons, List.prod_cons]
      rw [ih, letterOp_toLetter c ξ n0 p lab o h, foldl_letterAction_smul]
      funext m x
      ring

/-- The field produced by the labelled word of a certified triple, with the multiplier mode `b`
inserted at the midpoint, is a scalar multiple of the certified `midWordAction`. -/
theorem triple_word_field {κ : Type*} (c : ι → ℂ) (ξ : ι → ℝ) (d : κ → ℂ) (qφ : κ → ℝ) (b : κ)
    (n0 : ι) (p : Paths k) (lab : Fin (2 * k) → ι) {j : ℕ}
    (v : Fin (2 * j) → Option (Fin (2 * k))) :
    stWave (evalL c ξ (((List.ofFn v).drop j).map (toLetter p lab))
        (mulState d qφ b (evalL c ξ (((List.ofFn v).take j).map (toLetter p lab))
          (some (0, c n0, ξ n0))))) =
      fun m x => (c n0 * d b * ((List.ofFn v).map (coefOf c p lab)).prod) *
        midWordAction (qφ b) (grade p) (xiOf ξ n0 p lab) v m x := by
  have e1 := foldl_letterOp_stWave c ξ (((List.ofFn v).take j).map (toLetter p lab))
    (some (0, c n0, ξ n0))
  have hseed : stWave (some (0, c n0, ξ n0)) =
      fun m x => c n0 * (if m = 0 then planeWave (xiOf ξ n0 p lab 0) x else 0) := by
    funext m x
    by_cases hm : m = 0 <;> simp [stWave, cpw, hm, xiOf]
  rw [hseed, foldl_toLetter c ξ n0 p lab _ _] at e1
  rw [← foldl_letterOp_stWave c ξ _ (mulState d qφ b _), stWave_mulState, ← e1]
  have hf : (fun k_1 x => d b * planeWave (qφ b) x *
      (fun m x =>
        (List.map (coefOf c p lab) (List.take j (List.ofFn v))).prod *
          List.foldl (fun g o => letterAction (WordSymbol.grade p) (xiOf ξ n0 p lab) o g)
            (fun m x => c n0 * if m = 0 then planeWave (xiOf ξ n0 p lab 0) x else 0)
            (List.take j (List.ofFn v)) m x) k_1 x) =
      fun m x => (d b * c n0 * (List.map (coefOf c p lab) (List.take j (List.ofFn v))).prod) *
        (planeWave (qφ b) x *
          List.foldl (fun g o => letterAction (WordSymbol.grade p) (xiOf ξ n0 p lab) o g)
            (fun m x => if m = 0 then planeWave (xiOf ξ n0 p lab 0) x else 0)
            (List.take j (List.ofFn v)) m x) := by
    funext m x
    simp only []
    rw [foldl_letterAction_smul]
    ring
  rw [hf, foldl_toLetter c ξ n0 p lab _ _, foldl_letterAction_smul]
  have hp : (List.map (coefOf c p lab) (List.ofFn v)).prod =
      (List.map (coefOf c p lab) (List.take j (List.ofFn v))).prod *
        (List.map (coefOf c p lab) (List.drop j (List.ofFn v))).prod := by
    rw [← List.prod_append, ← List.map_append, List.take_append_drop]
  funext m x
  rw [hp]
  unfold midWordAction
  ring

end

end FourierWords
end NlsGge.Hierarchy.Positive
