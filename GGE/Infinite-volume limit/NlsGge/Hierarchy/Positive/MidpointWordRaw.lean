import NlsGge.Hierarchy.Positive.MidpointWordMajorant

/-!
# MO-15 helper: the midpoint word identity without the momentum constraint

`midWordAction q (grade p) xi v 0 x = midMultiplier q (grade p) xi v * e^{i(suffix_{2k} + q)x}` for
arbitrary frequencies `xi` (the momentum-balanced form is `midWord_identity`).
-/

set_option autoImplicit false

namespace NlsGge.Hierarchy.Positive
namespace WordSymbol

open DerivativePlacement

theorem midWordAction_raw {j k : ℕ} (q : ℝ) (xi : ℕ → ℝ) (p : Paths k)
    (v : Fin (2 * j) → Option (Fin (2 * k))) (hv : v ∈ words j k) (x : ℝ) :
    midWordAction q (grade p) xi v 0 x =
      (midMultiplier q (grade p) xi v : ℂ) * planeWave (suffixFrequency xi (2 * k) + q) x := by
  obtain ⟨t1, ht1, h1, h2⟩ := midWord_split v hv
  have hseed : (fun m x => if m = 0 then planeWave (xi 0) x else (0 : ℂ)) =
      pureWave (grade p 0) 1 (suffixFrequency xi 0 + 0) := by
    funext m x
    simp [pureWave, grade_zero p, suffixFrequency_zero]
  obtain ⟨c1, hc1, ha1⟩ := foldl_action_pureWave_shift (grade p) xi 0
    (grade_step p) ((List.ofFn v).take j) 0 t1 1 h1
  obtain ⟨c2, hc2, ha2⟩ := foldl_action_pureWave_shift (grade p) xi q
    (grade_step p) ((List.ofFn v).drop j) t1 (2 * k - t1) c1 (by simpa using h2)
  have hmid : midWordAction q (grade p) xi v =
      ((List.ofFn v).drop j).foldl (fun h letter => letterAction (grade p) xi letter h)
        (pureWave (grade p t1) c1 (suffixFrequency xi t1 + q)) := by
    unfold midWordAction
    rw [hseed, ha1]
    have hq : (fun m x => planeWave q x *
        pureWave (grade p (0 + t1)) c1 (suffixFrequency xi (0 + t1) + 0) m x) =
        pureWave (grade p t1) c1 (suffixFrequency xi t1 + q) := by
      simpa only [zero_add, add_zero] using
        planeWave_mul_pureWave q (grade p t1) c1 (suffixFrequency xi t1)
    rw [hq]
  have hmult : midMultiplier q (grade p) xi v = c2 := by
    unfold midMultiplier
    rw [hc1]
    simp only [zero_add]
    rw [hc2]
  have h2k : t1 + (2 * k - t1) = 2 * k := by omega
  rw [hmid, ha2, h2k, hmult, grade_end p]
  simp only [pureWave, if_true]

end WordSymbol
end NlsGge.Hierarchy.Positive
