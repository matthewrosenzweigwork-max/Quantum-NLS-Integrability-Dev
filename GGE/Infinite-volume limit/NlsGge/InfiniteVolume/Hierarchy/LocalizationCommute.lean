import Mathlib

/-! CP7 HI-14 (static): commutation of `∂_t` and `∂_x^k` for a jointly smooth function on `(c,d) × ℝ` (Schwarz on the open set).
If `U` is `C^∞` on `Ioo c d ×ˢ univ` and `∂_t U = V`, then `∂_t ∂_x^k U = ∂_x^k V`. -/
set_option autoImplicit false
noncomputable section
open Set
open scoped ContDiff
namespace NlsGge.InfiniteVolume.Hierarchy

/-- partial derivatives of a function on `ℝ × ℝ` -/
def pDx (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ H p (0, 1)
def pDs (H : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := fderiv ℝ H p (1, 0)

variable {S : Set (ℝ × ℝ)}

theorem contDiffOn_pD (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun p => fderiv ℝ H p v) S := by
  have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ H p) S := hH.fderiv_of_isOpen hS (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn h1

theorem hasFDerivAt_pD (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) {p : ℝ × ℝ} (hp : p ∈ S)
    (v w : ℝ × ℝ) :
    fderiv ℝ (fun y => fderiv ℝ H y v) p w = fderiv ℝ (fderiv ℝ H) p w v := by
  have h1 : ContDiffOn ℝ ∞ (fun p => fderiv ℝ H p) S := hH.fderiv_of_isOpen hS (by simp)
  have hd : DifferentiableAt ℝ (fun p => fderiv ℝ H p) p :=
    (h1.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have := (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p hd.hasFDerivAt
  rw [show (fun y => fderiv ℝ H y v) = (ContinuousLinearMap.apply ℝ ℂ v) ∘ (fun y => fderiv ℝ H y) from rfl]
  rw [this.fderiv]
  rfl

/-- Schwarz: `∂_s ∂_x H = ∂_x ∂_s H` on an open set where `H` is smooth. -/
theorem schwarz_pD (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) {p : ℝ × ℝ} (hp : p ∈ S) :
    pDs (pDx H) p = pDx (pDs H) p := by
  unfold pDs pDx
  rw [hasFDerivAt_pD hS hH hp, hasFDerivAt_pD hS hH hp]
  have hsym : (fderiv ℝ (fderiv ℝ H) p) (1, 0) (0, 1) = (fderiv ℝ (fderiv ℝ H) p) (0, 1) (1, 0) :=
    ((hH.contDiffAt (hS.mem_nhds hp)).isSymmSndFDerivAt (by simp [minSmoothness])) (1, 0) (0, 1)
  exact hsym.symm ▸ rfl

theorem pDx_eq (H : ℝ × ℝ → ℂ) : pDx H = fun p => fderiv ℝ H p (0, 1) := rfl
theorem pDs_eq (H : ℝ × ℝ → ℂ) : pDs H = fun p => fderiv ℝ H p (1, 0) := rfl

theorem contDiffOn_pDx (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) : ContDiffOn ℝ ∞ (pDx H) S :=
  contDiffOn_pD hS hH (0, 1)

theorem contDiffOn_pDs (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) : ContDiffOn ℝ ∞ (pDs H) S :=
  contDiffOn_pD hS hH (1, 0)

theorem contDiffOn_pDx_iter (hS : IsOpen S) {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H S) (k : ℕ) :
    ContDiffOn ℝ ∞ (pDx^[k] H) S := by
  induction k generalizing H with
  | zero => simpa using hH
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih (contDiffOn_pDx hS hH)

theorem iteratedDeriv_slice {c d : ℝ} {H : ℝ × ℝ → ℂ} (hH : ContDiffOn ℝ ∞ H (Ioo c d ×ˢ univ)) {s : ℝ}
    (hs : s ∈ Ioo c d) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y => H (s, y)) x = (pDx^[k] H) (s, x) := by
  have hS : IsOpen (Ioo c d ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  induction k generalizing H x with
  | zero => simp
  | succ k ih =>
    have hd : deriv (fun y => H (s, y)) = fun y => pDx H (s, y) := by
      funext y
      have hmem : (s, y) ∈ Ioo c d ×ˢ (univ : Set ℝ) := ⟨hs, mem_univ _⟩
      have hdiff : DifferentiableAt ℝ H (s, y) :=
        (hH.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp)
      have hline : HasDerivAt (fun y' : ℝ => ((s, y') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) y :=
        (hasDerivAt_const y s).prodMk (hasDerivAt_id y)
      exact (hdiff.hasFDerivAt.comp_hasDerivAt y hline).deriv
    rw [iteratedDeriv_succ', hd, ih (contDiffOn_pDx hS hH) x, Function.iterate_succ_apply]

theorem time_spatial_commute {c d : ℝ} (U V : ℝ → ℝ → ℂ)
    (hU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => U p.1 p.2) (Ioo c d ×ˢ univ))
    (hV : ∀ t ∈ Ioo c d, ∀ x : ℝ, HasDerivAt (fun s => U s x) (V t x) t) (k : ℕ) :
    ∀ t ∈ Ioo c d, ∀ x : ℝ, HasDerivAt (fun s => iteratedDeriv k (U s) x) (iteratedDeriv k (V t) x) t := by
  have hS : IsOpen (Ioo c d ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  set S : Set (ℝ × ℝ) := Ioo c d ×ˢ univ with hSdef
  set F : ℝ × ℝ → ℂ := fun p => U p.1 p.2 with hF
  have hmem : ∀ t ∈ Ioo c d, ∀ x : ℝ, (t, x) ∈ S := fun t ht x => ⟨ht, mem_univ _⟩
  have hDs : ∀ p ∈ S, pDs F p = V p.1 p.2 := by
    intro p hp
    have hdiff : DifferentiableAt ℝ F p := (hU.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => ((s, p.2) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have h1 : HasDerivAt (F ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (fderiv ℝ F p (1, 0)) p.1 :=
      (show HasFDerivAt F (fderiv ℝ F (p.1, p.2)) (p.1, p.2) from hdiff.hasFDerivAt).comp_hasDerivAt
        (f := fun s : ℝ => ((s, p.2) : ℝ × ℝ)) p.1 hline
    have h2 : HasDerivAt (F ∘ fun s : ℝ => ((s, p.2) : ℝ × ℝ)) (V p.1 p.2) p.1 := hV p.1 hp.1 p.2
    exact h1.unique h2
  have hKeq : ∀ k : ℕ, ∀ p ∈ S, pDs (pDx^[k] F) p = (pDx^[k] (pDs F)) p := by
    intro k
    induction k with
    | zero => intro p hp; rfl
    | succ k ih =>
      intro p hp
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hsm := contDiffOn_pDx_iter hS hU k
      rw [schwarz_pD hS hsm hp]
      have hev : pDs (pDx^[k] F) =ᶠ[nhds p] (pDx^[k] (pDs F)) :=
        Filter.eventually_of_mem (hS.mem_nhds hp) fun q hq => ih q hq
      simp only [pDx]
      rw [hev.fderiv_eq]
  intro t ht x
  have hp : (t, x) ∈ S := hmem t ht x
  have hsmk := contDiffOn_pDx_iter hS hU k
  have hdiffk : DifferentiableAt ℝ (pDx^[k] F) (t, x) :=
    (hsmk.contDiffAt (hS.mem_nhds hp)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s : ℝ => ((s, x) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have hder : HasDerivAt (fun s => (pDx^[k] F) (s, x)) (pDs (pDx^[k] F) (t, x)) t := by
    have h1 : HasDerivAt ((pDx^[k] F) ∘ fun s : ℝ => ((s, x) : ℝ × ℝ)) (fderiv ℝ (pDx^[k] F) (t, x) (1, 0)) t :=
      hdiffk.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => ((s, x) : ℝ × ℝ)) t hline
    exact h1
  have hfun : (fun s => iteratedDeriv k (U s) x) =ᶠ[nhds t] fun s => (pDx^[k] F) (s, x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact iteratedDeriv_slice hU hs k x
  have hrhs : iteratedDeriv k (V t) x = (pDx^[k] (pDs F)) (t, x) := by
    have hsmDs : ContDiffOn ℝ ∞ (pDs F) S := contDiffOn_pDs hS hU
    rw [← iteratedDeriv_slice hsmDs ht k x]
    congr 1
    funext y
    exact (hDs (t, y) (hmem t ht y)).symm
  rw [hrhs, ← hKeq k (t, x) hp]
  exact hder.congr_of_eventuallyEq hfun

#print axioms time_spatial_commute

end NlsGge.InfiniteVolume.Hierarchy
