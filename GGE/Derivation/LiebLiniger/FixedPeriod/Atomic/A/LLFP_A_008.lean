import LiebLiniger.FixedPeriod.Atomic.A.LLFP_A_008Wave
import LiebLiniger.FixedPeriod.Atomic.EXT.LLFP_EXT_CHARGES
import LiebLiniger.FixedPeriod.Spectral.FullWeight

/-!
LLFP-A-008 (exact candidate). *The contact wave is an exact two-root Bethe eigenvector.*

Statement: the normalized contact wave `ψ = C cos(k(r - L/2))` (`LLFP_A_007`: `contactSymmetricSector L k C`,
`2k tan(kL/2) = ε`, `k ∈ (0, π/L)`, `‖ψ‖ = 1`) lies in `D(H_{ε,L}^{(2)})` and `H ψ = 2k² ψ`
(`hamOpN L 2 ε`), is exactly the normalized Bethe vector `LLFPB5_G_psi` (= `LLFPB4_betheVec`) of the
accepted common Bethe basis at the symmetric label `I = (-1/2, 1/2)` (occupation block `p₁ = p₂ = 0`),
whose unique ordered roots are `(-k, k)`; its `Qhat_4` eigenvalue is `2k⁴` and its full `K` eigenvalue is
`2 ε W(k)`.

* `W = NlsGge.weight c`, `W(r) = ∑ⱼ (c j / (j!)^4) r^(2j)`, for any coefficient class `c` with
  `CoefficientBounds c` (`0 < c₋ ≤ c j ≤ c₊`).
* `Qhat_4 = LLFPExtChargeOp` (`j = 2`) and `Qhat_4` on Fock space: the accepted diagonal self-adjoint
  charge on the common Bethe basis (`llfp_ext_charges`).
* `K` is NOT an object of the accepted repo; it is defined here as the diagonal (maximal, self-adjoint)
  operator `LLFPExtDiag` of the SAME Fock Bethe basis `LLFPExtChargeFockBasis` with eigenvalue
  `ε ∑ₐ W(k_a(I))` (the empty sum on the vacuum gives eigenvalue `0`); self-adjointness, closedness
  and uniqueness among self-adjoint operators with these eigenvectors are the generic
  `LLFPExtDiag` theorems of `LLFP_EXT_CHARGES`.
* Phase: the Bethe vector `LLFPB4_betheVec` is exactly (phase `1`) the contact wave with `C > 0`
  (`A008.betheVec_eq_contact`).
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Real BigOperators LinearPMap lp
namespace LiebLiniger.FixedPeriod.A008
open LiebLiniger.FixedPeriod.Quantum LiebLiniger.FixedPeriod.EXT NlsGge NlsGge.Weights

/-- The symmetric ground label `I = (-1/2, 1/2)` of two particles (occupation block `p₁ = p₂ = 0`). -/
def groundLabel : LLFPB4_B5_AdmissibleLabels 2 :=
  ⟨![-1 / 2, 1 / 2], by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a
      · exact ⟨1, by norm_num⟩
      · exact ⟨2, by norm_num⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all <;> norm_num⟩

/-- The `K`-eigenvalue `ε ∑ₐ W(k_a(I))` of a Bethe label `I`; the empty sum gives `0` on the vacuum. -/
def kEigenvalue (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) {N : ℕ}
    (I : LLFPB4_B5_AdmissibleLabels N) : ℝ :=
  ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε I a)

/-- `K_{ε,W,L}` on the `N`-particle sector: diagonal operator of the Bethe basis. -/
def sectorK (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) (N : ℕ) :
    SymmetricSector (volume : Measure (AddCircle L)) N →ₗ.[ℂ]
      SymmetricSector (volume : Measure (AddCircle L)) N :=
  LLFPExtDiag (LLFPExtChargeBasis L ε hε N) (kEigenvalue L ε hε c)

/-- The full quantum exponent `K_{ε,W,L}` on Fock space: diagonal self-adjoint operator of the Fock
Bethe basis with eigenvalue `ε ∑ₐ W(k_a)` and vacuum eigenvalue `0`. -/
def fockK (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) :
    FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ] FockSpace (volume : Measure (AddCircle L)) :=
  LLFPExtDiag (LLFPExtChargeFockBasis L ε hε) (fun i => kEigenvalue L ε hε c i.2)

theorem eigen_transport {E : Type*} [AddCommGroup E] [Module ℂ E] {T : E →ₗ.[ℂ] E} {v w : E}
    {a b : ℂ} (h : v = w) (hab : a = b) (he : ∃ hv : v ∈ T.domain, T ⟨v, hv⟩ = a • v) :
    ∃ hw : w ∈ T.domain, T ⟨w, hw⟩ = b • w := by
  subst h; subst hab; exact he

theorem weight_neg (c : ℕ → ℝ) (r : ℝ) : weight c (-r) = weight c r := by
  simp only [weight, weightTerm, (even_two_mul _).neg_pow]

theorem groundLabel_roots (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (k : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hroot : 2 * k * Real.tan (k * L / 2) = ε) :
    LLFPB5_G_canonicalRoots L ε hε groundLabel = ![-k, k] := by
  have hL : 0 < L := Fact.out
  have hkpos : 0 < k := hk.1
  have hcp := cos_half_pos L k hk
  have htan : Real.tan (k * L / 2) = ε / (2 * k) := by
    rw [← hroot]; field_simp
  have harc : k * L / 2 = Real.arctan (ε / (2 * k)) := by
    rw [← htan, Real.arctan_tan]
    · have : 0 < k * L / 2 := by positivity
      linarith [Real.pi_pos]
    · have htpi : k * L / 2 < Real.pi / 2 := by
        have h := (lt_div_iff₀ hL).mp hk.2
        nlinarith
      exact htpi
  have hinv : Real.arctan (ε / (2 * k)) + Real.arctan (2 * k / ε) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (x := ε / (2 * k)) (by positivity)
    rw [inv_div] at this
    linarith
  have e0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have e1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hneg : Real.arctan ((-k - k) / ε) = -Real.arctan (2 * k / ε) := by
    rw [← Real.arctan_neg]; congr 1; ring
  have hpos : Real.arctan ((k - -k) / ε) = Real.arctan (2 * k / ε) := by
    congr 1; ring
  have hlog : LogBethe L ε groundLabel.val ![-k, k] := by
    intro a
    fin_cases a
    · show L * ![-k, k] 0 + 2 * ∑ b ∈ Finset.univ.erase (0 : Fin 2),
          Real.arctan ((![-k, k] 0 - ![-k, k] b) / ε) = 2 * Real.pi * ![-1 / 2, 1 / 2] 0
      rw [e0, Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hneg]
      linarith
    · show L * ![-k, k] 1 + 2 * ∑ b ∈ Finset.univ.erase (1 : Fin 2),
          Real.arctan ((![-k, k] 1 - ![-k, k] b) / ε) = 2 * Real.pi * ![-1 / 2, 1 / 2] 1
      rw [e1, Finset.sum_singleton]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hpos]
      linarith
  have hmono : StrictMono (![-k, k] : Fin 2 → ℝ) := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
  exact ((LLFPB5_G_canonicalRoots_spec L ε hε groundLabel).2.2 _ hmono hlog).symm

/-- The power sums of the ground-label roots `(-k, k)`: `∑ₐ k_a^(2j) = 2 k^(2j)`. -/
theorem sum_roots_pow (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (k : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hroot : 2 * k * Real.tan (k * L / 2) = ε) (j : ℕ) :
    ∑ a, (LLFPB5_G_canonicalRoots L ε hε groundLabel a) ^ (2 * j) = 2 * k ^ (2 * j) := by
  rw [groundLabel_roots L ε hε k hk hroot, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, (even_two_mul j).neg_pow]
  ring

theorem sum_weight (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) (k : ℝ)
    (hk : k ∈ Set.Ioo 0 (Real.pi / L)) (hroot : 2 * k * Real.tan (k * L / 2) = ε) :
    kEigenvalue L ε hε c groundLabel = 2 * ε * weight c k := by
  unfold kEigenvalue
  rw [groundLabel_roots L ε hε k hk hroot, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, weight_neg]
  ring

theorem kEigenvalue_vacuum (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ)
    (I : LLFPB4_B5_AdmissibleLabels 0) : kEigenvalue L ε hε c I = 0 := by
  simp [kEigenvalue]

end LiebLiniger.FixedPeriod.A008

namespace LiebLiniger.FixedPeriod.Quantum
open LiebLiniger.FixedPeriod.A008 LiebLiniger.FixedPeriod.EXT NlsGge NlsGge.Weights

/-- **LLFP-A-008.**  Fix `L > 0`, `ε > 0` and a coefficient class `c` (`0 < c₋ ≤ c j ≤ c₊`), `W = weight c`.
(1) A normalized contact wave exists: `k ∈ (0, π/L)` with `2k tan(kL/2) = ε`, amplitude `C > 0`,
`‖ψ_{k,C}‖ = 1` (`LLFP_A_007`).  (2) For every such normalized contact wave `ψ = contactSymmetricSector L k C`:
* `ψ ∈ D(H_{ε,L}^{(2)})` (`hamOpN L 2 ε`) and `H ψ = 2k² ψ`;
* the ground label `I = (-1/2, 1/2)` has unique ordered Bethe roots `(-k, k)` (so `LogBethe` holds for them) and
  the normalized Bethe vector with roots `-k, k` — both `LLFPB5_G_psi` of the accepted common Bethe basis and
  `LLFPB4_betheVec` — is exactly `ψ`;
* `Qhat_4 ψ = 2k⁴ ψ` (sector and Fock level; accepted `LLFPExtChargeOp`/`LLFPExtChargeFockOp`);
* `K ψ = 2 ε W(k) ψ`, `K` the diagonal self-adjoint closure on the same basis with eigenvalue `ε ∑ W(k_a)`
  (sector `sectorK 2` and Fock `fockK`); `fockK` is self-adjoint, is the only self-adjoint operator with the
  Bethe vectors as eigenvectors of eigenvalue `ε ∑ W(k_a)`, and has vacuum eigenvalue `0`; the series
  `∑ⱼ (c j/(j!)^4) k^(2j)` converges to `W(k)`. -/
theorem llfp_a_008 (L : ℝ) [Fact (0 < L)] (ε : ℝ) (hε : 0 < ε) {c : ℕ → ℝ} (hc : CoefficientBounds c) :
    (∃ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) ∧ 2 * k * Real.tan (k * L / 2) = ε ∧ 0 < C ∧
      ‖contactSymmetricSector L k C‖ = 1) ∧
    ∀ k C : ℝ, k ∈ Set.Ioo 0 (Real.pi / L) → 2 * k * Real.tan (k * L / 2) = ε → 0 < C →
      ‖contactSymmetricSector L k C‖ = 1 →
      (∃ hdom : contactSymmetricSector L k C ∈ (HamN.hamOpN L 2 ε hε.le).domain,
        HamN.hamOpN L 2 ε hε.le ⟨contactSymmetricSector L k C, hdom⟩ =
          ((2 * k ^ 2 : ℝ) : ℂ) • contactSymmetricSector L k C) ∧
      (LLFPB5_G_canonicalRoots L ε hε groundLabel = ![-k, k] ∧
        groundLabel.val = ![-1 / 2, 1 / 2] ∧
        LogBethe L ε groundLabel.val ![-k, k] ∧
        LLFPB5_G_psi L ε hε groundLabel = contactSymmetricSector L k C ∧
        LLFPB4_betheVec L ε (fun a => (((![-k, k] : Fin 2 → ℝ) a : ℝ) : ℂ)) =
          contactSymmetricSector L k C) ∧
      (∃ hdom : contactSymmetricSector L k C ∈ (LLFPExtChargeOp L ε hε 2 2).domain,
        LLFPExtChargeOp L ε hε 2 2 ⟨contactSymmetricSector L k C, hdom⟩ =
          ((2 * k ^ 4 : ℝ) : ℂ) • contactSymmetricSector L k C) ∧
      (∃ hdom : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
            (contactSymmetricSector L k C) ∈ (LLFPExtChargeFockOp L ε hε 2).domain,
        LLFPExtChargeFockOp L ε hε 2
            ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
              (contactSymmetricSector L k C), hdom⟩ =
          ((2 * k ^ 4 : ℝ) : ℂ) •
            lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
              (contactSymmetricSector L k C)) ∧
      (∃ hdom : contactSymmetricSector L k C ∈ (sectorK L ε hε c 2).domain,
        sectorK L ε hε c 2 ⟨contactSymmetricSector L k C, hdom⟩ =
          ((2 * ε * weight c k : ℝ) : ℂ) • contactSymmetricSector L k C) ∧
      (∃ hdom : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
            (contactSymmetricSector L k C) ∈ (fockK L ε hε c).domain,
        fockK L ε hε c
            ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
              (contactSymmetricSector L k C), hdom⟩ =
          ((2 * ε * weight c k : ℝ) : ℂ) •
            lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n) 2 2
              (contactSymmetricSector L k C)) ∧
      HasSum (fun j : ℕ => coefficient c j * k ^ (2 * j)) (weight c k) ∧
      IsSelfAdjoint (fockK L ε hε c) ∧
      (∀ T : FockSpace (volume : Measure (AddCircle L)) →ₗ.[ℂ]
          FockSpace (volume : Measure (AddCircle L)),
        IsSelfAdjoint T →
        (∀ i : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M,
          ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2) ∈ T.domain,
            T ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 i.1 (LLFPB5_G_psi L ε hε i.2), h⟩ =
              ((ε * ∑ a, weight c (LLFPB5_G_canonicalRoots L ε hε i.2 a) : ℝ) : ℂ) •
                lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                  2 i.1 (LLFPB5_G_psi L ε hε i.2)) →
        T = fockK L ε hε c) ∧
      (∀ I : LLFPB4_B5_AdmissibleLabels 0,
        ∃ h : lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
              2 0 (LLFPB5_G_psi L ε hε I) ∈ (fockK L ε hε c).domain,
          fockK L ε hε c
              ⟨lp.single (E := fun n : ℕ => SymmetricSector (volume : Measure (AddCircle L)) n)
                2 0 (LLFPB5_G_psi L ε hε I), h⟩ = 0) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨k, C, hk, hroot, hC, hnorm, -⟩ := exists_normalized_symmetric_contactSector ε L hε
    exact ⟨k, C, hk, hroot, hC, hnorm⟩
  intro k C hk hroot hC hnorm
  have hroots := groundLabel_roots L ε hε k hk hroot
  have hpsi : LLFPB5_G_psi L ε hε groundLabel = contactSymmetricSector L k C := by
    unfold LLFPB5_G_psi
    rw [hroots]
    exact betheVec_eq_contact L ε k C hk hroot hC hnorm
  have hbasis := LLFPExtChargeBasis_coe L ε hε 2
  have hbfock := LLFPExtChargeFockBasis_coe L ε hε
  have hq := llfp_ext_charges L ε hε 2
  refine ⟨?_, ⟨hroots, rfl, ?_, hpsi, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hdom, hh⟩ := ((llfp_ext_bethe L ε hε 2).2.2.1 groundLabel).2.2.2.2.2
    refine eigen_transport hpsi ?_ ⟨hdom, hh⟩
    have := sum_roots_pow L ε hε k hk hroot 1
    simp only [mul_one] at this
    rw [this]
  · rw [← hroots]; exact ((LLFPB5_G_canonicalRoots_spec L ε hε groundLabel).2.1)
  · have := hpsi; unfold LLFPB5_G_psi at this; rw [hroots] at this; exact this
  · refine eigen_transport hpsi ?_ ((hq.1 2).2.2.2.2.1 groundLabel)
    rw [sum_roots_pow L ε hε k hk hroot 2]
  · have h := (((hq.2.2.2.1 2).2.2.2.2.1 ⟨2, groundLabel⟩))
    refine eigen_transport (v := lp.single (E := fun n : ℕ =>
        SymmetricSector (volume : Measure (AddCircle L)) n) 2 2 (LLFPB5_G_psi L ε hε groundLabel))
      (by rw [hpsi]) ?_ h
    rw [sum_roots_pow L ε hε k hk hroot 2]
  · have h := LLFPExtDiag_eigen_of_eq (LLFPExtChargeBasis L ε hε 2) (kEigenvalue L ε hε c) _
      hbasis groundLabel
    refine eigen_transport hpsi ?_ h
    rw [sum_weight L ε hε c k hk hroot]
  · have h := LLFPExtDiag_eigen_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock (⟨2, groundLabel⟩ : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M)
    refine eigen_transport (v := lp.single (E := fun n : ℕ =>
        SymmetricSector (volume : Measure (AddCircle L)) n) 2 2 (LLFPB5_G_psi L ε hε groundLabel))
      (by rw [hpsi]) ?_ h
    rw [sum_weight L ε hε c k hk hroot]
  · exact (weightTerm_summable hc.lower hc.upper c hc.lower_pos hc.lower_le hc.le_upper k).hasSum
  · exact LLFPExtDiag_isSelfAdjoint _ _
  · intro T hT hb
    exact LLFPExtDiag_unique_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock T hT hb
  · intro I
    have h := LLFPExtDiag_eigen_of_eq (LLFPExtChargeFockBasis L ε hε)
      (fun i => kEigenvalue L ε hε c i.2) _ hbfock (⟨0, I⟩ : Σ M : ℕ, LLFPB4_B5_AdmissibleLabels M)
    obtain ⟨hd, he⟩ := h
    refine ⟨hd, he.trans ?_⟩
    simp [kEigenvalue_vacuum]

end LiebLiniger.FixedPeriod.Quantum
end
