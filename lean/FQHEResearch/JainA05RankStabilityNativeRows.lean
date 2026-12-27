import FQHEResearch.JainA05RankStabilityClosure
import FQHEResearch.JainA02ActualSingletLink

/-! Paper I, §11. The two actual closed-shell Slater rows in
the polynomial A+B∂ coordinates of the local determinant. -/

open Polynomial Equiv Equiv.Perm
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02GlobalRaise JainA02OperatorDeterminant JainA02RelativeIdeal
open JainA05LocalRows JainA05RowSweep JainA05RowPermutation JainOrderedParticle

variable {t N : ℕ}

noncomputable def nativeRow (M : ℂ) (b : Fin (t+1) × Bool) : Row :=
  let f : ℂ[X] := X^b.1.val
  if b.2 then (C (M+1)*f - X*derivative f, 0-X*f) else (derivative f,f)

theorem nativeRow_action (M : ℂ) (b : Fin (t+1) × Bool) (j : Fin (N+1)) (H : P N) :
    (if b.2 then rowA j M b.1.val H else rowB j b.1.val H) =
      localRow (nativeRow M b) j H := by
  obtain ⟨i,u⟩ := b
  have he : chargedLiftRow j (X^i.val) = (MvPolynomial.X j : P N)^i.val := by simp [chargedLiftRow]
  have hd := chargedPartial_lift_same j (X^i.val)
  rw [he] at hd
  cases u <;>
    simp only [nativeRow, Bool.false_eq_true, if_false, if_true, localRow_apply, chargedRowAt,
      chargedLiftRow_sub, chargedLiftRow_mul, chargedLiftRow_C, he, ← hd, rowA, rowB,
      chargedPartial_mul]
  simp [chargedLiftRow]
  ring

theorem nativeRow_physical (M : ℂ) (b c : Fin (t+1) × Bool) :
    JainA02ActualSingletRows.physicalRow M b c =
      localRow (nativeRow M b) (particleIndex c) := by
  apply LinearMap.ext
  intro H
  exact nativeRow_action M b _ H

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Reindex both columns and rows by the same equivalence.
The sign is preserved by conjugation. -/
theorem operatorDet_reindex (e : I ≃ Fin (N+1)) (R : I → Row) (p : ℕ)
    (l : List I) (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    operatorDet (fun a i => localRow (R a) (e i)) l (chargedVandermonde ^ p) =
      localDet p (R ∘ e.symm) := by
  have he : (l.map e).Perm (List.finRange (N+1)) := by
    apply (List.perm_ext_iff_of_nodup (hl.map e.injective) (List.nodup_finRange _)).mpr
    intro i
    simp [hall]
    exact e.surjective i
  unfold localDet operatorDet
  rw [← Equiv.sum_comp e.permCongr]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [signedSweep, signedSweep, sign_permCongr]
  congr 1
  rw [sweep_perm _ he.symm]
  clear hl hall he
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, sweep, sweep, ih]
    simp only [Function.comp_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

end FQHEResearch.JainA05RankStability.Exterior
