import FQHEResearch.ChargedF05Commutator

/-! Expansion of the principal symbol along the first coordinate. -/

open Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark
variable {R I : Type*} [CommRing R] {m : ℕ}

theorem split_perm (g : Perm (Fin (m+1)) → R) :
    ∑ σ, g σ =
      ∑ j : Fin (m+1), ∑ e : Perm (Fin m), g (Perm.decomposeFin.symm (j,e)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp Perm.decomposeFin.symm g).symm

theorem tail_sum (j : Fin (m+1)) (g : (Fin m → Fin (m+1)) → R) :
    ∑ e : Perm (Fin m), g (fun i => Perm.decomposeFin.symm (j,e) i.succ) =
      ∑ e : Perm (Fin m), g (fun i => j.succAbove (e i)) := by
  cases j using Fin.cases with
  | zero => simp [Perm.decomposeFin_symm_apply_succ]
  | succ j =>
    rw [← Equiv.sum_comp (Equiv.mulLeft j.cycleRange)
      (fun e : Perm (Fin m) => g (fun i => j.succ.succAbove (e i)))]
    simp [Perm.decomposeFin_symm_apply_succ]

variable (D : First R I)

def permSum (v : Fin m → I) (d : Fin m → ℕ) : R :=
  ∑ σ : Perm (Fin m), ∏ i, D.coeff (v i) (d (σ i))

theorem expand_perm (v : Fin (m+1) → I) (d : Fin (m+1) → ℕ) :
    permSum D v d =
      ∑ j, D.coeff (v 0) (d j) * permSum D (v ∘ Fin.succ) (d ∘ j.succAbove) := by
  unfold permSum
  rw [split_perm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.prod_univ_succ,Perm.decomposeFin_symm_apply_zero,← Finset.mul_sum]
  congr 1
  exact tail_sum j (fun a => ∏ i, D.coeff (v i.succ) (d (a i)))

theorem mix_top (v : Fin m → I) (d : Fin m → ℕ) (f : R) :
    mix D.P (sequence D ((List.finRange m).map v)) d f = permSum D v d * f := by
  induction m with
  | zero => simp [mix,sequence,permSum]
  | succ m ih =>
    rw [List.finRange_succ_eq_map,List.map_cons,List.map_map]
    let l := (List.finRange m).map (v ∘ Fin.succ)
    have hz : D.row (v 0) 0 = 0 := by simpa using D.diff (v 0) 0 0
    change mix D.P (D.row (v 0) ∘ sequence D l) d f = _
    rw [mix_row,mix_high D l d (by simp [l]),hz,zero_add,expand_perm,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_assoc,← ih]

end FQHEResearch.OrbitalWindow.Mark
