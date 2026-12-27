import FQHEResearch.ChargedB04Orbitals
import FQHEResearch.JainA05Alternant

/-! B04. The exchange character of every state in the single
quasiparticle multiplet, including the second-order row. -/

open MvPolynomial Equiv
namespace FQHEResearch.SingleQP
open PowerQP JainA05RowPermutation JainA05Alternant
open JainA01LocalStatistics JainA08Occupation JainA08Orbit

variable {q s m : ℕ}

theorem slot_perm (τ : Perm (Fin (q+1))) (i : Fin (q+1)) (r : Row) (H : Poly q) :
    rename τ (slot i r H) = slot (τ i) r (rename τ H) := by
  simp only [slot_apply,chargedSecondRowAt,chargedRowAt,map_add,map_mul,
    lift_perm,partial_perm_covariant]

theorem full_perm (τ : Perm (Fin (q+1))) (r : Fin (q+1) → Row) (H : Poly q) :
    rename τ (full r H) = full (r ∘ τ.symm) (rename τ H) := by
  have he (l : List (Fin (q+1))) :
      rename τ (run r l H) = run (r ∘ τ.symm) (l.map τ) (rename τ H) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [run_cons,List.map_cons,run_cons,slot_perm,ih,
        Function.comp_apply,Equiv.symm_apply_apply]
  rw [full,he,full]
  exact chargedQPSecondRowsApply_perm Prod.fst (fun z : Row => z.2.1) (fun z => z.2.2)
    (r ∘ τ.symm) τ.map_finRange_perm _

theorem alt_statistics (hs : 1 ≤ s) (r : Fin (q+1) → Row) :
    Statistics s (alt r (chargedVandermonde^s)) := by
  rw [statistics_iff]
  intro τ
  rw [alt,map_sum,Finset.smul_sum]
  conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight τ)]
  apply Finset.sum_congr rfl
  intro σ _
  have he : (r ∘ (σ * τ : Perm (Fin (q+1)))) ∘ τ.symm = r ∘ σ := by
    funext j
    simp
  change rename τ ((((Perm.sign (σ * τ):ℤ):ℂ)) • full (r ∘ (σ * τ : Perm (Fin (q+1))))
    (chargedVandermonde^s)) = _
  rw [map_smul,full_perm,he,vandermonde_perm τ hs,map_smul,smul_smul,smul_smul]
  congr 1
  have hh : ((Perm.sign τ : ℤ):ℂ) * ((Perm.sign τ : ℤ):ℂ) = 1 := by
    simpa [character] using character_square 2 τ
  rw [map_mul]
  push_cast
  calc
    _ = character s τ * ((Perm.sign σ:ℤ):ℂ) *
      (((Perm.sign τ:ℤ):ℂ)*((Perm.sign τ:ℤ):ℂ)) := by ring
    _ = _ := by rw [hh,mul_one]

theorem orbital_statistics (hs : 1 ≤ s) {U V W : Label m → Polynomial ℂ}
    (hUV : PhysicalRows (s*slots m) m U V W) (j : Third m) :
    Statistics s (orbital s m U V W j) := by
  obtain ⟨d,hd⟩ := orbital_wave s m U V W hUV
  rw [statistics_iff]
  intro τ
  apply smul_right_injective (M:=State m) (scale_ne s m)
  dsimp only
  rw [← map_smul,smul_comm (scale s m) (character s τ),(hd j).2.2]
  exact (statistics_iff _ _).mp (alt_statistics hs _) τ

theorem project_statistics (hs : 1 ≤ s) {U V W : Label m → Polynomial ℂ}
    (hUV : PhysicalRows (s*slots m) m U V W) (f : Index m → ℂ) :
    Statistics s (project s m U V W f) := by
  rw [statistics_iff]
  intro τ
  rw [project_sum,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [map_smul,(statistics_iff _ _).mp (orbital_statistics hs hUV _) τ,smul_comm]

end FQHEResearch.SingleQP
