import FQHEResearch.ChargedRowProductAction
import FQHEResearch.ChargedPhysicalLinearMap

namespace FQHEResearch
open scoped BigOperators

noncomputable def chargedRowsApply {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) :
    List (Fin (q+1)) → MvPolynomial (Fin (q+1)) ℂ → MvPolynomial (Fin (q+1)) ℂ
  | [],p => p
  | i::l,p => chargedBasisRowAt κ i (r i) (chargedRowsApply κ r l p)

theorem chargedRowsApply_add {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1)))
    (p v : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowsApply κ r l (p+v)=chargedRowsApply κ r l p+chargedRowsApply κ r l v := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [chargedRowsApply,ih,chargedBasisRowAt_add]

theorem chargedRowsApply_product {a q : ℕ} (κ c : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1))) (hn : l.Nodup)
    (k : Fin (q+1)→ℕ) :
    chargedRowsApply κ r l (MvPolynomial.C c*∏ j : Fin (q+1),
      (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j) =
      MvPolynomial.C (c*∏ j∈l.toFinset,chargedPhysicalRowWeight κ (r j) (k j))*
      (∏ j : Fin (q+1),(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^
        (if j∈l.toFinset then chargedPhysicalRowExponent (r j) (k j) else k j)) := by
  classical
  induction l with
  | nil => simp [chargedRowsApply]
  | cons i l ih =>
    have hi : i∉l := (List.nodup_cons.mp hn).1
    have hi' : i∉l.toFinset := by simpa using hi
    have hn' : l.Nodup := (List.nodup_cons.mp hn).2
    rw [chargedRowsApply,ih hn',chargedBasisRowAt_product]
    have hk : (if i∈l.toFinset then chargedPhysicalRowExponent (r i) (k i) else k i)=k i :=
      if_neg hi'
    rw [hk]
    have he : Function.update
        (fun j : Fin (q+1)=>if j∈l.toFinset then chargedPhysicalRowExponent (r j) (k j) else k j)
        i (chargedPhysicalRowExponent (r i) (k i)) =
      fun j=>if j∈(i::l).toFinset then chargedPhysicalRowExponent (r j) (k j) else k j := by
      funext j
      by_cases h : j=i
      · subst j; simp
      · simp [Function.update_of_ne h,h,List.toFinset_cons]
    rw [he,List.toFinset_cons,Finset.prod_insert hi']
    congr 1
    ring

theorem chargedRowsApply_all {a q : ℕ} (κ c : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) (l : List (Fin (q+1))) (hn : l.Nodup)
    (hall : ∀ i,i∈l) (k : Fin (q+1)→ℕ) :
    chargedRowsApply κ r l (MvPolynomial.C c*∏ j : Fin (q+1),
      (MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^k j) =
      MvPolynomial.C (c*∏ j : Fin (q+1),chargedPhysicalRowWeight κ (r j) (k j))*
      (∏ j : Fin (q+1),(MvPolynomial.X j : MvPolynomial (Fin (q+1)) ℂ)^
         chargedPhysicalRowExponent (r j) (k j)) := by
  rw [chargedRowsApply_product κ c r l hn k]
  have hs : l.toFinset=Finset.univ := by ext i; simp [hall i]
  simp [hs]

theorem chargedRowsApply_perm {a q : ℕ} (κ : ℂ)
    (r : Fin (q+1)→Fin 2 × Fin a) {l m : List (Fin (q+1))}
    (h : l.Perm m) (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedRowsApply κ r l p=chargedRowsApply κ r m p := by
  induction h with
  | nil => rfl
  | cons i h ih => simp only [chargedRowsApply,ih]
  | swap i j l =>
    simp only [chargedRowsApply]
    by_cases h : i=j
    · subst j; rfl
    · exact chargedBasisRowAt_commute κ _ _ (Ne.symm h) _ _ _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

theorem chargedProjectionLinear_eq_ordered_rows {a q : ℕ} (κ : ℂ)
    (T : (Fin (q+1)→Fin 2 × Fin a)→ℂ)
    (l : List (Fin (q+1))) (hn : l.Nodup) (hall : ∀ i,i∈l)
    (p : MvPolynomial (Fin (q+1)) ℂ) :
    chargedProjectionLinear κ T p =
      ∑ r : Fin (q+1)→Fin 2 × Fin a,
        (MvPolynomial.C (T r)*chargedRowsApply κ r l p) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p v hp hv =>
    rw [map_add,hp,hv]
    simp only [chargedRowsApply_add,mul_add,Finset.sum_add_distrib]
  | monomial d c =>
    rw [chargedProjectionLinear_monomial]
    simp only [chargedProjectionMonomial,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    have hd : chargedExponentVector (fun i=>d i)=d := by
      exact Finsupp.equivFunOnFinite.symm_apply_apply d
    have he := chargedExponentMonomial (fun i=>d i) c
    rw [hd] at he
    rw [←he,chargedRowsApply_all κ c r l hn hall]
    rw [chargedExponentMonomial]
    simp only [Algebra.smul_def]
    change MvPolynomial.C c*MvPolynomial.monomial _ _ =
      MvPolynomial.C (T r)*MvPolynomial.monomial _ _
    rw [MvPolynomial.C_mul_monomial,MvPolynomial.C_mul_monomial]
    congr 1
    ring

end FQHEResearch
