import FQHEResearch.JainDifferencePrime
import Mathlib.Tactic.NormNum

open MvPolynomial
namespace FQHEResearch.JainDifferenceParity
open FQHEResearch.JainDifferencePrime

variable {R : Type*} [Field R] [CharZero R]

def dropZero {m : ℕ} (j : Fin m) : Fin (m+1) → Fin m :=
  Fin.cases j id

/-- Substituting first variable by the remaining variable j is
literal ordinary polynomial evaluation after the exact split. -/
theorem eval_split_zero {m : ℕ} (j : Fin m) (P : MvPolynomial (Fin (m+1)) R) :
    Polynomial.eval (MvPolynomial.X j) (MvPolynomial.finSuccEquiv R m P)=
      MvPolynomial.rename (dropZero j) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : finSuccEquiv R m (C c)=Polynomial.C (MvPolynomial.C c) := by
      first
      | exact (finSuccEquiv R m).commutes c
      | simpa [MvPolynomial.algebraMap_eq,Polynomial.algebraMap_eq] using (finSuccEquiv R m).commutes c
      | exact DFunLike.congr_fun (finSuccEquiv_comp_C_eq_C (R:=R) (n:=m)) c
    rw [hc,Polynomial.eval_C,MvPolynomial.rename_C]
  | add p q hp hq => simp [map_add,Polynomial.eval_add,hp,hq]
  | mul_X p k hp =>
    simp only [map_mul,Polynomial.eval_mul,hp]
    congr 1
    refine Fin.cases ?_ ?_ k
    · simp [dropZero,MvPolynomial.finSuccEquiv_X_zero]
    · intro l
      simp [dropZero,MvPolynomial.finSuccEquiv_X_succ]

theorem difference_rename_swap {m : ℕ} (a b : Fin (m+1)) :
    MvPolynomial.rename (Equiv.swap a b) (difference (R:=R) a b)=
      -difference a b := by
  simp [difference]

/-- Antisymmetry under swapping actual variable labels forces
divisibility by their actual difference, in characteristic zero.
Proof uses the ordinary polynomial root criterion after the
exact variable split, rather than a formal vanishing assertion. -/
theorem alternating_difference_dvd {m : ℕ} (a b : Fin (m+1))
    (hne : a≠b) (P : MvPolynomial (Fin (m+1)) R)
    (halt : MvPolynomial.rename (Equiv.swap a b) P=-P) :
    difference (R:=R) a b∣P := by
  classical
  let t := (Equiv.swap (0 : Fin (m+1)) b) a
  have ht : t≠0 := by
    intro ht
    apply hne
    apply (Equiv.swap (0 : Fin (m+1)) b).injective
    simpa [t] using ht
  have htv : t.val≠0 := fun h => ht (Fin.ext h)
  let j : Fin m := ⟨t.val-1,by have hi:=t.isLt; omega⟩
  have hj : j.succ=t := by
    apply Fin.ext
    change t.val-1+1=t.val
    omega
  let ρ : Fin (m+1) → Fin m := dropZero j ∘ Equiv.swap 0 b
  have hra : ρ a=j := by
    change dropZero j t=j
    rw [← hj]
    rfl
  have hrb : ρ b=j := by simp [ρ,dropZero]
  have hρ : ρ ∘ Equiv.swap a b=ρ := by
    funext i
    change ρ ((Equiv.swap a b) i)=ρ i
    by_cases ha : i=a
    · subst i
      rw [Equiv.swap_apply_left,hra,hrb]
    · by_cases hb : i=b
      · subst i
        rw [Equiv.swap_apply_right,hra,hrb]
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]
  have hcollapse := congrArg (MvPolynomial.rename ρ) halt
  rw [rename_rename,hρ,map_neg] at hcollapse
  have hz : MvPolynomial.rename ρ P=0 := by
    letI : NoZeroDivisors (MvPolynomial (Fin m) R) := finiteMvPolynomial_noZeroDivisors R m
    have h2 : (2 : MvPolynomial (Fin m) R)≠0 := by
      intro h
      have hh := congrArg (MvPolynomial.eval (fun _ : Fin m => (0:R))) h
      have hreal : (2:R)≠0 := by norm_num
      exact hreal (by simpa only [map_ofNat,map_zero] using hh)
    have hh : 2*MvPolynomial.rename ρ P=0 := by
      let Z := MvPolynomial.rename ρ P
      change 2*Z=0
      calc
        2*Z=Z+Z := by ring
        _=Z+(-Z) := congrArg (Z+·) hcollapse
        _=0 := add_neg_cancel Z
    exact (mul_eq_zero.mp hh).resolve_left h2
  let E := splitAt (R:=R) b
  have hE : E (difference (R:=R) a b)=
      (Polynomial.X : Polynomial (MvPolynomial (Fin m) R))-Polynomial.C (MvPolynomial.X j) := by
    unfold E splitAt difference
    simp [MvPolynomial.renameEquiv_apply,MvPolynomial.finSuccEquiv_X_zero,
      MvPolynomial.finSuccEquiv_X_succ,← hj,t]
  have hEval : Polynomial.eval (MvPolynomial.X j) (E P)=0 := by
    change Polynomial.eval (MvPolynomial.X j)
      (MvPolynomial.finSuccEquiv R m (MvPolynomial.rename (Equiv.swap 0 b) P))=0
    rw [eval_split_zero,rename_rename]
    exact hz
  have hd : E (difference (R:=R) a b) ∣ E P := by
    rw [hE,Polynomial.dvd_iff_isRoot]
    exact hEval
  obtain ⟨Z,hZ⟩ := hd
  refine ⟨E.symm Z,E.injective ?_⟩
  rw [map_mul,E.apply_symm_apply]
  exact hZ

/-- Restore the missing one difference factor from the exact
fermionic/bosonic parity after losing at most two powers under
projection. q≥2; q=1 is trivially power zero. -/
theorem parity_restore {m : ℕ} (a b : Fin (m+1)) (hne : a≠b)
    (q : ℕ) (hq : 2≤q) (P : MvPolynomial (Fin (m+1)) R)
    (hdiv : (difference (R:=R) a b)^(q-2)∣P)
    (hpar : MvPolynomial.rename (Equiv.swap a b) P=(-1 : MvPolynomial (Fin (m+1)) R)^(q+1)*P) :
    (difference (R:=R) a b)^(q-1)∣P := by
  obtain ⟨H,hH⟩ := hdiv
  letI : NoZeroDivisors (MvPolynomial (Fin (m+1)) R) := finiteMvPolynomial_noZeroDivisors R (m+1)
  letI : IsDomain (MvPolynomial (Fin (m+1)) R) := by
    first
    | exact (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
    | exact (isDomain_iff_noZeroDivisors_and_nontrivial).2 ⟨inferInstance,inferInstance⟩
  let D := difference (R:=R) a b
  have hD : D≠0 := (difference_prime (R:=R) a b hne).ne_zero
  have hpar' := hpar
  rw [hH,map_mul,map_pow,difference_rename_swap,neg_eq_neg_one_mul,mul_pow] at hpar'
  change ((-1 : MvPolynomial (Fin (m+1)) R)^(q-2)*D^(q-2))*
    MvPolynomial.rename (Equiv.swap a b) H=
      (-1 : MvPolynomial (Fin (m+1)) R)^(q+1)*(D^(q-2)*H) at hpar'
  have he : q+1=(q-2)+3 := by omega
  rw [he,pow_add] at hpar'
  have hn : ((-1 : MvPolynomial (Fin (m+1)) R)^(q-2)*D^(q-2))≠0 := by
    apply mul_ne_zero
    · exact pow_ne_zero _ (by norm_num)
    · exact pow_ne_zero _ hD
  have hh : MvPolynomial.rename (Equiv.swap a b) H=-H := by
    apply mul_left_cancel₀ hn
    calc
      _ = _ := hpar'
      _ = _ := by norm_num; ring
  obtain ⟨J,hJ⟩ := alternating_difference_dvd (R:=R) a b hne H hh
  refine ⟨J,?_⟩
  rw [hH,hJ,show q-1=(q-2)+1 by omega,pow_succ]
  ring

end FQHEResearch.JainDifferenceParity
