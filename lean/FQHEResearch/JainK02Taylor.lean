import FQHEResearch.JainK02Test

/-! The scalar test factors through the constant Taylor term on
a full dedicated block and is zero on every misplaced block. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainK02Taylor
open JainK01Rows JainK01Tensor JainK01Grade JainK01Allowed JainK01Alternant
open JainK01Columns JainK02Test JainA08Orbit JainA02PhysicalDelta JainA02RelativeIdeal
open JainK02Before (pre)

variable {k : ℕ}

def plus (a : Index k → Label) (d : Index k →₀ ℕ) (i : Index k) : Label :=
  ((a i).1 + d i,(a i).2)

theorem absorb (a : Index k → Label) (d : Index k →₀ ℕ) (c : ℂ) (F : P k) :
    applyRows (pre ∘ a) (F * monomial d c) = c • applyRows (pre ∘ plus a d) F := by
  induction F using MvPolynomial.induction_on' with
  | add f g h k => rw [add_mul,map_add,h,k,map_add,smul_add]
  | monomial b z =>
    funext x
    rw [monomial_mul,apply_monomial,Pi.smul_apply,apply_monomial,smul_eq_mul,
      mul_comm z,mul_assoc]
    simp only [Function.comp_apply,plus,JainK02Before.pre_apply,Finsupp.add_apply,
      add_assoc,add_comm (d _)]

noncomputable def read (a : Index 8 → Label) : P 8 →ₗ[ℂ] ℂ :=
  select.comp ((alt 8 2).comp (applyRows (pre ∘ a)))

theorem read_monomial (a : Index 8 → Label) (d : Index 8 →₀ ℕ) (c : ℂ) :
    read a (Delta 8 ^ 2 * monomial d c) = c * select (JainK02Before.col (plus a d)) := by
  rw [read,LinearMap.comp_apply,LinearMap.comp_apply,absorb,map_smul,
    ← slater_alt (by decide : 1 ≤ 2),map_smul,smul_eq_mul]
  rfl

theorem missed {a : Index 8 → Label} {i : Index 8} (hi : 3 ≤ (a i).1) (G : P 8) :
    read a (Delta 8 ^ 2 * G) = 0 := by
  induction G using MvPolynomial.induction_on' with
  | add f g h k => rw [mul_add,map_add,h,k,add_zero]
  | monomial d c =>
    rw [read_monomial,high (a:=plus a d) (i:=i) (hi.trans (Nat.le_add_right _ _)),mul_zero]

theorem pos {σ : Perm (Index 8)} {d : Index 8 →₀ ℕ} (hd : d ≠ 0) :
    select (JainK02Before.col (plus (labels 0 ∘ σ) d)) = 0 := by
  by_contra h
  obtain ⟨τ,ht⟩ := detected h
  have he := congrArg (fun z : Index 8 → Label => ∑ i, (z i).1) ht
  simp only [plus,Function.comp_apply,Finset.sum_add_distrib,
    Equiv.sum_comp σ (fun i => (labels 0 i).1),Equiv.sum_comp τ (fun i => (labels 0 i).1)] at he
  apply hd
  ext i
  exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f:=fun j => d j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (by omega))

theorem found (σ : Perm (Index 8)) (G : P 8) :
    read (labels 0 ∘ σ) (Delta 8 ^ 2 * G) = constantCoeff G * character 2 σ := by
  induction G using MvPolynomial.induction_on' with
  | add f g h k => rw [mul_add,map_add,h,k,map_add,add_mul]
  | monomial d c =>
    rw [read_monomial,constantCoeff_eq,coeff_monomial]
    by_cases hd : d = 0
    · subst d
      have h (a : Index 8 → Label) : plus a 0 = a := by funext i; simp [plus]
      rw [h,hit,if_pos rfl]
    simp [hd,pos hd,Ne.symm hd]

end FQHEResearch.JainK02Taylor
