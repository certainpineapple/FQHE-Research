import FQHEResearch.JainK01Laplace

/-! Paper II, (A.4). Deleting a particle in the triple contraction
leaves a signed sum of minors with one less row in each factor. -/

namespace FQHEResearch.JainK01Recurrence
open FQHEResearch.JainK01Tensor FQHEResearch.JainK01Expansion
open FQHEResearch.JainK01Laplace FQHEResearch.JainA08Orbit

variable {m : ℕ}

theorem triple_as_alt (R : Fin m → MatrixRow) (a b x : Fin m → ℕ) :
    triple R a b x = alternating R fun S => alternating a fun f =>
      alternating b fun g => ∏ i, S i (f i + g i) (x i) := rfl

theorem triple_empty (R : Fin 0 → MatrixRow) (a b x : Fin 0 → ℕ) :
    triple R a b x = 1 := by
  simp [triple,character,show ∀ σ : Equiv.Perm (Fin 0), σ = 1 from fun _ => Subsingleton.elim _ _]

theorem triple_succ (R : Fin (m+1) → MatrixRow) (a b x : Fin (m+1) → ℕ) :
    triple R a b x = ∑ i : Fin (m+1), ∑ j : Fin (m+1), ∑ h : Fin (m+1), (-1 : ℂ)^(i.val+j.val+h.val) *
      R i (a j + b h) (x 0) *
      triple (omitAt R i) (omitAt a j) (omitAt b h) (x ∘ Fin.succ) := by
  simp_rw [triple_as_alt,peel (m:=m)]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ]
  simp only [alt_sum,alt_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun h _ => ?_
  simp only [Function.comp_apply,pow_add]
  ring

end FQHEResearch.JainK01Recurrence
