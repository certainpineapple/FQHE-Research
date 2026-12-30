import FQHEResearch.ChargedC01FirstOrder
import FQHEResearch.ChargedB01PowerPairJets
import FQHEResearch.JainA02RelativeIdeal

/-! The two cancellations in (B.43), without logarithmic derivatives.
We multiply each factor of Z by the square of its constant denominator. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal
noncomputable section

variable {q r : ℕ} {i j : Fin r}

def bond (p : ℕ) (t u : Args r) (i j : Fin r) : ℂ :=
  (t i - t j)^2 - (t i - t j) * (u i - u j) + (p-1:ℂ) * u i * u j

theorem bond_symm (p : ℕ) (t u : Args r) (i j : Fin r) :
    bond p t u i j = bond p t u j i := by unfold bond; ring

theorem bond_reg (p : ℕ) (t : Args r) (i j : Fin r) :
    Regular (fun u => bond p t u i j) :=
  ((reg_const _).sub ((reg_const _).mul ((reg_arg i).sub (reg_arg j)))).add
    (((reg_const _).mul (reg_arg i)).mul (reg_arg j))

theorem bond_flat (p : ℕ) (t : Args r) (hj : j ≠ i) :
    Flat i (fun u => (t i - (t j - p * u j)) * bond p t u i j)
      (fun u => bond p t u i j) := by
  let D := t i - t j
  let b : Scalar r := fun u => (t i - (t j - p * u j)) * (D^2 + D * u j)
  let e : Scalar r := fun u => u j^2 * ((p:ℂ) * (p-1) * u i)
  have hb : Free i b :=
    ((free_const _).sub ((free_const _).sub ((free_const _).mul (free_arg hj)))).mul
      ((free_const _).add ((free_const _).mul (free_arg hj)))
  refine ⟨((reg_const _).sub ((reg_const _).sub ((reg_const _).mul (reg_arg j)))).mul
    (bond_reg p t i j),bond_reg p t i j,b,hb,?_⟩
  apply Same.trans (g:=fun u => b u + e u)
  · refine same_square i _ ((reg_const (-D)).add ((reg_const (p-1:ℂ)).mul (reg_arg j))) ?_
    intro u
    unfold b e bond D
    ring
  · exact same_square j _ ((reg_const ((p:ℂ)*(p-1))).mul (reg_arg i))
      (by intro u; unfold e; ring)

theorem jastrow_flat (p : ℕ) (i : Fin r) (y : ℂ) :
    Flat i (fun u => y^p * (y + p * u i))
      (fun u => -(p:ℂ) * y^(p-1) * (y + p * u i)) := by
  have ha := (reg_const y).add ((reg_const (p:ℂ)).mul (reg_arg i))
  refine ⟨(reg_const _).mul ha,(reg_const _).mul ha,_,free_const (y^p*y),?_⟩
  refine same_square i _ (reg_const (-(p:ℂ)^2 * y^(p-1))) ?_
  intro u
  cases p with
  | zero => simp
  | succ p => simp only [Nat.succ_sub_one,pow_succ]; ring

def AtMark (i : Fin r) (x : Fin (q+1) → ℂ) (a : Args r → P q) : Prop :=
  Flat i (fun u => eval x (a u)) (fun u => eval x (chargedPartial 0 (a u)))

variable {x : Fin (q+1) → ℂ} {a b : Args r → P q}

theorem AtMark.mul (ha : AtMark i x a) (hb : AtMark i x b) :
    AtMark i x (fun u => a u * b u) := by
  simp only [AtMark,chargedPartial_mul,map_mul,map_add]
  exact Flat.mul ha hb

theorem atMark_prod {ι : Type*} (S : Finset ι) (f : ι → Args r → P q)
    (hf : ∀ j ∈ S, AtMark i x (f j)) : AtMark i x (fun u => ∏ j ∈ S, f j u) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h0 : chargedPartial 0 (1 : P q) = 0 := by simpa using chargedPartial_C (q:=q) 0 1
    simp only [AtMark,Finset.prod_empty,h0,map_zero,map_one]
    exact (free_const _).flat
  | @insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (by simp)).mul (ih (fun k hk => hf k (by simp [hk])))

end
end FQHEResearch.ChargedC01
