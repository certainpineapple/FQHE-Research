import FQHEResearch.ChargedC01Cancellation
import FQHEResearch.ChargedC01Families
import FQHEResearch.ChargedC01Root

/-! After the marked row acts, arbitrary remaining rows independent of
that parameter preserve the divisibility at the marked site. -/

open MvPolynomial
namespace FQHEResearch.ChargedC01
open JainA02RelativeIdeal JainA05RowSweep JainA05LocalRows JainA02OperatorDeterminant
noncomputable section

variable {q r : ℕ} {i : Fin r} {t : Args r} {a b : Args r → P q}

def invisible (i : Fin r) (z : ℂ) (f : Args r → P q) : Prop :=
  ∀ w, Free i w → ∀ D : P q →ₗ[ℂ] ℂ, (∀ y ∈ root q z, D y = 0) →
    jet r (fun u => w u * D (f u)) = 0

def point (x : Fin (q+1) → ℂ) : P q →ₗ[ℂ] ℂ where
  toFun := eval x
  map_add' := map_add _
  map_smul' c f := by simp [Algebra.smul_def,algebraMap_eq]

theorem invisible_of_values {z : ℂ} (ha : Family a)
    (h : ∀ x : Fin (q+1) → ℂ, x 0 = z → ∀ w, Free i w →
      jet r (fun u => w u * eval x (a u)) = 0) : invisible i z a := by
  intro w hw D hd
  obtain ⟨v,hv⟩ := (hw.reg.smul ha).extract (jet r)
  have hroot : v ∈ root q z := by
    intro x hx
    change point x v = 0
    rw [hv (point x)]
    simp only [map_smul,smul_eq_mul]
    exact h x hx w hw
  have he := hv D
  simp only [map_smul,smul_eq_mul,hd v hroot] at he
  exact he.symm

variable {z : ℂ}

theorem invisible.row (h : invisible i z a) (j : Fin (q+1)) (hj : j ≠ 0) (d : Row) :
    invisible i z (fun u => localRow d j (a u)) :=
  fun w hw D hd => h w hw (D.comp (localRow d j))
    (fun _ hv => hd _ (root_stable hv j hj d))

theorem invisible.smul (h : invisible i z a) {c : Scalar r} (hc : Free i c) :
    invisible i z (fun u => c u • a u) := by
  intro w hw D hd
  simp only [map_smul,smul_eq_mul,← mul_assoc]
  exact h _ (hw.mul hc) D hd

theorem invisible.add (h : invisible i z a) (g : invisible i z b) :
    invisible i z (fun u => a u + b u) := by
  intro w hw D hd
  simp only [map_add,mul_add]
  exact (map_add (jet r) _ _).trans (by rw [h w hw D hd,g w hw D hd,add_zero])

def plain (d : Row) (m : Option (Fin r)) (u : Args r) : Row :=
  match m with
  | none => d
  | some j => (1,0) + u j • ((0,1) : Row)

theorem plain_family (d : Row) (m : Option (Fin r)) : Family (plain d m) := by
  cases m with
  | none => exact fam_const _
  | some j => exact (fam_const _).add (Family.term (reg_arg j) _)

theorem invisible.plain_row (h : invisible i z a) (j : Fin (q+1)) (hj : j ≠ 0)
    (d : Row) (m : Option (Fin r)) (hm : m ≠ some i) :
    invisible i z (fun u => localRow (plain d m u) j (a u)) := by
  cases m with
  | none => exact h.row j hj d
  | some l =>
    have hl : l ≠ i := fun e => hm (congrArg some e)
    change invisible _ _ (fun u => rowOperator j ((1,0) + u l • ((0,1) : Row)) (a u))
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply]
    exact (h.row j hj _).add ((h.row j hj _).smul (free_arg hl))

end
end FQHEResearch.ChargedC01
