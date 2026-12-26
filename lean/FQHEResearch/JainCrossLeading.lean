import FQHEResearch.JainPrefixLeading
import FQHEResearch.JainVandermondeMinimum

open scoped BigOperators
namespace FQHEResearch.JainCrossLeading
open FQHEResearch.JainCrossVandermonde
open FQHEResearch.JainPrefixLeading
open FQHEResearch.JainVandermondeMinimum

noncomputable def crossExponent {n k : ℕ} (f : CrossCopy n k → Bool) : Exponent n :=
  ∑ e : CrossCopy n k,Finsupp.single (picked f e) 1

noncomputable def crossSign {n k : ℕ} (f : CrossCopy n k → Bool) : ℝ :=
  ∏ e : CrossCopy n k,if f e then (-1 : ℝ) else 1

theorem crossTerm_is_monomial {n k : ℕ} (f : CrossCopy n k → Bool) :
    crossTerm n k f=MvPolynomial.monomial (crossExponent f) (crossSign f) := by
  classical
  unfold crossTerm crossExponent crossSign
  generalize (Finset.univ : Finset (CrossCopy n k))=S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert e S he ih =>
    rw [Finset.prod_insert he,Finset.sum_insert he,Finset.prod_insert he,ih]
    have hterm : (if f e then -(MvPolynomial.X (earlier e) : Poly n) else MvPolynomial.X (later e)) =
        MvPolynomial.monomial (Finsupp.single (picked f e) 1) (if f e then (-1 : ℝ) else 1) := by
      cases hf : f e <;> simp [picked,hf,MvPolynomial.X]
    rw [hterm,MvPolynomial.monomial_mul]

theorem crossExponent_degree {n k : ℕ} (j : ℕ) (f : CrossCopy n k → Bool) :
    prefixDegree j (crossExponent f)=prefixTotal j f := by
  classical
  unfold crossExponent prefixTotal
  generalize (Finset.univ : Finset (CrossCopy n k))=S
  induction S using Finset.induction_on with
  | empty => simp [prefixDegree]
  | @insert e S he ih =>
    rw [Finset.sum_insert he,Finset.sum_insert he,prefixDegree_add,ih,prefixDegree_single]
    rfl

theorem crossLate_degree (n k j : ℕ) :
    prefixDegree j (crossExponent (fun _ : CrossCopy n k => false))=latePrefixTotal n k j := by
  rw [crossExponent_degree]
  rfl

theorem crossVandermonde_minPrefix (n k : ℕ) :
    minimumPrefix (fun j => latePrefixTotal n k j.val) (crossVandermonde n k) := by
  classical
  intro d hn j
  by_contra hneg
  dsimp at hneg
  apply hn
  rw [crossVandermonde_expansion]
  simp only [MvPolynomial.coeff_sum,crossTerm_is_monomial]
  apply Finset.sum_eq_zero
  intro f _
  by_cases h : crossExponent f=d
  · have hmin := crossPrefix_minimal j.val f
    rw [← crossExponent_degree,h] at hmin
    omega
  · simp [MvPolynomial.coeff_monomial,h,Ne.symm h]

/-- Exact simultaneous leading component of actual cross-pair
Vandermonde product, not just term support: there is one surviving
choice vector, all later variables, with coefficient +1. -/
theorem crossVandermonde_leading (n k : ℕ) :
    leadingPrefix (fun j => latePrefixTotal n k j.val) (crossVandermonde n k)=
      MvPolynomial.monomial (crossExponent (fun _ : CrossCopy n k => false)) 1 := by
  classical
  ext d
  rw [coeff_leadingPrefix,crossVandermonde_expansion]
  simp only [MvPolynomial.coeff_sum,crossTerm_is_monomial]
  by_cases h : atMinimum (fun j => latePrefixTotal n k j.val) d
  · rw [if_pos h,Finset.sum_eq_single (fun _ : CrossCopy n k => false)]
    · simp [crossSign,MvPolynomial.coeff_monomial]
    · intro f _ hf
      have hn : crossExponent f≠d := by
        intro he
        apply hf
        funext e
        apply crossPrefix_saturation_forces_late f _ e
        intro j hj
        have hJ := h ⟨j,by omega⟩
        change latePrefixTotal n k j=prefixDegree j d at hJ
        rw [← he,crossExponent_degree] at hJ
        exact hJ.symm
      simp [MvPolynomial.coeff_monomial,hn,Ne.symm hn]
    · simp
  · rw [if_neg h]
    have hn : crossExponent (fun _ : CrossCopy n k => false)≠d := by
      intro he
      apply h
      intro j
      rw [← he,crossLate_degree]
    simp [MvPolynomial.coeff_monomial,hn,Ne.symm hn]

/-- Actual number of cross copies arriving at a specified physical
particle: k choices of copy and 2j earlier particles. -/
def arrivingEquiv {n k : ℕ} (c : Fin n × Bool) :
    {e : CrossCopy n k // later e=c} ≃ (Fin k × (Fin c.1.val × Bool)) where
  toFun e :=
    (e.val.1,(⟨(earlier e.val).1.val,by
       have h := e.val.2.prop
       change (earlier e.val).1.val<(later e.val).1.val at h
       rw [e.prop] at h
       exact h⟩,(earlier e.val).2))
  invFun u := ⟨(u.1,⟨((⟨u.2.1.val,by have h:=u.2.1.isLt; have hc:=c.1.isLt; omega⟩,u.2.2),c),u.2.1.isLt⟩),rfl⟩
  left_inv e := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      apply Prod.ext
      · apply Prod.ext
        · apply Fin.ext
          rfl
        · rfl
      · exact e.prop.symm
  right_inv u := by
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · rfl

theorem lateExponent_value (n k : ℕ) (c : Fin n × Bool) :
    crossExponent (fun _ : CrossCopy n k => false) c=2*k*c.1.val := by
  classical
  unfold crossExponent
  simp only [Finsupp.finset_sum_apply,picked,if_false,Finsupp.single_apply]
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype (p := fun e : CrossCopy n k => later e=c)
    (Finset.univ.filter _) (by intro e; simp) (fun _ => (1 : ℕ))]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [Fintype.card_congr (arrivingEquiv (k:=k) c)]
  simp
  ring

end FQHEResearch.JainCrossLeading
