import Mathlib.Data.Finsupp.Order
import FQHEResearch.JainA02HighestWeightDegree

open MvPolynomial
open scoped BigOperators
namespace FQHEResearch.JainA02RelativeOrderExact
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02CenteredCoordinates
open FQHEResearch.JainA02HighestWeightDegree

def orderAtLeast {N : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (P₀ : P N) : Prop :=
  ∀ d,MvPolynomial.coeff d P₀≠0→c≤subsetDegree S d

theorem degree_add {N : ℕ} (S : Finset (Fin (N+1))) (d e : Fin (N+1)→₀ℕ) :
    subsetDegree S (d+e)=subsetDegree S d+subsetDegree S e := by
  simp [subsetDegree,Finsupp.add_apply,Finset.sum_add_distrib]

theorem degree_single {N : ℕ} (S : Finset (Fin (N+1))) (i : Fin (N+1)) :
    subsetDegree S (Finsupp.single i 1)=if i∈S then 1 else 0 := by
  classical
  unfold subsetDegree
  by_cases h : i∈S
  · rw [if_pos h,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Finsupp.single_apply,Ne.symm hj]
    · exact fun h'=>False.elim (h' h)
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : j≠i := fun he=>h (he ▸ hj)
    simp [Finsupp.single_apply,hij,Ne.symm hij]

theorem order_zero {N : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) :
    orderAtLeast S c (0:P N) := by intro d h; simp at h

theorem order_add {N : ℕ} (S : Finset (Fin (N+1))) (c : ℕ) (F G : P N)
    (hF : orderAtLeast S c F) (hG : orderAtLeast S c G) : orderAtLeast S c (F+G) := by
  intro d hd
  by_contra h
  have hf : MvPolynomial.coeff d F=0 := by by_contra hn; exact h (hF d hn)
  have hg : MvPolynomial.coeff d G=0 := by by_contra hn; exact h (hG d hn)
  rw [MvPolynomial.coeff_add,hf,hg,add_zero] at hd
  exact hd rfl

theorem order_mul {N : ℕ} (S : Finset (Fin (N+1))) (a b : ℕ) (F G : P N)
    (hF : orderAtLeast S a F) (hG : orderAtLeast S b G) :
    orderAtLeast S (a+b) (F*G) := by
  classical
  intro d hd
  by_contra hn
  apply hd
  rw [MvPolynomial.coeff_mul]
  apply Finset.sum_eq_zero
  intro e he
  have he' : e.1+e.2=d := Finset.mem_antidiagonal.mp he
  by_cases ha : MvPolynomial.coeff e.1 F=0
  · simp [ha]
  · have hb : MvPolynomial.coeff e.2 G=0 := by
      by_contra h
      have h1 := hF e.1 ha
      have h2 := hG e.2 h
      rw [← he',degree_add] at hn
      omega
    simp [hb]

theorem order_any {N : ℕ} (S : Finset (Fin (N+1))) (F : P N) : orderAtLeast S 0 F :=
  fun _ _=>Nat.zero_le _

theorem order_X {N : ℕ} (S : Finset (Fin (N+1))) (i : Fin (N+1)) (hi : i∈S) :
    orderAtLeast S 1 (X i : P N) := by
  intro d hd
  rw [MvPolynomial.X,MvPolynomial.coeff_monomial] at hd
  by_cases h : d=Finsupp.single i 1
  · rw [h,degree_single,if_pos hi]
  · simp [h,Ne.symm h] at hd

theorem center_generator_order {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (w : Fin c→{i // i∈S}) :
    orderAtLeast (S.erase o) c (centerMap S o (relativeGenerator o S w)) := by
  classical
  unfold relativeGenerator
  simp only [map_prod,center_diff _ _ _ (Subtype.prop _)]
  induction c with
  | zero => exact order_any _ _
  | succ c ih =>
    rw [Fin.prod_univ_succ]
    have h0 : orderAtLeast (S.erase o) 1 (if (w 0).val=o then 0 else X (w 0).val : P N) := by
      split_ifs with h
      · exact order_zero _ _
      · exact order_X _ _ (Finset.mem_erase.mpr ⟨h,(w 0).prop⟩)
    have ht := ih (fun i=>w i.succ)
    simpa [Nat.add_comm] using order_mul _ 1 c _ _ h0 ht

/-- Every explicit product of c relative differences has
centered order at least c, and arbitrary ideal combinations
preserve that order. -/
theorem relativeIdeal_order {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (f : P N) (hf : f∈relativeIdeal o S c) :
    orderAtLeast (S.erase o) c (centerMap S o f) := by
  classical
  unfold relativeIdeal at hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w,rfl⟩ := hg
    exact center_generator_order S o w
  | zero => rw [map_zero]; exact order_zero _ _
  | add f g hf hg hF hG => rw [map_add]; exact order_add _ _ _ _ hF hG
  | smul r f hf hF =>
    change orderAtLeast (S.erase o) c (centerMap S o (r*f))
    rw [map_mul]
    simpa using order_mul (S.erase o) 0 c _ _ (order_any _ _) hF

/-- Actual monomial of centered degree at least c contains
a product of c selected offset variables (with repetitions).
This is finite exponent arithmetic, including zero polynomial. -/
theorem monomial_factor {N : ℕ} (S : Finset (Fin (N+1))) (c : ℕ)
    (d : Fin (N+1)→₀ℕ) (r : ℂ) (hd : c≤subsetDegree S d) :
    ∃ w : Fin c→{i // i∈S},∃ G : P N,
      MvPolynomial.monomial d r=(∏ j,X (w j).val)*G := by
  classical
  induction c generalizing d with
  | zero => exact ⟨Fin.elim0,MvPolynomial.monomial d r,by simp⟩
  | succ c ih =>
    have hp : 0<subsetDegree S d := by omega
    obtain ⟨i,hi,hdi⟩ : ∃ i∈S,d i≠0 := by
      by_contra h
      push_neg at h
      have hh : subsetDegree S d=0 := Finset.sum_eq_zero h
      omega
    let e := d-Finsupp.single i 1
    have he : Finsupp.single i 1+e=d := by
      ext j
      by_cases h : j=i
      · subst j
        simp only [Finsupp.add_apply,e,Finsupp.tsub_apply,Finsupp.single_eq_same]
        omega
      · simp [e,Finsupp.single_apply,h,Ne.symm h]
    have hdeg := degree_add S (Finsupp.single i 1) e
    rw [he,degree_single,if_pos hi] at hdeg
    obtain ⟨w,G,hG⟩ := ih e (by omega)
    refine ⟨Fin.cons ⟨i,hi⟩ w,G,?_⟩
    rw [← he,Fin.prod_univ_succ]
    have hm : MvPolynomial.monomial (Finsupp.single i 1+e) r=
        (X i : P N)*MvPolynomial.monomial e r := by
      rw [MvPolynomial.X,MvPolynomial.monomial_mul,one_mul]
    rw [hm,hG]
    simp only [Fin.cons_zero,Fin.cons_succ]
    ring

/-- Converse: actual centered coefficient order implies
membership in the genuine relative difference ideal. -/
theorem order_relativeIdeal {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1))
    (f : P N) (h : orderAtLeast (S.erase o) c (centerMap S o f)) :
    f∈relativeIdeal o S c := by
  classical
  let F := centerMap S o f
  have he : F=∑ d∈F.support,MvPolynomial.monomial d (MvPolynomial.coeff d F) := MvPolynomial.as_sum F
  have hf : f=uncenterMap S o F := (center_inverse S o f).symm
  rw [hf,he,map_sum]
  apply Submodule.sum_mem
  intro d hd
  obtain ⟨w,G,hG⟩ := monomial_factor (S.erase o) c d (MvPolynomial.coeff d F)
    (h d (MvPolynomial.mem_support_iff.mp hd))
  rw [hG,map_mul,map_prod]
  let w' : Fin c→{i // i∈S} := fun j=>⟨(w j).val,(Finset.mem_erase.mp (w j).prop).2⟩
  have hprod : (∏ j,uncenterMap S o (X (w j).val))=relativeGenerator o S w' := by
    unfold relativeGenerator
    apply Finset.prod_congr rfl
    intro j _
    rw [uncenter_X,if_pos ⟨(Finset.mem_erase.mp (w j).prop).2,(Finset.mem_erase.mp (w j).prop).1⟩]
    rfl
  rw [hprod,mul_comm]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨w',rfl⟩)

/-- Exact equivalence between physical order of vanishing in
the common cluster offsets and the actual difference ideal.
This is independent of any chosen angular momentum basis. -/
theorem relative_order_iff {N c : ℕ} (S : Finset (Fin (N+1))) (o : Fin (N+1)) (f : P N) :
    f∈relativeIdeal o S c ↔ orderAtLeast (S.erase o) c (centerMap S o f) :=
  ⟨relativeIdeal_order S o f,order_relativeIdeal S o f⟩

end FQHEResearch.JainA02RelativeOrderExact
