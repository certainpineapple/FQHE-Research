import FQHEResearch.JainA02FiveShiftFactors
import FQHEResearch.JainA02RelativeSpecialization

open MvPolynomial Polynomial
open scoped BigOperators
namespace FQHEResearch.JainA02FiveResidualActual
open FQHEResearch.JainA02Eq15Product
open FQHEResearch.JainA02GroupingShiftBridge
open FQHEResearch.JainA02FiveShiftFactors
open FQHEResearch.JainA02FiveResidualCancel
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02RelativeSpecialization

theorem center_edge_order_sum {k s : ℕ} (a b : Fin k) (t : Fin s) (hab : a.val<b.val) :
    (∑ e : CenterEdge k,edgeOrder5 a b t (Sum.inl e.val.1) (Sum.inl e.val.2)*6)=6 := by
  classical
  let e0 : CenterEdge k := ⟨(a,b),hab⟩
  rw [Finset.sum_eq_single e0]
  · simp [e0,edgeOrder5,insideTriple]
  · intro e _ he
    have hn : ¬(insideTriple a b t (Sum.inl e.val.1)∧insideTriple a b t (Sum.inl e.val.2)) := by
      rintro ⟨h1,h2⟩
      simp [insideTriple] at h1 h2
      have hl:=e.prop
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2
      · rw [h1,h2] at hl; omega
      · exact he (Subtype.ext (Prod.ext h1 h2))
      · rw [h1,h2] at hl; omega
      · rw [h1,h2] at hl; omega
    simp [edgeOrder5,hn]
  · exact fun h=>False.elim (h (Finset.mem_univ _))

theorem mixed_edge_order_sum {k s : ℕ} (a b : Fin k) (t : Fin s) (hab : a≠b) :
    (∑ e : Fin k×Fin s,edgeOrder5 a b t (Sum.inr e.2) (Sum.inl e.1)*2)=4 := by
  classical
  have he (e : Fin k×Fin s) :
      edgeOrder5 a b t (Sum.inr e.2) (Sum.inl e.1)*2=
      (if e=(a,t) then 2 else 0)+(if e=(b,t) then 2 else 0) := by
    rcases e with ⟨i,j⟩
    by_cases h : j=t <;> by_cases ha : i=a <;> by_cases hb : i=b <;>
      simp_all [edgeOrder5,insideTriple,Prod.mk.injEq]
  simp_rw [he,Finset.sum_add_distrib]
  simp

theorem singleton_edge_order_sum {k s : ℕ} (a b : Fin k) (t : Fin s) :
    (∑ e : CenterEdge s,edgeOrder5 a b t (Sum.inr e.val.1) (Sum.inr e.val.2)*2)=0 := by
  apply Finset.sum_eq_zero
  intro e _
  have hn : ¬(insideTriple a b t (Sum.inr e.val.1)∧insideTriple a b t (Sum.inr e.val.2)) := by
    rintro ⟨h1,h2⟩
    simp [insideTriple] at h1 h2
    have hl:=e.prop
    rw [h1,h2] at hl
    omega
  simp [edgeOrder5,hn]

/-- Actual complete Eq14 factor under genuine five-point
scaling: exactly ten shift powers, nonzero leading coefficient.
This is not merely the minimum summed exponent bound. -/
theorem fiveShift_Eq14_exact {k s : ℕ} (a b : Fin k) (t : Fin s) (hab : a.val<b.val) :
    ∃ H : Polynomial (RPoly k s),
      fiveShift a b t (Eq14GroupedFactor k s)=Polynomial.X^10*H ∧ H.coeff 0≠0 := by
  classical
  let R := RPoly k s
  letI : NoZeroDivisors R := rpoly_noZeroDivisors k s
  letI : IsDomain R := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  let F₁ (e : CenterEdge k) := fiveShift a b t
    ((MvPolynomial.X (Sum.inl e.val.2)-MvPolynomial.X (Sum.inl e.val.1))^6)
  let H₁ (e : CenterEdge k) := (edgeLeading5 a b t (Sum.inl e.val.1) (Sum.inl e.val.2))^6
  let r₁ (e : CenterEdge k) := edgeOrder5 a b t (Sum.inl e.val.1) (Sum.inl e.val.2)*6
  have h₁ (e : CenterEdge k) : F₁ e=Polynomial.X^(r₁ e)*H₁ e ∧ (H₁ e).coeff 0≠0 := by
    have hn : (Sum.inl e.val.1 : U k s)≠Sum.inl e.val.2 := by
      intro h; have hl:=e.prop; rw [Sum.inl.inj h] at hl; omega
    obtain ⟨hF,hH⟩ := edge_leading5 a b t _ _ hn
    unfold F₁ H₁ r₁
    rw [map_pow]
    exact power_min_order _ _ _ _ hF hH
  let F₂ (e : Fin k×Fin s) := fiveShift a b t
    ((MvPolynomial.X (Sum.inl e.1)-MvPolynomial.X (Sum.inr e.2))^2)
  let H₂ (e : Fin k×Fin s) := (edgeLeading5 a b t (Sum.inr e.2) (Sum.inl e.1))^2
  let r₂ (e : Fin k×Fin s) := edgeOrder5 a b t (Sum.inr e.2) (Sum.inl e.1)*2
  have h₂ (e : Fin k×Fin s) : F₂ e=Polynomial.X^(r₂ e)*H₂ e ∧ (H₂ e).coeff 0≠0 := by
    obtain ⟨hF,hH⟩ := edge_leading5 a b t (Sum.inr e.2) (Sum.inl e.1) (by simp)
    unfold F₂ H₂ r₂
    rw [map_pow]
    exact power_min_order _ _ _ _ hF hH
  let F₃ (e : CenterEdge s) := fiveShift a b t
    ((MvPolynomial.X (Sum.inr e.val.2)-MvPolynomial.X (Sum.inr e.val.1))^2)
  let H₃ (e : CenterEdge s) := (edgeLeading5 a b t (Sum.inr e.val.1) (Sum.inr e.val.2))^2
  let r₃ (e : CenterEdge s) := edgeOrder5 a b t (Sum.inr e.val.1) (Sum.inr e.val.2)*2
  have h₃ (e : CenterEdge s) : F₃ e=Polynomial.X^(r₃ e)*H₃ e ∧ (H₃ e).coeff 0≠0 := by
    have hn : (Sum.inr e.val.1 : U k s)≠Sum.inr e.val.2 := by
      intro h; have hl:=e.prop; rw [Sum.inr.inj h] at hl; omega
    obtain ⟨hF,hH⟩ := edge_leading5 a b t _ _ hn
    unfold F₃ H₃ r₃
    rw [map_pow]
    exact power_min_order _ _ _ _ hF hH
  obtain ⟨he₁,hh₁⟩ := product_min_order Finset.univ F₁ H₁ r₁
    (fun e _=>(h₁ e).1) (fun e _=>(h₁ e).2)
  obtain ⟨he₂,hh₂⟩ := product_min_order Finset.univ F₂ H₂ r₂
    (fun e _=>(h₂ e).1) (fun e _=>(h₂ e).2)
  obtain ⟨he₃,hh₃⟩ := product_min_order Finset.univ F₃ H₃ r₃
    (fun e _=>(h₃ e).1) (fun e _=>(h₃ e).2)
  have hab' : a≠b := fun he=>by rw [he] at hab; omega
  rw [show (∑ e,r₁ e)=6 from center_edge_order_sum a b t hab] at he₁
  rw [show (∑ e,r₂ e)=4 from mixed_edge_order_sum a b t hab'] at he₂
  rw [show (∑ e,r₃ e)=0 from singleton_edge_order_sum a b t] at he₃
  refine ⟨(∏ e,H₁ e)*(∏ e,H₂ e)*(∏ e,H₃ e),?_,?_⟩
  · unfold Eq14GroupedFactor
    simp only [map_mul,map_prod]
    change (∏ e,F₁ e)*(∏ e,F₂ e)*(∏ e,F₃ e)=_
    rw [he₁,he₂,he₃]
    ring
  · rw [coeff_mul_zero_actual,coeff_mul_zero_actual]
    exact mul_ne_zero (mul_ne_zero hh₁ hh₂) hh₃

set_option maxHeartbeats 400000 in
/-- Actual five-body relative order 11 survives grouping and
scaling to the chosen three resultant labels. -/
theorem five_relative_shift_dvd {N k s : ℕ} (ρ : Fin (N+1)→U k s)
    (S : Finset (Fin (N+1))) (o : Fin (N+1)) (a b : Fin k) (t : Fin s)
    (ho : insideTriple a b t (ρ o)) (hS : ∀ i∈S,insideTriple a b t (ρ i))
    (P₀ : P N) (hP : P₀∈relativeIdeal o S 11) :
    (Polynomial.X : Polynomial (RPoly k s))^11∣fiveShift a b t (MvPolynomial.rename ρ P₀) := by
  let F : P N→+*Polynomial (RPoly k s) := (fiveShift a b t).comp (MvPolynomial.rename ρ).toRingHom
  refine specialization_order_dvd (N:=N) (c:=11) (R:=Polynomial (RPoly k s))
    S o F (Polynomial.X : Polynomial (RPoly k s)) ?_ P₀ hP
  intro i hi
  change Polynomial.X∣fiveShift a b t (MvPolynomial.rename ρ (diff o i))
  rw [diff,map_sub,MvPolynomial.rename_X,MvPolynomial.rename_X]
  by_cases h : ρ o=ρ i
  · rw [h,sub_self,map_zero]
    exact dvd_zero _
  · obtain ⟨he,_⟩ := edge_leading5 a b t (ρ o) (ρ i) h
    rw [he]
    unfold edgeOrder5
    simp [ho,hS i hi]

/-- Physical Eq14 residual T vanishes at the true five-point
coincidence, because its extracted factor has EXACT degree ten
and the actual original relative order is eleven. -/
theorem residual_five_zero {k s : ℕ} (a b : Fin k) (t : Fin s) (hab : a.val<b.val)
    (P₀ T : RPoly k s) (hP : P₀=Eq14GroupedFactor k s*T)
    (hShift : (Polynomial.X : Polynomial (RPoly k s))^11∣fiveShift a b t P₀) :
    MvPolynomial.rename (collapse5 a b t) T=0 := by
  let R := RPoly k s
  letI : NoZeroDivisors R := rpoly_noZeroDivisors k s
  letI : IsDomain R := (isDomain_iff_noZeroDivisors_and_nontrivial _).2 ⟨inferInstance,inferInstance⟩
  obtain ⟨H,hF,hH⟩ := fiveShift_Eq14_exact a b t hab
  rw [hP,map_mul] at hShift
  have hz := residual_constant_zero _ _ H 10 hF hH hShift
  rw [← fiveShift_eval_zero]
  simpa [Polynomial.coeff_zero_eq_eval_zero] using hz

end FQHEResearch.JainA02FiveResidualActual
