import FQHEResearch.StaticD04AxisVacuum
import FQHEResearch.StaticD05Relative

/-! A genuine coordinate-free converse: homogeneous polynomials in
the uniform center vacuum are relative polynomials in the original
inductive definition. This is needed for reverse lift extraction. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

private theorem rel_finset_sum {T : Type*} (S : Finset T) {d : ℕ}
    (f : T → P s) (hf : ∀ i ∈ S, Relative s d (f i)) :
    Relative s d (∑ i ∈ S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.zero (n:=s) d)
  | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).add
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem rel_finset_prod {T : Type*} (S : Finset T)
    (d : T → ℕ) (f : T → P s) (hf : ∀ i ∈ S, Relative s (d i) (f i)) :
    Relative s (∑ i ∈ S,d i) (∏ i ∈ S,f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (Relative.const (n:=s) 1)
  | insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi]
      exact (hf i (Finset.mem_insert_self i S)).mul
        (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem rel_pow {f : P s} {d : ℕ} (hf : Relative s d f) (m : ℕ) :
    Relative s (m*d) (f^m) := by
  induction m with
  | zero => simpa using (Relative.const (n:=s) 1)
  | succ m hm => rw [pow_succ,Nat.succ_mul]; exact hm.mul hf

theorem axisVacuum_X_relative (v : Axis s) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) (i : Fin s) : Relative s 1 (axisVacuum v (X i)) := by
  have hs : (∑ j : Fin s, C (v i:ℂ)*C (v j:ℂ) : P s)=1 := by
    have h (j : Fin s) : (C (v i:ℂ)*C (v j:ℂ) : P s) = C ((v j*v j:ℝ):ℂ) := by
      rw [hc i j,Complex.ofReal_mul,map_mul]
    simp only [h]
    rw [← map_sum,← Complex.ofReal_sum,← dot,hv]
    simp
  have he : (∑ j : Fin s, (C (v i:ℂ)*C (v j:ℂ))*(X i-X j)) =
      axisVacuum v (X i) := by
    simp only [mul_sub,Finset.sum_sub_distrib]
    rw [← Finset.sum_mul,hs,one_mul,axisVacuum_X,linear,Finset.mul_sum]
    simp only [mul_assoc]
  rw [← he]
  apply rel_finset_sum
  intro j _
  rw [← map_mul]
  simpa only [pow_one] using (relative_difference_pow j i 1).scale
    ((v i:ℂ)*(v j:ℂ))

theorem axisVacuum_relative (v : Axis s) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) {d : ℕ} {f : P s} (hf : f.IsHomogeneous d) :
    Relative s d (axisVacuum v f) := by
  rw [← support_sum_monomial_coeff f,map_sum]
  apply rel_finset_sum
  intro m hm
  have hd := grade_sum hf (mem_support_iff.mp hm)
  rw [monomial_eq,Finsupp.prod,map_mul,map_prod,axisVacuum_C]
  simp only [map_pow]
  have hprod := rel_finset_prod m.support (fun i=>m i)
    (fun i=>axisVacuum v (X i)^m i) (fun i _=>by
      simpa only [mul_one] using rel_pow (axisVacuum_X_relative v hv hc i) (m i))
  have hs : ∑ i ∈ m.support,m i=d := by
    calc
      _ = ∑ i : Fin s,m i := Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
        Finsupp.not_mem_support_iff.mp hi)
      _ = d := hd
  rw [hs] at hprod
  exact hprod.scale _

theorem relative_of_uniform_vacuum (v : Axis s) (hv : dot v v=1)
    (hc : ∀ i j,v i=v j) {d : ℕ} {f : P s} (hf : f.IsHomogeneous d)
    (hzero : lower v f=0) : Relative s d f := by
  rw [← axisVacuum_of_lower_zero v hv hzero]
  exact axisVacuum_relative v hv hc hf

end
end FQHEResearch.StaticD05
