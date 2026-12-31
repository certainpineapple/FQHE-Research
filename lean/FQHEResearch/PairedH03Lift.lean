import FQHEResearch.PairedH03Union

/-! Lifting the two independent alphabets through (w,z) ↦ (w,w,z). -/
noncomputable section
namespace FQHEResearch.PairedH03
open Finset MvPolynomial

variable {a c s : ℕ} (e : Fin c ≃ PairVar a s)
def join : PairVar a c → PairVar a s := Sum.elim Sum.inl e

def lifted : Subalgebra ℂ (Poly (PairVar a s)) where
  carrier := {p | ∃ q : Poly (PairVar a c), separate q ∧ rename (join e) q = p}
  mul_mem' := by
    rintro p r ⟨q,⟨h,h'⟩,rfl⟩ ⟨t,⟨k,k'⟩,rfl⟩
    exact ⟨q*t,⟨fun σ => by rw [map_mul,h,k],fun σ => by rw [map_mul,h',k']⟩,map_mul _ _ _⟩
  add_mem' := by
    rintro p r ⟨q,⟨h,h'⟩,rfl⟩ ⟨t,⟨k,k'⟩,rfl⟩
    exact ⟨q+t,⟨fun σ => by rw [map_add,h,k],fun σ => by rw [map_add,h',k']⟩,map_add _ _ _⟩
  algebraMap_mem' r := ⟨C r,by simp [separate],by simp [algebraMap_eq]⟩

theorem left_lift (d : ℕ) : elemAlong (Sum.inl : Fin a → PairVar a s) d ∈ lifted e := by
  refine ⟨elemAlong Sum.inl d,⟨fun σ => ?_, fun σ => ?_⟩,?_⟩
  · rw [elemAlong,rename_rename,show Sum.map σ (id : Fin c → Fin c) ∘ Sum.inl =
      Sum.inl ∘ σ from rfl,← rename_rename, rename_esymm]
  · rw [elemAlong_comp]; rfl
  · rw [elemAlong_comp]; rfl

theorem joint_lift (d : ℕ) : elemAlong e d ∈ lifted e := by
  refine ⟨elemAlong Sum.inr d,⟨fun σ => ?_,fun σ => ?_⟩,?_⟩
  · rw [elemAlong_comp]; rfl
  · rw [elemAlong,rename_rename,show Sum.map (id : Fin a → Fin a) σ ∘ Sum.inr =
      Sum.inr ∘ σ from rfl,← rename_rename,rename_esymm]
  · rw [elemAlong_comp]; rfl

theorem right_lift (d : ℕ) : elemAlong (Sum.inr : Fin s → PairVar a s) d ∈ lifted e := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    have hh := joint_lift e d
    rw [elemAlong_union e,← add_sum_erase _ _ (show (0,d) ∈ antidiagonal d by simp),
      elemAlong_zero,one_mul] at hh
    have cancel {x y : Poly (PairVar a s)} (h : x+y ∈ lifted e) (k : y ∈ lifted e) :
        x ∈ lifted e := by simpa using (lifted e).sub_mem h k
    refine cancel hh ?_
    apply Subalgebra.sum_mem
    intro p hp
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    have he := mem_antidiagonal.mp hp
    have hl : p.2 < d := by
      by_contra h
      exact hne (Prod.ext (by simp; omega) (by simp; omega))
    exact (lifted e).mul_mem (left_lift e _) (ih p.2 hl)

theorem lift_all (p : Poly (PairVar a s)) (h : separate p) : p ∈ lifted e := by
  obtain ⟨q,rfl⟩ := (two_image p).mpr h
  clear h
  induction q using MvPolynomial.induction_on with
  | C r => simp [algebraMap_eq,show C r ∈ lifted e from (lifted e).algebraMap_mem r]
  | add p q hp hq => rw [map_add]; exact (lifted e).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,aeval_X]
    apply (lifted e).mul_mem hp
    cases i with
    | inl i => exact left_lift e (i.val+1)
    | inr i => exact right_lift e (i.val+1)

theorem graded_lift {d : ℕ} {p : Poly (PairVar a s)} (h : p ∈ pairSpace a s d) :
    ∃ q ∈ pairSpace a c d, rename (join e) q = p := by
  obtain ⟨q,hq,rfl⟩ := lift_all e p h.2
  have he (f : PairVar a c → PairVar a s) (p : Poly (PairVar a c)) :
      homogeneousComponent d (rename f p) = rename f (homogeneousComponent d p) := by
    rw [p.as_sum,map_sum,map_sum,map_sum,map_sum]
    apply sum_congr rfl
    intro i _
    have hi := isHomogeneous_monomial (d:=i) (coeff i p) rfl
    rw [homogeneousComponent_of_mem hi.rename_isHomogeneous,
      homogeneousComponent_of_mem hi]
    split <;> simp
  refine ⟨homogeneousComponent d q,⟨?_,?_⟩,?_⟩
  · exact homogeneousComponent_mem _ _
  · obtain ⟨F,hF⟩ := (two_image q).mpr hq
    rw [← hF, component_eval (w:=twoWt a c) (by intro i; cases i <;> simp [twoWt,block])
      (two_homogeneous a c)]
    exact (two_image _).mp ⟨_,rfl⟩
  · rw [← he, homogeneousComponent_of_mem (n:=d) h.1, if_pos rfl]

end FQHEResearch.PairedH03
