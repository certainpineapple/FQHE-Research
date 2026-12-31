import FQHEResearch.ChargedB07Grid

/-! Internal edge counts, separating the two matched rows and
the singletons. A missing edge contributes precisely when its two
endpoints belong to the cluster. -/

namespace FQHEResearch.TwoHoles.Grid

variable {k b : ℕ} (S : Finset (V k b))

def lhs := Finset.univ.filter fun i => left i ∈ S
def rhs := Finset.univ.filter fun i => right i ∈ S
def singles := Finset.univ.filter fun i => lone i ∈ S

@[simp] theorem mem_lhs (i) : i ∈ lhs S ↔ left i ∈ S := by simp [lhs]
@[simp] theorem mem_rhs (i) : i ∈ rhs S ↔ right i ∈ S := by simp [rhs]
@[simp] theorem mem_singles (i) : i ∈ singles S ↔ lone i ∈ S := by simp [singles]

theorem sum_rows (f : V k b → ℕ) :
    ∑ u ∈ S, f u = (∑ i ∈ lhs S, f (left i)) +
      ((∑ i ∈ rhs S, f (right i)) + ∑ i ∈ singles S, f (lone i)) := by
  have he : Finset.univ.filter (fun u => u ∈ S) = S := by ext; simp
  conv_lhs => rw [← he,Finset.sum_filter,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [lhs,rhs,singles,Finset.sum_filter,Fintype.sum_sum_type,left,right,lone]

theorem size : S.card = (lhs S).card + ((rhs S).card + (singles S).card) := by
  simpa using sum_rows S (fun _ => 1)

def internal := ∑ u ∈ S, ∑ v ∈ S, edges u v

theorem cross_count {m : ℕ} (A B : Finset (Fin m)) :
    (∑ i ∈ A, ∑ j ∈ B, if i = j then 0 else 1) + (A ∩ B).card = A.card * B.card := by
  have he : (A ∩ B).card = ∑ i ∈ A, ∑ j ∈ B, if i = j then 1 else 0 := by
    simp [Finset.sum_ite_eq,← Finset.sum_filter,Finset.filter_mem_eq_inter]
  rw [he,← Finset.sum_add_distrib]
  have h (i) : (∑ j ∈ B, if i = j then 0 else 1) + (∑ j ∈ B, if i = j then 1 else 0) =
      B.card := by
    rw [← Finset.sum_add_distrib]
    simpa using Finset.sum_congr (s₁:=B) (s₂:=B) rfl
      (f:=fun j => (if i = j then 0 else 1) + (if i = j then 1 else 0 : ℕ))
      (g:=fun _ => 1) (fun j _ => by by_cases e : i = j <;> simp [e])
  simp_rw [h]
  simp

theorem count :
    let l := (lhs S).card
    let r := (rhs S).card
    let u := (singles S).card
    internal S + l + r + u + (lhs S ∩ rhs S).card =
      l*l + r*r + u*u + l*r + l*u + r*u := by
  dsimp only
  have hl := cross_count (lhs S) (lhs S)
  have hr := cross_count (rhs S) (rhs S)
  have hu := cross_count (singles S) (singles S)
  have hc := cross_count (lhs S) (rhs S)
  rw [Finset.inter_self] at hl hr hu
  unfold internal
  simp only [sum_rows S,left,right,lone,edges,Finset.sum_add_distrib,Finset.sum_const_zero,
    Finset.sum_const,smul_eq_mul,mul_one,add_zero,zero_add]
  omega

end FQHEResearch.TwoHoles.Grid
