import FQHEResearch.StaticD03World

/-! Norm of the symmetrized product, including the stabilizer
multiplicity for repeated bosonic orbitals. The unnormalized
one-particle mass is measured relative to the uniform sphere. -/

namespace FQHEResearch.StaticD03.Sphere
open Chart Filter Equiv
noncomputable section

variable {S T U : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
  [DecidableEq U]

theorem split_metric (p : ℕ) (g : U → ℝ) (D : U → Bool)
    (x y : S → U) (z w : T → U)
    (hx : ∀ i, D (x i) = true) (hy : ∀ i, D (y i) = true)
    (hz : ∀ i, D (z i) = false) (hw : ∀ i, D (w i) = false) :
    signedSum p (overlap g) (Sum.elim x z) (Sum.elim y w) =
    signedSum p (overlap g) x y * signedSum p (overlap g) z w := by
  have hl (i) : D (Sum.elim x z i) = tag i := by cases i <;> simp [tag, hx, hz]
  have hr (i) : D (Sum.elim y w i) = tag i := by cases i <;> simp [tag, hy, hw]
  have ht (σ : Perm (S ⊕ T)) (h : overlap g (Sum.elim x z) (Sum.elim y w ∘ σ) ≠ 0) :
      preserve σ := by
    rw [overlap_eq] at h
    split_ifs at h with he
    · intro i
      exact (hr (σ i)).symm.trans ((congrArg D (congrFun he i).symm).trans (hl i))
    · exact (h rfl).elim
  unfold signedSum
  rw [sum_preserving _ _ ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [overlap, Fintype.prod_sum_type, bothPerm]
  <;> ring

variable {l d e : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {f : Plane.P 3} {g : Plane.P 2} (A : Sector l d f ι) (B : Sector l e g κ)

def innerEntry (p N : ℕ) := signedSum (S := Five) p (overlap (worldG N))

theorem inside_metric [DecidableEq ι] [DecidableEq κ] (a b : ι × κ) :
    ∀ᶠ N : ℕ in atTop,
      innerEntry (l+1) N (inside A B N a) (inside A B N b) =
        (if a.1 = b.1 then A.localBlock.metric (1/N) a.1 else 0) *
        (if a.2 = b.2 then B.localBlock.metric (1/N) a.2 else 0) := by
  let u := A.words
  let v := B.words
  filter_upwards [
    overlap_local l true (u a.1) (u b.1), overlap_local l false (v a.2) (v b.2),
    eventually_all.mpr fun i => place_eventual true (u a.1 i),
    eventually_all.mpr fun i => place_eventual true (u b.1 i),
    eventually_all.mpr fun i => place_eventual false (v a.2 i),
    eventually_all.mpr fun i => place_eventual false (v b.2 i)] with N hc hd hx hy hz hw
  have he := split_metric (l+1) (worldG N) (left N)
    (place N true ∘ u a.1) (place N true ∘ u b.1)
    (place N false ∘ v a.2) (place N false ∘ v b.2)
    (fun i => (hx i).2.1) (fun i => (hy i).2.1) (fun i => (hz i).2.1) (fun i => (hw i).2.1)
  rw [hc, hd] at he
  exact he.trans (congrArg₂ (· * ·) (metric_sum u A.basis.separated _ _ _)
    (metric_sum v B.basis.separated _ _ _))

end
end FQHEResearch.StaticD03.Sphere