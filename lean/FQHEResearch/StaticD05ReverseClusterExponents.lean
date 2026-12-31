import FQHEResearch.StaticD05ClusterTensorLift

/-! Exact disjoint-cluster exponent and pattern splitting. These are
the index maps for reverse extraction, not a new tensor assumption. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def clusterExponent (r : Fin a ⊕ Fin b ≃ Fin s) (u : Index a) (v : Index b) :
    Index s := Finsupp.equivFunOnFinite.symm (fun k => Sum.elim u v (r.symm k))

@[simp] theorem clusterExponent_left (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) (i : Fin a) :
    clusterExponent r u v (clusterLeft r i)=u i := by
  change (Finsupp.equivFunOnFinite.symm (fun k => Sum.elim u v (r.symm k))) (r (.inl i))=_
  have hc := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
    (fun k => Sum.elim u v (r.symm k))) (r (.inl i))
  simpa only [Finsupp.equivFunOnFinite_apply,Equiv.symm_apply_apply,Sum.elim_inl] using hc

@[simp] theorem clusterExponent_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) (j : Fin b) :
    clusterExponent r u v (clusterRight r j)=v j := by
  change (Finsupp.equivFunOnFinite.symm (fun k => Sum.elim u v (r.symm k))) (r (.inr j))=_
  have hc := congrFun (Finsupp.equivFunOnFinite.apply_symm_apply
    (fun k => Sum.elim u v (r.symm k))) (r (.inr j))
  simpa only [Finsupp.equivFunOnFinite_apply,Equiv.symm_apply_apply,Sum.elim_inr] using hc

def clusterExponentEquiv (r : Fin a ⊕ Fin b ≃ Fin s) : Index a × Index b ≃ Index s where
  toFun uv := clusterExponent r uv.1 uv.2
  invFun m := (Finsupp.equivFunOnFinite.symm (fun i => m (clusterLeft r i)),
    Finsupp.equivFunOnFinite.symm (fun j => m (clusterRight r j)))
  left_inv uv := by
    apply Prod.ext
    · ext i
      change clusterExponent r uv.1 uv.2 (clusterLeft r i)=uv.1 i
      exact clusterExponent_left r _ _ _
    · ext j
      change clusterExponent r uv.1 uv.2 (clusterRight r j)=uv.2 j
      exact clusterExponent_right r _ _ _
  right_inv m := by
    ext k
    obtain ⟨l,rfl⟩ := r.surjective k
    cases l with
    | inl i =>
      change clusterExponent r _ _ (clusterLeft r i)=m (clusterLeft r i)
      rw [clusterExponent_left] <;> rfl
    | inr j =>
      change clusterExponent r _ _ (clusterRight r j)=m (clusterRight r j)
      rw [clusterExponent_right] <;> rfl

theorem cluster_exponent_grade (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) :
    (∑ k,clusterExponent r u v k)=(∑ i,u i)+(∑ j,v j) := by
  calc
    _ = ∑ k : Fin a ⊕ Fin b,clusterExponent r u v (r k) :=
      (Equiv.sum_comp r (fun k=>clusterExponent r u v k)).symm
    _ = _ := by
      rw [Fintype.sum_sum_type]
      exact congrArg₂ (·+·) (Finset.sum_congr rfl fun i _ => clusterExponent_left r u v i)
        (Finset.sum_congr rfl fun j _ => clusterExponent_right r u v j)

theorem cluster_exponent_mass (r : Fin a ⊕ Fin b ≃ Fin s)
    (u : Index a) (v : Index b) :
    mass (clusterExponent r u v)=mass u*mass v := by
  unfold mass
  calc
    _ = ∏ k : Fin a ⊕ Fin b,(Nat.factorial (clusterExponent r u v (r k)):ℝ) :=
      (Equiv.prod_comp r (fun k=>(Nat.factorial (clusterExponent r u v k):ℝ))).symm
    _ = _ := by
      rw [Fintype.prod_sum_type]
      exact congrArg₂ (·*·) (Finset.prod_congr rfl fun i _ => by
        rw [show r (.inl i)=clusterLeft r i from rfl,clusterExponent_left])
        (Finset.prod_congr rfl fun j _ => by
          rw [show r (.inr j)=clusterRight r j from rfl,clusterExponent_right])

end
end FQHEResearch.StaticD05
