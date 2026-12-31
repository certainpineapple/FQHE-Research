import FQHEResearch.StaticD05ClusterPairIntegral

/-! Exact actual D.2 pair energy of a disjoint tensor lift:
local pair energy times the sum of spectator guiding norms.
The cyclotron spectator pattern is summed orthogonally as in D.2. -/
namespace FQHEResearch.StaticD05.Sector
open MeasureTheory StaticD03.Plane StaticD01 MvPolynomial
open scoped StaticD04
noncomputable section

variable {a b s : ℕ}

def clusterPatternSplit (r : Fin a ⊕ Fin b ≃ Fin s) :
    Pattern s ≃ Pattern a × Pattern b where
  toFun w := (w ∘ clusterLeft r,w ∘ clusterRight r)
  invFun w k := Sum.elim w.1 w.2 (r.symm k)
  left_inv w := by
    funext k
    obtain ⟨l,rfl⟩ := r.surjective k
    cases l <;> simp [clusterLeft,clusterRight,Function.comp_def]
  right_inv w := by
    apply Prod.ext <;> funext k <;> simp [clusterLeft,clusterRight,Function.comp_def]

theorem cluster_left_contact (r : Fin a ⊕ Fin b ≃ Fin s)
    (i j : Fin a) (p : ℕ) (F : Wave a) (G : Wave b) :
    contact (clusterLeft r i) (clusterLeft r j) p (clusterTensorLift r F G) =
      contact i j p F * waveFischerMass G := by
  unfold contact
  simp_rw [cluster_pair_jet_integral]
  let E := clusterPatternSplit r
  have he (w : Pattern s) :
      (∑ o : Order p,
        if w (clusterLeft r i)=false ∧ w (clusterLeft r j)=false ∧
          (o.val.1.val+o.val.2.val+1)%2=p%2 then
          (∫ u, ‖StaticD01.Plane.coeffAt o
            (series i j F (w ∘ clusterLeft r) (gaussian i u))‖^2 ∂sphere a) *
            size (G (w ∘ clusterRight r)) else 0) =
      (∑ o : Order p, if (E w).1 i=false ∧ (E w).1 j=false ∧
          (o.val.1.val+o.val.2.val+1)%2=p%2 then
        (∫ u, ‖StaticD01.Plane.coeffAt o
          (series i j F (E w).1 (gaussian i u))‖^2 ∂sphere a) else 0) *
        size (G (E w).2) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun o _ => ?_
    change _ = _
    split_ifs <;> simp_all [E,clusterPatternSplit,Function.comp_apply]
  simp_rw [he]
  let Q : Pattern a × Pattern b → ℝ := fun z =>
    (∑ o : Order p, if z.1 i=false ∧ z.1 j=false ∧
        (o.val.1.val+o.val.2.val+1)%2=p%2 then
      (∫ u, ‖StaticD01.Plane.coeffAt o
        (series i j F z.1 (gaussian i u))‖^2 ∂sphere a) else 0)*size (G z.2)
  change planeWeight p/2*(∑ w : Pattern s,Q (E w))=_
  rw [Equiv.sum_comp E Q,Fintype.sum_prod_type]
  dsimp only [Q]
  simp only [← Finset.mul_sum,← Finset.sum_mul,gaussian_norm,waveFischerMass,mul_assoc]

end
end FQHEResearch.StaticD05.Sector
