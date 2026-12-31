import FQHEResearch.StaticD05FiveLiftOrbit
import FQHEResearch.StaticD05ActualInternalContact

/-! Exact algebraic embedding of fixed local 3- and 2-body lifts into
the same five-variable guiding polynomial. The product is relative,
and a direction constant on each cluster annihilates it. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s d e : ℕ}

theorem relative_rename {f : P a} (hf : Relative a d f) (r : Fin a → Fin s) :
    Relative s d (rename r f) := by
  induction hf with
  | const c => simpa using (Relative.const (n:=s) c)
  | zero m => simpa using (Relative.zero (n:=s) m)
  | add _ _ hf hg => rw [map_add]; exact hf.add hg
  | step i j _ hf => rw [map_mul,map_sub,rename_X,rename_X]; exact Relative.step _ _ hf

private theorem lower_X_coordinate (v : Axis s) (i : Fin s) :
    lower v (X i) = C (v i:ℂ) := by
  simp [lower_apply,pderiv_X,Pi.single_apply]

theorem relative_cluster_vacuum {f : P a} (hf : Relative a d f)
    (r : Fin a → Fin s) (v : Axis s) (hv : ∀ i j, v (r i)=v (r j)) :
    lower v (rename r f)=0 := by
  induction hf with
  | const c => simp [lower_apply]
  | zero m => simp
  | add _ _ hf hg => rw [map_add,map_add,hf,hg,add_zero]
  | step i j _ hf =>
    rw [map_mul,map_sub,rename_X,rename_X,lower_mul,map_sub,lower_X_coordinate,
      lower_X_coordinate,hv j i,sub_self,zero_mul,hf,mul_zero,add_zero]

def clusterLeft (r : Fin a ⊕ Fin b ≃ Fin s) : Fin a → Fin s := r ∘ Sum.inl
def clusterRight (r : Fin a ⊕ Fin b ≃ Fin s) : Fin b → Fin s := r ∘ Sum.inr

def clusterTensorLift (r : Fin a ⊕ Fin b ≃ Fin s) (F : Wave a) (G : Wave b) : Wave s :=
  fun w => rename (clusterLeft r) (F (w ∘ clusterLeft r)) *
    rename (clusterRight r) (G (w ∘ clusterRight r))

theorem bars_cluster_split (r : Fin a ⊕ Fin b ≃ Fin s) (w : Pattern s) :
    bars w = bars (w ∘ clusterLeft r) + bars (w ∘ clusterRight r) := by
  calc
    bars w = ∑ k : Fin a ⊕ Fin b, if w (r k) then 1 else 0 :=
      (Equiv.sum_comp r (fun i => if w i then (1:ℕ) else 0)).symm
    _ = _ := by rw [Fintype.sum_sum_type] <;> rfl

theorem cluster_tensor_lift_mem (r : Fin a ⊕ Fin b ≃ Fin s) {x : P a} {y : P b}
    {F : Wave a} {G : Wave b} (hF : F∈Lifts d x) (hG : G∈Lifts e y) :
    clusterTensorLift r F G ∈ Lifts (d+e) (rename (clusterLeft r) x*rename (clusterRight r) y) := by
  refine ⟨?_,fun w => ?_⟩
  · change rename (clusterLeft r) (F ((fun _ => false) ∘ clusterLeft r)) *
      rename (clusterRight r) (G ((fun _ => false) ∘ clusterRight r)) = _
    rw [show (fun _ : Fin s => false) ∘ clusterLeft r = (fun _ => false) from rfl,
      show (fun _ : Fin s => false) ∘ clusterRight r = (fun _ => false) from rfl,hF.1,hG.1]
  · have h₁ := relative_rename (hF.2 (w ∘ clusterLeft r)) (clusterLeft r)
    have h₂ := relative_rename (hG.2 (w ∘ clusterRight r)) (clusterRight r)
    change Relative s ((d+e)+bars w) (rename _ (F _) * rename _ (G _))
    rw [bars_cluster_split r w,show d+e+(bars (w ∘ clusterLeft r)+bars (w ∘ clusterRight r)) =
      d+bars (w ∘ clusterLeft r)+(e+bars (w ∘ clusterRight r)) by omega]
    exact h₁.mul h₂

theorem cluster_tensor_lift_vacuum (r : Fin a ⊕ Fin b ≃ Fin s) {x : P a} {y : P b}
    {F : Wave a} {G : Wave b} (hF : F∈Lifts d x) (hG : G∈Lifts e y)
    (v : Axis s) (hL : ∀ i j, v (clusterLeft r i)=v (clusterLeft r j))
    (hR : ∀ i j, v (clusterRight r i)=v (clusterRight r j)) (w : Pattern s) :
    lower v (clusterTensorLift r F G w)=0 := by
  unfold clusterTensorLift
  rw [lower_mul,relative_cluster_vacuum (hF.2 _) _ v hL,
    relative_cluster_vacuum (hG.2 _) _ v hR,zero_mul,mul_zero,add_zero]

end
end FQHEResearch.StaticD05
