import FQHEResearch.JainA01PhysicalPermutations
import FQHEResearch.JainA02PhysicalH0

/-! §13. A01's spectator tensor calculation for arbitrary cluster size.
The inner ladder may act on any subcluster of the extracted particles. -/

open scoped BigOperators
namespace FQHEResearch.JainA06
open FQHEResearch.JainA02PhysicalAdjoint
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02FluxOperators
open FQHEResearch.JainA02FluxHilbert
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02FluxEigen
open FQHEResearch.JainA02LadderAlgebra
open FQHEResearch.JainA02PhysicalRelative

variable {N M k : ℕ} {J : Type*} [Fintype J]

def innerCfg (e : Fin (N+1)≃Fin (k+1)⊕J) (a : Config N M) : Config k M :=
  fun i=>a (e.symm (Sum.inl i))
def outerCfg (e : Fin (N+1)≃Fin (k+1)⊕J) (a : Config N M) : J→Fin (M+1) :=
  fun i=>a (e.symm (Sum.inr i))
def mergeCfg (e : Fin (N+1)≃Fin (k+1)⊕J) (u : Config k M) (v : J→Fin (M+1)) : Config N M :=
  fun i=>Sum.elim u v (e i)

theorem inner_merge (e : Fin (N+1)≃Fin (k+1)⊕J) (u : Config k M) (v : J→Fin (M+1)) :
    innerCfg e (mergeCfg e u v)=u := by
  funext i
  simp [innerCfg,mergeCfg]

theorem outer_merge (e : Fin (N+1)≃Fin (k+1)⊕J) (u : Config k M) (v : J→Fin (M+1)) :
    outerCfg e (mergeCfg e u v)=v := by
  funext i
  simp [outerCfg,mergeCfg]

theorem merge_split (e : Fin (N+1)≃Fin (k+1)⊕J) (a : Config N M) :
    mergeCfg e (innerCfg e a) (outerCfg e a)=a := by
  funext i
  cases h:e i with
  | inl j =>
    change Sum.elim (innerCfg e a) (outerCfg e a) (e i)=_
    rw [h]
    change a (e.symm (Sum.inl j))=a i
    rw [← h,Equiv.symm_apply_apply]
  | inr j =>
    change Sum.elim (innerCfg e a) (outerCfg e a) (e i)=_
    rw [h]
    change a (e.symm (Sum.inr j))=a i
    rw [← h,Equiv.symm_apply_apply]

def inside (e : Fin (N+1)≃Fin (k+1)⊕J) : Fin (k+1) ↪ Fin (N+1) where
  toFun i:=e.symm (Sum.inl i)
  inj' :=fun _ _ h=>Sum.inl.inj (e.symm.injective h)

def configProductEquiv (e : Fin (N+1)≃Fin (k+1)⊕J) :
    (Config k M×(J→Fin (M+1)))≃Config N M where
  toFun z:=mergeCfg e z.1 z.2
  invFun a:=(innerCfg e a,outerCfg e a)
  left_inv z:=Prod.ext (inner_merge e _ _) (outer_merge e _ _)
  right_inv a:=merge_split e a

/-- For an actual single-coordinate ladder, all other inside
coordinates and the entire spectator tuple must agree. -/
theorem sameOutside_tensor (e : Fin (N+1)≃Fin (k+1)⊕J) (i : Fin (k+1))
    (u u' : Config k M) (v v' : J→Fin (M+1)) :
    sameOutside (inside e i) (mergeCfg e u v) (mergeCfg e u' v') ↔
      sameOutside i u u'∧v=v' := by
  constructor
  · intro h
    constructor
    · intro j hj
      have hne : inside e j≠inside e i:=(inside e).injective.ne hj
      simpa [mergeCfg,inside] using h (inside e j) hne
    · funext j
      have hne : e.symm (Sum.inr j)≠inside e i := by
        intro hz
        have he:=e.symm.injective hz
        exact Sum.noConfusion he
      simpa [mergeCfg] using h (e.symm (Sum.inr j)) hne
  · rintro ⟨hu,hv⟩ j hj
    cases h:e j with
    | inl a =>
      have ha : a≠i := by
        intro hae
        apply hj
        apply e.injective
        simpa [inside,h,hae]
      simpa [mergeCfg,h] using hu a ha
    | inr a=>simp [mergeCfg,h,hv]

theorem localRaise_tensor (e : Fin (N+1)≃Fin (k+1)⊕J) (i : Fin (k+1))
    (u u' : Config k M) (v v' : J→Fin (M+1)) :
    localRaise (inside e i) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then localRaise i u' u else 0 := by
  classical
  unfold localRaise
  rw [sameOutside_tensor]
  by_cases hv:v=v' <;> simp [hv,mergeCfg,inside]

theorem localLower_tensor (e : Fin (N+1)≃Fin (k+1)⊕J) (i : Fin (k+1))
    (u u' : Config k M) (v v' : J→Fin (M+1)) :
    localLower (inside e i) (mergeCfg e u' v') (mergeCfg e u v)=
      if v=v' then localLower i u' u else 0 := by
  classical
  unfold localLower
  rw [sameOutside_tensor]
  by_cases hv:v=v' <;> simp [hv,mergeCfg,inside]

end FQHEResearch.JainA06
