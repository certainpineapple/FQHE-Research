import FQHEResearch.StaticD05ReverseClusterSliceTransport
import FQHEResearch.StaticD05PairChartCommon

/-! Actual repeated-center chart acts only in the containing
cluster. Exact ring-hom identities on each labelled variable, then
the genuine spectator coefficient slice commutes with this chart. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {a b s : ℕ}

def centerHom {q : ℕ} (i j : Fin q) : P q→+*P q :=
  (zeroSlot j).comp (pairChart i j)

@[simp] theorem centerHom_C {q : ℕ} (i j : Fin q) (c : ℂ) : centerHom i j (C c)=C c := by
  change zeroSlot j (orthRotate (pairFrame i j) (C c))=_
  rw [orthRotate_C,zero_slot_C]

theorem centerHom_Xi {q : ℕ} {i j : Fin q} (hne : i≠j) :
    centerHom i j (X i)=C (pairRoot:ℂ)*X i := by
  change zeroSlot j (pairChart i j (X i))=_
  rw [pair_chart_Xi,map_mul,map_sub,zero_slot_C,zero_slot_X,zero_slot_X,
    if_neg hne,if_pos rfl,sub_zero]

theorem centerHom_Xj {q : ℕ} {i j : Fin q} (hne : i≠j) :
    centerHom i j (X j)=C (pairRoot:ℂ)*X i := by
  change zeroSlot j (pairChart i j (X j))=_
  rw [pair_chart_Xj hne,map_mul,map_add,zero_slot_C,zero_slot_X,zero_slot_X,
    if_neg hne,if_pos rfl,add_zero]

theorem centerHom_X_other {q : ℕ} {i j k : Fin q} (hi : k≠i) (hj : k≠j) :
    centerHom i j (X k)=X k := by
  change zeroSlot j (pairChart i j (X k))=_
  have hc : pairChart i j (X k)=X k := by
    simp [pairChart,pairFrame,hi,hj,linear,pairUnit,apply_ite,ite_mul]
  rw [hc,zero_slot_X,if_neg hj]

theorem centerHom_cluster_left (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (f : P a) :
    centerHom (clusterLeft r i) (clusterLeft r j) (rename (clusterLeft r) f)=
      rename (clusterLeft r) (centerHom i j f) := by
  have hinj : Function.Injective (clusterLeft r) := r.injective.comp Sum.inl_injective
  have H : (centerHom (clusterLeft r i) (clusterLeft r j)).comp (rename (clusterLeft r)).toRingHom=
      (rename (clusterLeft r)).toRingHom.comp (centerHom i j) := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro k
      change centerHom (clusterLeft r i) (clusterLeft r j)
        (rename (clusterLeft r) (X k))=rename (clusterLeft r) (centerHom i j (X k))
      by_cases hi : k=i
      · subst k
        rw [rename_X,centerHom_Xi (fun h=>hne (hinj h)),centerHom_Xi hne,map_mul,rename_C,rename_X]
      · by_cases hj : k=j
        · subst k
          rw [rename_X,centerHom_Xj (fun h=>hne (hinj h)),centerHom_Xj hne,map_mul,rename_C,rename_X]
        · rw [rename_X,centerHom_X_other (fun h=>hi (hinj h)) (fun h=>hj (hinj h)),
            centerHom_X_other hi hj,rename_X]
  exact DFunLike.congr_fun H f

theorem centerHom_cluster_right (r : Fin a ⊕ Fin b ≃ Fin s)
    (i j : Fin a) (g : P b) :
    centerHom (clusterLeft r i) (clusterLeft r j) (rename (clusterRight r) g)=
      rename (clusterRight r) g := by
  have hne (k : Fin a) (l : Fin b) : clusterRight r l≠clusterLeft r k :=
    fun h=>Sum.noConfusion (r.injective h)
  have H : (centerHom (clusterLeft r i) (clusterLeft r j)).comp (rename (clusterRight r)).toRingHom=
      (rename (clusterRight r)).toRingHom := by
    apply ringHom_ext
    · intro c; simp [RingHom.comp_apply]
    · intro k
      change centerHom (clusterLeft r i) (clusterLeft r j)
        (rename (clusterRight r) (X k))=rename (clusterRight r) (X k)
      rw [rename_X,centerHom_X_other (hne i k) (hne j k)]
  exact DFunLike.congr_fun H g

theorem cluster_right_slice_center_read (r : Fin a ⊕ Fin b ≃ Fin s)
    {i j : Fin a} (hne : i≠j) (v : Index b) (f : P s) :
    clusterRightSlice r v (pairCenterRead (clusterLeft r i) (clusterLeft r j) f)=
      pairCenterRead i j (clusterRightSlice r v f) :=
  cluster_right_slice_transport r _ _ (centerHom_cluster_left r hne)
    (centerHom_cluster_right r i j) v f

end
end FQHEResearch.StaticD05
