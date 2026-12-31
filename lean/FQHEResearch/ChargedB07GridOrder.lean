import FQHEResearch.ChargedB07GridBound
import FQHEResearch.ChargedB07GridLift
import FQHEResearch.JainA02TargetClusterOrder

/-! The single vanishing condition on a split coefficient suffices
to impose every three-, four- and five-body order on the lift. -/

open MvPolynomial
namespace FQHEResearch.TwoHoles.Grid
open JainA02RelativeIdeal JainA02RelativeOrderExact JainA02OffsetScaling
open JainA02DeltaRelativeMinimum JainA02TargetClusterOrder JainA02CenteredCoordinates

variable {k b n : ℕ}

def Pin (P : Poly k b) : Prop :=
  ∀ {I : Type} (f : V k b → I) (i j : Fin k) (t : Fin b), i ≠ j →
    f (left i) = f (lone t) → f (right i) = f (lone t) →
    f (left j) = f (lone t) → f (right j) = f (lone t) → rename f P = 0

theorem order_one (S : Finset (Fin (n+1))) (o : Fin (n+1)) (F : P n)
    (h : rename (collapseCluster S o) F = 0) : F ∈ relativeIdeal o S 1 := by
  rw [relative_order_iff,order_iff_scale_dvd,pow_one,Polynomial.X_dvd_iff]
  have he : (offsetScale (S.erase o) (centerMap S o F)).coeff 0 =
      rename (collapseCluster S o) F := by
    clear h
    induction F using MvPolynomial.induction_on with
    | C c => simp [centerMap,offsetScale]
    | add f g hf hg => rw [map_add,map_add,Polynomial.coeff_add,hf,hg,map_add]
    | mul_X f i hf =>
      rw [map_mul,map_mul,Polynomial.mul_coeff_zero,hf,centered_scaled_X]
      simp [Polynomial.mul_coeff_zero]
  exact he.trans h

theorem raw_order (e : V k b ≃ Fin (n+1)) (S : Finset (Fin (n+1))) (o : Fin (n+1))
    (m : ℕ) (hm : m ≤ internal (S.map e.symm.toEmbedding)) :
    rename e (raw k b) ∈ relativeIdeal o S m := by
  let T := S.map e.symm.toEmbedding
  have mem (u : V k b) (hu : u ∈ T) : e u ∈ S := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
    simpa using hi
  rw [relative_order_iff,order_iff_scale_dvd]
  apply dvd_trans (pow_dvd_pow (Polynomial.X : Polynomial (P n)) hm)
  unfold internal raw
  simp only [← Finset.prod_pow_eq_pow_sum,map_prod,map_pow,map_sub,rename_X]
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T _ _ (Finset.subset_univ T))
  apply Finset.prod_dvd_prod_of_dvd
  intro u hu
  apply dvd_trans _ (Finset.prod_dvd_prod_of_subset T _ _ (Finset.subset_univ T))
  apply Finset.prod_dvd_prod_of_dvd
  intro v hv
  apply pow_dvd_pow_of_dvd
  rw [centered_scaled_X,centered_scaled_X]
  simp only [collapseCluster,if_pos (mem u hu),if_pos (mem v hv),add_sub_add_left_eq_sub,
    ← mul_sub]
  exact dvd_mul_right _ _

theorem term_order (e : V k b ≃ Fin (n+1)) {A : Poly k b} (hp : Pin A)
    (S : Finset (Fin (n+1))) (o : Fin (n+1)) (hs : S.card ≤ 5) :
    rename e (raw k b*A) ∈ relativeIdeal o S (floor S.card) := by
  let T := S.map e.symm.toEmbedding
  have ht : T.card = S.card := Finset.card_map _
  rw [map_mul]
  by_cases hm : floor S.card ≤ internal T
  · exact Ideal.mul_mem_right _ _ (raw_order e S o _ hm)
  have h : internal T < floor T.card := by rw [ht]; exact lt_of_not_ge hm
  have h' : T.card ≤ 5 := ht.le.trans hs
  obtain ⟨i,j,t,hij,ha,hb,hc,hd,he⟩ := short_labels h' h
  have eq (u : V k b) (hu : u ∈ T) : collapseCluster S o (e u) = o := by
    obtain ⟨l,hl,rfl⟩ := Finset.mem_map.mp hu
    simp [collapseCluster,hl]
  have hx : rename e A ∈ relativeIdeal o S 1 := by
    apply order_one
    rw [rename_rename]
    apply hp _ i j t hij <;> simp only [Function.comp_apply,eq _ ha,eq _ hb,eq _ hc,eq _ hd,eq _ he]
  rw [← ht,(short h' h).1]
  exact relative_mul S o 10 1 _ _ (raw_order e S o _ (short h' h).2.1.ge) hx

end FQHEResearch.TwoHoles.Grid
