import FQHEResearch.ChargedB08Slater

/-! Multilinearity of the fully projected determinants and an induction
principle allowing a different span of admissible inputs in each row. -/

namespace FQHEResearch.Promotion
open Function

variable {p q m : ℕ}

theorem matrix_update (W : Fin (q+1) → Row (p*q) m) (r : Fin (q+1)) (R : Row (p*q) m)
    (π : chargedPowerCopies p (q+1)) (j : Output p q m) :
    matrix (update W r R) π j =
      (matrix W π j).updateRow r (fun i => R (input π i) (j i)) := by
  ext a i
  by_cases h : a = r
  · subst a
    simp [matrix]
  · simp [matrix,h]

private abbrev standard (n : ℕ) : DecidableEq (Fin n) := inferInstance

noncomputable def detRows (p q m : ℕ) :
    MultilinearMap ℂ (fun _ : Fin (q+1) => Row (p*q) m) (State q) where
  toFun := slater p
  map_update_add' W r R S := by
    rename_i dec
    have hd : dec = standard (q+1) := Subsingleton.elim _ _
    subst dec
    have h (π : chargedPowerCopies p (q+1)) (j : Output p q m) :
        (matrix (update W r (R+S)) π j).det = (matrix (update W r R) π j).det +
          (matrix (update W r S) π j).det := by
      simp only [matrix_update]
      exact Matrix.det_updateRow_add _ r (fun i => R (input π i) (j i))
        (fun i => S (input π i) (j i))
    rw [slater,slater,slater,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_add,← Finset.sum_add_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
    rw [h π j,mul_add]
  map_update_smul' W r z R := by
    rename_i dec
    have hd : dec = standard (q+1) := Subsingleton.elim _ _
    subst dec
    have h (π : chargedPowerCopies p (q+1)) (j : Output p q m) :
        (matrix (update W r (z • R)) π j).det = z * (matrix (update W r R) π j).det := by
      simp only [matrix_update]
      exact Matrix.det_updateRow_smul _ r z (fun i => R (input π i) (j i))
    rw [slater,slater,Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← map_smul,Finset.smul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun π _ => ?_)
    rw [h π j,smul_eq_mul,mul_left_comm]

theorem span_rows {ι V U : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (F : MultilinearMap ℂ (fun _ : ι => V) U)
    (S : ι → Set V) (L : Submodule ℂ U)
    (hs : ∀ W, (∀ i, W i ∈ S i) → F W ∈ L)
    (W : ι → V) (hw : ∀ i, W i ∈ Submodule.span ℂ (S i)) : F W ∈ L := by
  classical
  suffices ∀ T : Finset ι, ∀ W : ι → V, (∀ i ∈ T, W i ∈ Submodule.span ℂ (S i)) →
      (∀ i ∉ T, W i ∈ S i) → F W ∈ L from
    this Finset.univ W (fun i _ => hw i) (by simp)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun W _ h => hs W fun i => h i (by simp)
  | @insert r T hr ih =>
    intro W h g
    have hu (R : V) (hR : R ∈ S r) : F (update W r R) ∈ L := by
      apply ih
      · intro i hi
        rw [update_of_ne (by rintro rfl; contradiction)]
        exact h i (Finset.mem_insert_of_mem hi)
      · intro i hi
        by_cases he : i = r
        · subst i
          simpa using hR
        · rw [update_of_ne he]
          exact g i (by simp [he,hi])
    have hR := h r (Finset.mem_insert_self _ _)
    suffices F (update W r (W r)) ∈ L by simpa
    generalize W r = x at hR ⊢
    induction hR using Submodule.span_induction with
    | mem x hx => exact hu x hx
    | zero => rw [F.map_update_zero]; exact L.zero_mem
    | add x y _ _ hx hy => rw [F.map_update_add]; exact L.add_mem hx hy
    | smul c x _ hx => rw [F.map_update_smul]; exact L.smul_mem c hx

end FQHEResearch.Promotion
