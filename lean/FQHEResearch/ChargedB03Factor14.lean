import FQHEResearch.ChargedB03PairsCut

/-! Isolate all sixteen forced powers of the two pairs and the
two selected free coordinates in B.22. -/

open MvPolynomial
namespace FQHEResearch.SingleHole.Sites
open JainA02GroupingShiftBridge JainA02FiveShiftFactors JainA02Eq15Product

variable {k s : ℕ} (q : Sites k s)

noncomputable def cross (l : Fin k) (r : Fin s) : RPoly k s :=
  (X (Sum.inl l)-X (Sum.inr r))^2

noncomputable def inside : RPoly k s :=
  (X (Sum.inl q.j)-X (Sum.inl q.i))^6 *
    (cross q.i q.t * cross q.i q.u * (cross q.j q.t * cross q.j q.u)) *
    (X (Sum.inr q.u)-X (Sum.inr q.t))^2

theorem mixed_rest :
    ∃ R, rename q.pin R ≠ 0 ∧
      (∏ e : Fin k × Fin s, cross e.1 e.2) =
        (cross q.i q.t * cross q.i q.u * (cross q.j q.t * cross q.j q.u)) * R := by
  let S : Finset (Fin k × Fin s) := {q.i,q.j} ×ˢ {q.t,q.u}
  have hn (e : Fin k × Fin s) (he : e ∉ S) : rename q.pin (cross e.1 e.2) ≠ 0 := by
    rw [cross,map_pow,map_sub,rename_X,rename_X,pin_center,pin_single]
    apply pow_ne_zero
    apply (generic_diff_prime _ _ _).ne_zero
    intro h
    apply he
    simp only [S,Finset.mem_product,Finset.mem_insert,Finset.mem_singleton]
    split_ifs at h <;> simp_all
  obtain ⟨R,hR,hg⟩ := separate (fun e : Fin k × Fin s => cross e.1 e.2) q.pin S hn
  refine ⟨R,hR,?_⟩
  rw [hg]
  simp only [S,Finset.prod_product,Finset.prod_insert (show q.i ∉ ({q.j} : Finset _) by
    simp [q.ij]),Finset.prod_insert (show q.t ∉ ({q.u} : Finset _) by simp [q.tu]),
    Finset.prod_singleton]

theorem factor :
    ∃ R : RPoly k s, rename q.pin R ≠ 0 ∧ Eq14GroupedFactor k s = q.inside * R := by
  have hw (x y : Fin k) (hne : x ≠ y)
      (he : q.pin (.inl x) = q.pin (.inl y)) :
      (x = q.i ∧ y = q.j) ∨ (x = q.j ∧ y = q.i) := by
    rw [pin_center,pin_center,Sum.inl.injEq] at he
    split_ifs at he <;> omega
  have hz (x y : Fin s) (hne : x ≠ y)
      (he : q.pin (.inr x) = q.pin (.inr y)) :
      (x = q.t ∧ y = q.u) ∨ (x = q.u ∧ y = q.t) := by
    rw [pin_single,pin_single] at he
    split_ifs at he <;> simp_all only [Sum.inr.injEq,Sum.inl_ne_inr,Sum.inr_ne_inl] <;> omega
  obtain ⟨W,hW,heW⟩ := separate_pair Sum.inl q.pin _ _ q.ij 3 hw
  obtain ⟨Z,hZ,heZ⟩ := separate_pair Sum.inr q.pin _ _ q.tu 1 hz
  obtain ⟨M,hM,heM⟩ := q.mixed_rest
  refine ⟨W*M*Z,by rw [map_mul,map_mul]; exact mul_ne_zero (mul_ne_zero hW hM) hZ,?_⟩
  norm_num at heW heZ
  unfold cross at heM
  rw [Eq14GroupedFactor,heW,heZ,heM,inside]
  unfold cross
  ring

end FQHEResearch.SingleHole.Sites
