import FQHEResearch.ChargedB03Lagrange

/-! Recover the symmetric component from a diagonal of a polynomial
of separate degree one. This is the triplet projection in B.25. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14 JainA02Eq15Product JainA02Eq15Degree

variable {k : ℕ} {A : RPoly k 3} {γ : ℝ} {i j r : Fin k}

def Affine (P : Centers k) := ∀ l, degreeOf l P ≤ 1

theorem Affine.perm {P : Centers k} (h : Affine P) (σ : Equiv.Perm (Fin k)) :
    Affine (rename σ P) := by
  intro l
  obtain ⟨u,rfl⟩ := σ.surjective l
  rw [degreeOf_rename_of_injective σ.injective]
  exact h _

theorem sym_from_diag {P : Centers k} (hir : i ≠ r) (hd : Affine P)
    (hz : rename (collapseAny r i) P = 0) :
    P + rename (Equiv.swap i r) P = 0 := by
  let σ := Equiv.swap i r
  have he : collapseAny r i ∘ σ = collapseAny r i := by
    funext u
    by_cases h : u = i
    · simp [h,σ,collapseAny]
    by_cases h' : u = r
    · simp [h',σ,collapseAny]
    unfold σ
    rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne h h']
  let D := P + rename σ P
  have hs : rename (Equiv.swap r i) D = D := by
    rw [Equiv.swap_comm]
    unfold D σ
    rw [map_add,rename_rename,show (Equiv.swap i r : Fin k → Fin k) ∘ Equiv.swap i r = id by
      funext x; simp,rename_id,AlgHom.id_apply,add_comm]
  have hzD : rename (collapseAny r i) D = 0 := by
    unfold D
    rw [map_add,rename_rename,he,hz,add_zero]
  obtain ⟨Q,hQ⟩ := generic_singleton_square r i hir.symm D hzD hs
  have hb : degreeOf i D ≤ 1 :=
    (degreeOf_add_le _ _ _).trans (max_le (hd _) (hd.perm σ _))
  change D = 0
  by_contra hn
  have h : Q ≠ 0 := fun z => hn (by rw [hQ,z,mul_zero])
  have hg := (generic_diff_prime r i hir.symm).ne_zero
  rw [hQ,generic_degree_mul _ _ _ (pow_ne_zero _ hg) h,generic_pow_degree _ _ hg,
    generic_difference_degree _ _ _ hir.symm] at hb
  simp at hb
  omega

theorem Balanced.project (B : Balanced 1 γ A) (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    triple A i j i + rename (Equiv.swap i r) (triple A i j i) =
      C (2*(γ:ℂ)) * triple A i j r := by
  let P := triple A i j i - C (γ:ℂ)*triple A i j r
  have ha : Affine P := by
    intro l
    apply (degreeOf_sub_le _ _ _).trans
    apply max_le (B.linear hij i l)
    apply (degreeOf_mul_le _ _ _).trans
    simpa using B.linear hij r l
  have hz : rename (collapseAny r i) P = 0 := by
    unfold P
    rw [map_sub,map_mul,rename_C,B.triple_diag hij hir hjr,sub_self]
  have he := sym_from_diag hir ha hz
  unfold P at he
  rw [map_sub,map_mul,rename_C,B.triple_sym hij hjr] at he
  rw [map_mul,map_ofNat]
  linear_combination he

def others (i j : Fin k) := (Finset.univ.erase i).erase j

theorem Balanced.equation (B : Balanced 1 γ A) (hij : i ≠ j) :
    let P := triple A i j i
    C (2*(γ:ℂ)) * (P + rename (Equiv.swap i j) P) +
      ∑ r ∈ others i j, (P + rename (Equiv.swap i r) P) = 0 := by
  dsimp only
  rw [B.triple_swap hij,Equiv.swap_apply_left]
  have hs : ∑ r ∈ others i j, (triple A i j i +
      rename (Equiv.swap i r) (triple A i j i)) =
      C (2*(γ:ℂ)) * ∑ r ∈ others i j, triple A i j r := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    simp only [others,Finset.mem_erase] at hr
    exact B.project hij hr.2.1.symm hr.1.symm
  rw [hs,← mul_add]
  apply mul_eq_zero_of_right
  have h := B.sum A hij
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm])] at h
  rwa [add_assoc]

end FQHEResearch.SingleHole
