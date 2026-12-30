import FQHEResearch.ChargedC01Packet

/-! The scalar Z in (B.42), up to a fixed nonzero factor. Splitting off
one index works for every ordering of the marked points. -/

open Finset
namespace FQHEResearch.ChargedC01
noncomputable section

variable {r : ℕ} {i : Fin r}

def edge (p : ℕ) (t u : Args r) (a b : Fin r) :=
  if a < b then bond p t u a b else 1

def gauge (p : ℕ) (t u : Args r) (S : Finset (Fin r)) :=
  ∏ a ∈ S, ∏ b ∈ S, edge p t u a b

theorem gauge_reg (p : ℕ) (t : Args r) (S : Finset (Fin r)) :
    Regular (fun u => gauge p t u S) := by
  apply reg_prod S (fun a u => ∏ b ∈ S, edge p t u a b)
  intro a _
  apply reg_prod S (fun b u => edge p t u a b)
  intro b _
  by_cases hab : a < b
  · simpa only [edge,if_pos hab] using bond_reg p t a b
  · simpa only [edge,if_neg hab] using reg_const (r:=r) 1

theorem gauge_free (p : ℕ) (t : Args r) (S : Finset (Fin r)) (hs : i ∉ S) :
    Free i (fun u => gauge p t u S) := by
  refine ⟨gauge_reg _ _ _,fun u => ?_⟩
  apply prod_congr rfl
  intro a ha
  apply prod_congr rfl
  intro b hb
  have na : a ≠ i := by rintro rfl; contradiction
  have nb : b ≠ i := by rintro rfl; contradiction
  simp only [edge,bond,Function.update_of_ne na,Function.update_of_ne nb]

theorem gauge_ne (p : ℕ) {t : Args r} (ht : Function.Injective t) (S : Finset (Fin r)) :
    gauge p t 0 S ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro a _
  apply prod_ne_zero_iff.mpr
  intro b _
  rw [edge]
  split
  next h => simpa [bond] using pow_ne_zero 2 (sub_ne_zero.mpr (ht.ne h.ne))
  next => exact one_ne_zero

theorem gauge_split (p : ℕ) (t u : Args r) (i : Fin r) :
    gauge p t u univ =
      (∏ j ∈ univ.erase i, bond p t u i j) * gauge p t u (univ.erase i) := by
  let S := univ.erase i
  have he (a : Fin r) : (∏ b, edge p t u a b) =
      edge p t u a i * ∏ b ∈ S, edge p t u a b :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  change (∏ a, ∏ b, edge p t u a b) = _ * ∏ a ∈ S, ∏ b ∈ S, edge p t u a b
  rw [← mul_prod_erase _ _ (mem_univ i),he i]
  have hii : edge p t u i i = 1 := if_neg (lt_irrefl _)
  rw [hii,one_mul]
  simp_rw [he]
  rw [prod_mul_distrib,← mul_assoc,← prod_mul_distrib]
  congr 1
  apply prod_congr rfl
  intro j hj
  rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h|h
  · rw [edge,edge,if_neg (not_lt_of_ge h.le),if_pos h,one_mul,bond_symm]
  · rw [edge,edge,if_pos h,if_neg (not_lt_of_ge h.le),mul_one]

end
end FQHEResearch.ChargedC01
