import FQHEResearch.LaughlinE03Hermite
import FQHEResearch.LaughlinE03ResSquare
import FQHEResearch.LaughlinE03Isotropic

/-! The confluent basis is a reordering of the Sylvester rows.
The real sign only depends on the particle count. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]
open Equiv Sum

def slot (s : ℕ) : Pair (s+1) ≃ Fin (2*(s+1)) := by
  let f : Pair (s+1) → Fin (2*(s+1)) := Sum.elim
    (fun i => ⟨if i.val < s then s+i.val+2 else s,by split <;> omega⟩)
    (fun j => ⟨if j.val < s then s-1-j.val else s+1,by split <;> omega⟩)
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_,?_⟩)
  · rintro (i|i) (j|j) h <;> have he := congrArg Fin.val h <;>
      simp only [f,Sum.elim_inl,Sum.elim_inr] at he
    · exact congrArg inl (Fin.ext (by split_ifs at he <;> omega))
    · split_ifs at he <;> omega
    · split_ifs at he <;> omega
    · exact congrArg inr (Fin.ext (by split_ifs at he <;> omega))
  · simp [two_mul]

def basisSign (s : ℕ) : ℤˣ := Perm.sign ((slot s).trans (double (s+1)).symm)

def family (s : ℕ) (Z G : Polynomial R) : Pair (s+1) → Polynomial R :=
  Sum.elim (familyL s Z) (familyR s Z G)

variable {s a b m : ℕ} {Z B G : Polynomial R}

theorem family_slot (s : ℕ) (Z G : Polynomial R) (i : Pair (s+1)) :
    family s Z G i = syl s Z (G*G) (slot s i).val := by
  rcases i with i|i
  · change familyL s Z i = syl _ _ _ (if i.val < s then s+i.val+2 else s)
    rw [familyL]
    split
    · rw [syl_right (by omega), show s+i.val+2-s = i.val+2 by omega]
    · rw [syl_right le_rfl, Nat.sub_self, pow_zero, one_mul]
  · change familyR s Z G i = syl _ _ _ (if i.val < s then s-1-i.val else s+1)
    rw [familyR]
    split
    · exact (syl_left (by omega)).symm
    · rw [syl_add, pow_one]

theorem family_degree (hs : s+1 = a+b) (ha : a ≤ b) (hz : Full s Z)
    (hg : G.natDegree ≤ a) (i : Pair (s+1)) :
    (family s Z G i).natDegree < 2*(s+1) := by
  rw [family_slot]
  exact syl_bound hz (natDegree_mul_le.trans (Nat.add_le_add hg hg)) (by omega) (slot s i).isLt

theorem family_det (hs : s+1 = a+b) (hm : m+b = 2*s) (ha : a ≤ b)
    (hz : Full s Z) (hb : Full b B) (hg : G.natDegree ≤ a) (hc : G.coeff 0 = 1)
    (he : Z * Z = X^m * B) :
    (coords (family s Z G)).det = ((basisSign s : ℤ) : R) * res (s+1) b B G := by
  let M := rows (2*(s+1)) (syl s Z (G*G))
  let e := double (s+1)
  let τ := (slot s).trans e.symm
  have ht : coords (family s Z G) = (M.submatrix e e).submatrix τ id := by
    ext i j
    change (family s Z G i).coeff (e j).val = (syl s Z (G*G) (e (τ i)).val).coeff (e j).val
    rw [family_slot, show e (τ i) = slot s i by simp [τ]]
  rw [ht, det_permute, det_submatrix_equiv_self, ← res_square hs hm ha hz hb hg hc he]
  rfl

end FQHEResearch.LaughlinE03