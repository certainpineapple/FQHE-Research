import FQHEResearch.LaughlinE03ResRight

/-! The square relation matches two changes of basis: one on n ordinary
columns, the other on 2n confluent columns. -/

noncomputable section
namespace FQHEResearch.LaughlinE03
open Polynomial Matrix

variable {R : Type*} [CommRing R]

variable {s m a b : ℕ} {Z B G : Polynomial R}

theorem res_square (hs : s+1 = a+b) (hm : m+b = 2*s) (ha : a ≤ b)
    (hz : Full s Z) (hb : Full b B) (hg : G.natDegree ≤ a) (hc : G.coeff 0 = 1)
    (he : Z * Z = X^m * B) :
    res (2*(s+1)) s Z (G*G) = res (s+1) b B G := by
  have hg2 : (G*G).natDegree ≤ a+a := natDegree_mul_le.trans (Nat.add_le_add hg hg)
  rw [res_extend hz hg2 (by omega : s+(a+a) ≤ 2*(s+1)), ← add_assoc,
    res_mul_right hz hg hg hc, ← res_mul_left hz hz hg, he]
  have hx : Full m (X^m : Polynomial R) := ⟨natDegree_X_pow_le _, by simp⟩
  have heq := res_mul_left hx hb hg
  rw [res_power _ _ hc, mul_one] at heq
  rw [show s+(s+a) = m+(b+a) by omega, show s+s = m+b by omega, heq,
    show b+a = s+1 by omega]

end FQHEResearch.LaughlinE03