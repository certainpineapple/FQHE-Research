import FQHEResearch.StaticD06Certificate
import FQHEResearch.StaticD06Window

/-! Integer cross multiplication for the finite search. Each stored
row begins with the low equation, followed by the scaled solution,
whose first entry also serves as the denominator. -/

namespace FQHEResearch.StaticD06
open StaticD03.TK

abbrev Singles := ℕ → List ℤ
abbrev Joints := ℕ → ℕ → List ℤ

def rhs (v : List ℤ) := v.getD 0 0
def den (v : List ℤ) := v.getD 1 0
def jointVec (v : List ℤ) (i l : I) := v.getD (1+3*i.val+l.val) 0

def numerator (j k : ℕ) (x y z : List ℤ) :=
  rhs z * den x * den y - rhs x * k.factorial * den y * den z -
    rhs y * j.factorial * den x * den z

def denominator (j k : ℕ) (x y z : List ℤ) :=
  den z * den x * den y * j.factorial * k.factorial

def Verified (p j k : ℕ) (x y z : List ℤ) : Prop :=
  SingleCheck p j (vec x.tail) (den x) (rhs x) ∧
  SingleCheck p k (vec y.tail) (den y) (rhs y) ∧
  JointCheck p j k (jointVec z) (den z) (rhs z) ∧
  0 < denominator j k x y z

instance (p j k : ℕ) (x y z : List ℤ) : Decidable (Verified p j k x y z) := by
  unfold Verified
  infer_instance

theorem verified_excess {p j k : ℕ} {x y z : List ℤ} (h : Verified p j k x y z) :
    excess p j k = (numerator j k x y z : ℝ) / denominator j k x y z := by
  obtain ⟨hx,hy,hz,_⟩ := h
  have a : (den x : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hx.2.1
  have b : (den y : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hy.2.1
  have c : (den z : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hz.2.1
  have u : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have v : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [excess,joint_solution _ hz,single_solution _ hx,single_solution _ hy,numerator,denominator]
  push_cast
  field_simp
  ring

variable (s : Singles) (t : Joints)

def Search (p ε a b : ℕ) (n d : ℤ) (s : Singles) (t : Joints) : Prop :=
  Allowed p ε a b ∧ b ≤ 6 ∧ 0 < d ∧ Verified p a b (s a) (s b) (t a b) ∧
  numerator a b (s a) (s b) (t a b) * d = n * denominator a b (s a) (s b) (t a b) ∧
  ∀ j k : Fin 7, Allowed p ε j.val k.val →
    Verified p j k (s j) (s k) (t j k) ∧
    numerator j k (s j) (s k) (t j k) * d ≤ n * denominator j k (s j) (s k) (t j k)

instance (p ε a b : ℕ) (n d : ℤ) : Decidable (Search p ε a b n d s t) := by
  unfold Search
  infer_instance

theorem search_correct {p ε a b : ℕ} {n d : ℤ} (h : Search p ε a b n d s t) :
    WindowMax p ε a b ((n:ℝ)/d) := by
  obtain ⟨ha,hb,hd,hv,he,hu⟩ := h
  have hp : (0:ℝ) < d := Int.cast_pos.mpr hd
  refine ⟨ha,hb,?_,?_⟩
  · have hm : (0:ℝ) < denominator a b (s a) (s b) (t a b) :=
      Int.cast_pos.mpr hv.2.2.2
    rw [verified_excess hv,div_eq_div_iff hm.ne' hp.ne']
    exact_mod_cast he
  · intro j k hjk hk
    have hj := hjk.1.trans hk
    obtain ⟨hw,hl⟩ := hu ⟨j,by omega⟩ ⟨k,by omega⟩ hjk
    have hm : (0:ℝ) < denominator j k (s j) (s k) (t j k) := Int.cast_pos.mpr hw.2.2.2
    rw [verified_excess hw,div_le_div_iff₀ hm hp]
    exact_mod_cast hl

end FQHEResearch.StaticD06
