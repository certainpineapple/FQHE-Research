import FQHEResearch.ChargedB09ExteriorWeight
import FQHEResearch.ChargedB09Xor
import FQHEResearch.ChargedB09Singlet

namespace FQHEResearch.ChargedB09

def configWord {k : ℕ} (S : Finset (ShellRow k)) : ℕ :=
  ∑ i ∈ S, 2^i.val

theorem configWord_bit {k : ℕ} (S : Finset (ShellRow k)) (j : ℕ) :
    (configWord S).testBit j = true ↔ ∃ i ∈ S, i.val = j := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp [configWord]
  | @insert a S ha ih =>
    have hd : 2^a.val &&& configWord S = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases he : a.val = i
      · have hz : (configWord S).testBit i = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          obtain ⟨b,hb,he'⟩ := (ih i).mp h
          exact ha (show a ∈ S from (Fin.ext (he'.trans he.symm)) ▸ hb)
        simp [Nat.testBit_and,Nat.testBit_two_pow,he,hz]
      · simp [Nat.testBit_and,Nat.testBit_two_pow,he]
    have hf : configWord (insert a S) = 2^a.val+configWord S := by
      simp only [configWord,Finset.sum_insert ha]
    rw [hf,← or_of_disjoint _ _ hd,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,
      decide_eq_true_eq,ih]
    constructor
    · rintro (h|⟨i,hi,h⟩)
      · exact ⟨a,Finset.mem_insert_self _ _,h⟩
      · exact ⟨i,Finset.mem_insert_of_mem hi,h⟩
    · rintro ⟨i,hi,h⟩
      rcases Finset.mem_insert.mp hi with hi|hi
      · subst i; exact Or.inl h
      · exact Or.inr ⟨i,hi,h⟩

theorem configWord_injective {k : ℕ} : Function.Injective (@configWord k) := by
  intro S T he
  ext i
  constructor
  · intro hi
    have ht := (configWord_bit S i.val).mpr ⟨i,hi,rfl⟩
    rw [he] at ht
    obtain ⟨j,hj,h⟩ := (configWord_bit T i.val).mp ht
    exact (Fin.ext h) ▸ hj
  · intro hi
    have ht := (configWord_bit T i.val).mpr ⟨i,hi,rfl⟩
    rw [← he] at ht
    obtain ⟨j,hj,h⟩ := (configWord_bit S i.val).mp ht
    exact (Fin.ext h) ▸ hj

theorem configWord_adjacent {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k)
    (ha : a ∈ S) (hb : b ∉ S) (hab : b.val=a.val+1) :
    configWord (adjacentMove S a b) = configWord S + (1 <<< a.val) := by
  have hbn : b ∉ S.erase a := fun h => hb (Finset.mem_erase.mp h).2
  have hq : configWord S = 2^a.val + ∑ i ∈ S.erase a,2^i.val := by
    unfold configWord
    exact (Finset.add_sum_erase S _ ha).symm
  rw [adjacentMove,configWord,Finset.sum_insert hbn,hq,Nat.shiftLeft_eq,one_mul,hab,pow_succ]
  omega

/-- The original sparse adjacent bit guard is exactly occupancy of j
and vacancy of j+1, not an extra approximation of the exterior move. -/
theorem twoBit_guard (q j : ℕ) :
    (q >>> j) % 4 = 1 ↔ q.testBit j = true ∧ q.testBit (j+1) = false := by
  rw [Nat.shiftRight_eq_div_pow,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,
    decide_eq_true_eq]
  have he : q / 2^(j+1) = (q / 2^j)/2 := by
    rw [pow_succ,Nat.div_div_eq_div_mul]
  rw [he]
  simp only [decide_eq_false_iff_not]
  omega

theorem configWord_trans_guard {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k)
    (hab : b.val = a.val+1) :
    (configWord S >>> a.val)%4 = 1 ↔ a ∈ S ∧ b ∉ S := by
  rw [twoBit_guard,← hab,Bool.eq_false_iff]
  have he (i : ShellRow k) :
      (configWord S).testBit i.val = true ↔ i ∈ S := by
    constructor
    · intro h
      obtain ⟨j,hj,he⟩ := (configWord_bit S _).mp h
      exact (Fin.ext he) ▸ hj
    · intro h
      exact (configWord_bit S _).mpr ⟨i,h,rfl⟩
  rw [he a]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun hx => hb ((he b).mpr hx)⟩
  · rintro ⟨ha,hb⟩
    exact ⟨ha,fun hx => hb ((he b).mp hx)⟩

/-- Every genuine exterior adjacent move is one actual entry of the
original transpose of the raising action. -/
theorem trans_of_adjacent {k : ℕ} (S : Finset (ShellRow k)) (a b : ShellRow k)
    (ha : a ∈ S) (hb : b ∉ S) (hab : b.val = a.val+1)
    (h3 : a.val ≠ 3) (h9 : a.val ≠ 9) :
    (configWord (adjacentMove S a b),(orbit b.val : ℤ)) ∈ trans k (configWord S) := by
  have hj : a.val < 13+2*k := by have := b.isLt; omega
  have hg := (configWord_trans_guard S a b hab).mpr ⟨ha,hb⟩
  unfold trans
  apply List.mem_filterMap.mpr
  refine ⟨a.val,List.mem_range.mpr hj,?_⟩
  rw [configWord_adjacent S a b ha hb hab]
  have horb : orbit b.val = orbit a.val+1 := by rw [hab,orbit_adjacent h3 h9]
  simp [h3,h9,hg,horb]

/-- Conversely, every term emitted by the original trans recursion
has exactly the genuine adjacent occupation move, with its literal
orbit coefficient. -/
theorem trans_configWord_iff {k : ℕ} (S : Finset (ShellRow k)) (u : Term) :
    u ∈ trans k (configWord S) ↔
      ∃ a b : ShellRow k, a ∈ S ∧ b ∉ S ∧ b.val=a.val+1 ∧
        a.val ≠ 3 ∧ a.val ≠ 9 ∧
        u = (configWord (adjacentMove S a b),(orbit b.val : ℤ)) := by
  constructor
  · intro hu
    unfold trans at hu
    obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hu
    have hbound := List.mem_range.mp hj
    split at he
    · rename_i hg
      have hh : (j ≠ 3 ∧ j ≠ 9) ∧ (configWord S >>> j)%4 = 1 := by
        simpa only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] using hg
      let a : ShellRow k := ⟨j,by omega⟩
      let b : ShellRow k := ⟨j+1,by omega⟩
      have hab : b.val = a.val+1 := rfl
      have hguard : (configWord S >>> a.val)%4 = 1 := hh.2
      obtain ⟨ha,hb⟩ := (configWord_trans_guard S a b hab).mp hguard
      have hterm := Option.some.inj he
      refine ⟨a,b,ha,hb,hab,hh.1.1,hh.1.2,?_⟩
      rw [configWord_adjacent S a b ha hb hab]
      have horb : orbit b.val = orbit j+1 := by rw [hab,orbit_adjacent hh.1.1 hh.1.2]
      rw [horb]
      exact hterm.symm
    · contradiction
  · rintro ⟨a,b,ha,hb,hab,h3,h9,rfl⟩
    exact trans_of_adjacent S a b ha hb hab h3 h9

end FQHEResearch.ChargedB09
