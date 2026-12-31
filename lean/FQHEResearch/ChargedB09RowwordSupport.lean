import FQHEResearch.ChargedB09HighestMatrix
import FQHEResearch.ChargedB09ReadoutTotal

namespace FQHEResearch.ChargedB09

theorem configWord_bound {k : ℕ} (S : Finset (ShellRow k)) :
    configWord S < 2^(14+2*k) := by
  have he : configWord S % 2^(14+2*k) = configWord S := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < 14+2*k
    · simp [hj]
    · have hz : (configWord S).testBit j = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        obtain ⟨i,_,he⟩ := (configWord_bit S j).mp h
        have hi := i.isLt
        omega
      simp [hj,hz]
  have hh := Nat.mod_lt (configWord S) (Nat.two_pow_pos (14+2*k))
  rwa [he] at hh

theorem occupied_configWord_mem {k h : ℕ} (S : ExteriorRows k h) (j : ℕ) :
    j ∈ occupied k (configWord S.val) ↔ ∃ i : Fin 8, (exteriorPick S i).val = j := by
  rw [occupied_mem_bit,configWord_bit]
  constructor
  · rintro ⟨_,a,ha,haj⟩
    have hm : a ∈ Set.range (exteriorPick S) := by rw [exteriorPick_range]; exact ha
    obtain ⟨i,hi⟩ := hm
    exact ⟨i,(congrArg Fin.val hi).trans haj⟩
  · rintro ⟨i,rfl⟩
    exact ⟨(exteriorPick S i).isLt,exteriorPick S i,exteriorPick_mem S i,rfl⟩

theorem occupied_configWord_length {k h : ℕ} (S : ExteriorRows k h) :
    (occupied k (configWord S.val)).length = 8 := by
  let l := List.ofFn (fun i => (exteriorPick S i).val)
  have hn : l.Nodup := List.nodup_ofFn.mpr (fun i j he =>
    (exteriorPick_strictMono S).injective (Fin.ext he))
  have hp : (occupied k (configWord S.val)).Perm l := by
    apply (List.perm_ext_iff_of_nodup (occupied_nodup _ _) hn).mpr
    intro j
    rw [occupied_configWord_mem]
    simp only [l,List.mem_ofFn]
  rw [hp.length_eq,List.length_ofFn]

theorem selectedRow_configWord {k h : ℕ} (S : ExteriorRows k h) :
    selectedRow k (configWord S.val) (occupied_configWord_length S) =
      fun i => (exteriorPick S i).val := by
  apply ((selectedRow_strictMono _ _ _).range_inj
    (show StrictMono (fun i => (exteriorPick S i).val) from exteriorPick_strictMono S)).mp
  ext j
  constructor
  · rintro ⟨i,rfl⟩
    exact (occupied_configWord_mem S _).mp (selectedRow_mem _ _ _ i)
  · rintro ⟨i,hi⟩
    exact selectedRow_has _ _ _ ((occupied_configWord_mem S _).mpr ⟨i,hi⟩)

theorem occupied_configWord_list {k h : ℕ} (S : ExteriorRows k h) :
    occupied k (configWord S.val) = List.ofFn (fun i => (exteriorPick S i).val) := by
  rw [← selectedRow_configWord S,selectedRow_list]

private theorem count_as_sum {α : Type*} (l : List α) (p : α → Bool) :
    (l.filter p).length = (l.map fun a => if p a then (1:ℕ) else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a <;> simp [h,ih,Nat.add_comm]

theorem occupied_configWord_highCount {k h : ℕ} (S : ExteriorRows k h) :
    ((occupied k (configWord S.val)).filter (fun a => decide (10 ≤ a))).length = h := by
  rw [occupied_configWord_list,count_as_sum,List.map_ofFn,Fin.sum_ofFn]
  simp only [Function.comp_apply,decide_eq_true_eq]
  rw [exteriorPick_sum S (fun a : ShellRow k => if 10 ≤ a.val then (1:ℕ) else 0)]
  change (∑ i ∈ S.val, if 10 ≤ i.val then 1 else 0) = h
  rw [← Finset.sum_filter]
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, highRows] using S.property.2

theorem configWord_valid {k h L : ℕ} (S : ExteriorRows k h) (hg : ExteriorGrade S L) :
    valid k h L (configWord S.val) = true := by
  unfold valid
  have hlevel : ((occupied k (configWord S.val)).map (level k)).sum = exteriorLevelSum S := by
    rw [occupied_configWord_list,List.map_ofFn,Fin.sum_ofFn]
    rfl
  have horbit : ((occupied k (configWord S.val)).map orbit).sum = exteriorOrbitSum S := by
    rw [occupied_configWord_list,List.map_ofFn,Fin.sum_ofFn]
    rfl
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  exact ⟨⟨⟨configWord_bound S.val,occupied_configWord_length S⟩,
    occupied_configWord_highCount S⟩,by rw [hlevel,horbit]; exact hg⟩

/-- The actual sparse coefficient vector has original Supported
predicate, derived from the fixed-degree exterior preimage. -/
theorem sparseExteriorVector_supported (k h L : ℕ) (x : ExteriorHilbert k h)
    (hg : ∀ S, x S ≠ 0 → ExteriorGrade S L) :
    Supported k h L (sparseExteriorVector k h x) := by
  intro r hn
  classical
  have he : ∃ S : ExteriorRows k h, configWord S.val=r := by
    by_contra he
    exact hn (sparseExteriorVector_outside k h x r he)
  obtain ⟨S,rfl⟩ := he
  have hx : x S ≠ 0 := by
    intro he
    apply hn
    rw [sparseExteriorVector_at,he,zero_div]
  exact configWord_valid S (hg S hx)

end FQHEResearch.ChargedB09
