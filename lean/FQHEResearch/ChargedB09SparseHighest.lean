import FQHEResearch.ChargedB09ExteriorEuler
import FQHEResearch.ChargedB09Witness

namespace FQHEResearch.ChargedB09

/-- Fixed old and new configurations determine the adjacent edge
uniquely, by the original integer word increment. -/
theorem exteriorEdge_unique {k h : ℕ} {S T : ExteriorRows k h}
    {a b c d : ShellRow k} (he : exteriorEdge S.val T.val a b)
    (hf : exteriorEdge S.val T.val c d) : a=c ∧ b=d := by
  obtain ⟨ha,hb,hab,_,_,hT⟩ := he
  obtain ⟨hc,hd,hcd,_,_,hT'⟩ := hf
  have h₁ := configWord_adjacent S.val a b ha hb hab
  have h₂ := configWord_adjacent S.val c d hc hd hcd
  rw [← hT] at h₁
  rw [← hT'] at h₂
  have heq : 2^a.val = 2^c.val := by
    rw [Nat.shiftLeft_eq,one_mul] at h₁ h₂
    omega
  have hac : a=c := Fin.ext (by
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact (Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)) heq
    · exact (Nat.ne_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) h)) heq)
  exact ⟨hac,Fin.ext (by rw [hac] at hab; omega)⟩

theorem trans_nodup (k q : ℕ) : (trans k q).Nodup := by
  unfold trans
  rw [List.Nodup,List.pairwise_filterMap]
  apply List.Pairwise.imp _ List.nodup_range
  intro a b hab x hx y hy hxy
  rw [Option.mem_def] at hx hy
  split at hx
  · split at hy
    · have he := congrArg Prod.fst ((Option.some.inj hx).trans (hxy.trans (Option.some.inj hy).symm))
      simp only [Nat.shiftLeft_eq,one_mul] at he
      apply hab
      by_contra hn
      rcases lt_or_gt_of_ne hn with h|h
      · have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) h
        omega
      · have hh := Nat.pow_lt_pow_right (by decide : 1 < 2) h
        omega
    · contradiction
  · contradiction

/-- A normalized exterior vector, expressed in the literal integer
row-word coefficient basis used by Highest. Outside this finite h
sector it is exactly zero. -/
noncomputable def sparseExteriorVector (k h : ℕ) (x : ExteriorHilbert k h) (r : ℕ) : ℂ := by
  classical
  exact if he : ∃ S : ExteriorRows k h, configWord S.val = r then
    x he.choose / sqrtGauge he.choose else 0

theorem sparseExteriorVector_at (k h : ℕ) (x : ExteriorHilbert k h) (S : ExteriorRows k h) :
    sparseExteriorVector k h x (configWord S.val) = x S / sqrtGauge S := by
  classical
  let he : ∃ T : ExteriorRows k h, configWord T.val = configWord S.val := ⟨S,rfl⟩
  unfold sparseExteriorVector
  rw [dif_pos he]
  have hh : he.choose = S := Subtype.ext (configWord_injective he.choose_spec)
  rw [hh]

theorem sparseExteriorVector_outside (k h : ℕ) (x : ExteriorHilbert k h) (r : ℕ)
    (hn : ¬ ∃ S : ExteriorRows k h, configWord S.val = r) :
    sparseExteriorVector k h x r = 0 := by
  classical
  unfold sparseExteriorVector
  rw [dif_neg hn]

theorem twoBit_reverse_guard (q j : ℕ) :
    (q >>> j)%4 = 2 ↔ q.testBit j = false ∧ q.testBit (j+1) = true := by
  rw [Nat.shiftRight_eq_div_pow,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod,
    decide_eq_false_iff_not,decide_eq_true_eq]
  have he : q/2^(j+1) = (q/2^j)/2 := by
    rw [pow_succ,Nat.div_div_eq_div_mul]
  rw [he]
  omega

/-- A trans term from an arbitrary word cannot enter the supported
finite exterior sector from outside it: the exact inverse adjacent
move reconstructs the old word with the same h and cardinal. -/
theorem trans_preimage_supported {k h q : ℕ} (T : ExteriorRows k h) (z : ℤ)
    (hu : (configWord T.val,z) ∈ trans k q) :
    ∃ S : ExteriorRows k h, configWord S.val = q := by
  unfold trans at hu
  obtain ⟨j,hj,he⟩ := List.mem_filterMap.mp hu
  have hbound := List.mem_range.mp hj
  split at he
  · rename_i hg
    have hh : (j≠3 ∧ j≠9) ∧ (q >>> j)%4 = 1 := by
      simpa only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] using hg
    have hterm := congrArg Prod.fst (Option.some.inj he)
    change q + (1 <<< j) = configWord T.val at hterm
    rw [Nat.shiftLeft_eq,one_mul] at hterm
    have hrel : (configWord T.val >>> j)%4 = 2 ∧ configWord T.val - (1 <<< j) = q :=
      by simpa only [Nat.shiftLeft_eq,one_mul] using
        (bit_step q (configWord T.val) j).mp ⟨hh.2,hterm⟩
    let a : ShellRow k := ⟨j,by omega⟩
    let b : ShellRow k := ⟨j+1,by omega⟩
    have hab : b.val=a.val+1 := rfl
    obtain ⟨hzero,hone⟩ := (twoBit_reverse_guard (configWord T.val) j).mp hrel.1
    have ha : a ∉ T.val := by
      intro h
      have he' := (configWord_bit T.val j).mpr ⟨a,h,rfl⟩
      rw [hzero] at he'
      contradiction
    obtain ⟨b',hb',hbval⟩ := (configWord_bit T.val (j+1)).mp hone
    have hb : b ∈ T.val := (Fin.ext (show b'.val=b.val from hbval)) ▸ hb'
    let S : ExteriorRows k h :=
      ⟨adjacentMove T.val b a,reverseMove_valid T a b ha hb hab hh.1.1 hh.1.2⟩
    have haS : a ∈ S.val := by simp [S,adjacentMove]
    have hbS : b ∉ S.val := by
      have hne : b≠a := fun he => by have he' := congrArg Fin.val he; omega
      simp [S,adjacentMove,hne]
    have hT : T.val = adjacentMove S.val a b :=
      (adjacentMove_inverse T.val b a hb ha).symm
    have hsum := configWord_adjacent S.val a b haS hbS hab
    rw [← hT] at hsum
    change configWord T.val = configWord S.val + (1 <<< j) at hsum
    exact ⟨S,by omega⟩
  · contradiction

theorem pairing_trans_outside (k h : ℕ) (x : ExteriorHilbert k h) (q : ℕ)
    (hn : ¬ ∃ S : ExteriorRows k h, configWord S.val = q) :
    pairing (sparseExteriorVector k h x) (trans k q) = 0 := by
  have hz : ∀ u ∈ trans k q, sparseExteriorVector k h x u.1 = 0 := by
    intro u hu
    apply sparseExteriorVector_outside
    rintro ⟨T,hT⟩
    have he : (configWord T.val,u.2) ∈ trans k q := by
      rw [hT]
      simpa using hu
    exact hn (trans_preimage_supported T u.2 he)
  generalize trans k q = l at hz ⊢
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [pairing,hz u (List.mem_cons_self),mul_zero,zero_add]
    exact ih (fun v hv => hz v (List.mem_cons_of_mem _ hv))

end FQHEResearch.ChargedB09
