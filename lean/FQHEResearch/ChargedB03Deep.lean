import FQHEResearch.ChargedB03Data

/-! The deep layers in B.24. A double mark exhausts the budget.
When all marks are distinct, move one onto its neighbor and use
the diagonal identity in a variable of degree zero. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02GroupingShiftBridge JainA02CompactEq14

variable {k s h : ℕ} {T : RPoly k s} {a : Fin s → Fin k} {i j : Fin k} {γ : ℝ}

theorem Balanced.no_double (B : Balanced h γ T) (hh : 2 ≤ h)
    (ha : ∀ r, occ a r ≤ 2) (hi : occ a i = 2) : data T a = 0 := by
  by_contra hn
  have hd := B.degree ha hn i
  rw [hi] at hd
  omega

theorem Balanced.separate (B : Balanced h γ T) (hh : 2 ≤ h)
    (ha : ∀ r, occ a r ≤ 1) {t : Fin s} (ht : a t = j)
    (hi : occ a i = 1) (hj : occ a j = 1) (hij : i ≠ j) : data T a = 0 := by
  let b := Function.update a t i
  have ht' : b t = i := Function.update_self _ _ _
  obtain ⟨h₁,h₂⟩ := occ_transfer ht hij.symm
  have hbi : occ b i = 2 := by unfold b; omega
  have hbj : occ b j = 0 := by unfold b; omega
  have hb (r) : occ b r ≤ 2 := by
    have he := occ_move a t i r
    have := ha r
    unfold b
    split_ifs at he <;> omega
  have he := B.diagonal hb ht' hbi hbj
  have hu : Function.update b t j = a := by simp [b,← ht]
  rw [hu,B.no_double hh hb hbi,map_zero] at he
  have hg : (γ:ℂ) ≠ 0 := by exact_mod_cast (lt_trans zero_lt_one B.large).ne'
  have hz := (mul_eq_zero.mp he.symm).resolve_left (C_ne_zero.mpr hg)
  by_contra hn
  have hd := B.degree (a:=a) (fun r => (ha r).trans (by decide)) hn i
  rw [hi,one_mul] at hd
  apply hn
  apply nodes_ext (b:=i) (S:={j}) (by simp [hij]) (by simp; omega)
  simpa using hz

theorem Balanced.deep_zero (B : Balanced h γ T) (hh : 2 ≤ h) : T = 0 := by
  apply B.toLayer.ext
  intro a ha
  rw [B.factor ha]
  suffices data T a = 0 by rw [this,mul_zero]
  by_cases hd : ∃ i, occ a i = 2
  · obtain ⟨i,hi⟩ := hd
    exact B.no_double hh ha hi
  push_neg at hd
  have hl (i) : occ a i ≤ 1 := by
    have h := ha i
    change occ a i ≤ 2 at h
    have := hd i
    omega
  have hs := B.count
  let u : Fin s := ⟨0,by omega⟩
  let t : Fin s := ⟨1,by omega⟩
  have ho (r) : occ a (a r) = 1 := le_antisymm (hl _) (Finset.card_pos.mpr
    ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)
  refine B.separate hh hl (t:=t) rfl (ho u) (ho t) ?_
  intro he
  have hm : ({u,t} : Finset (Fin s)) ⊆ Finset.univ.filter (fun r => a r = a t) := by
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl <;> simp [he]
  have hc : ({u,t} : Finset _).card ≤ occ a (a t) := Finset.card_le_card hm
  rw [ho,Finset.card_pair (show u ≠ t by simp [u,t])] at hc
  omega

end FQHEResearch.SingleHole
