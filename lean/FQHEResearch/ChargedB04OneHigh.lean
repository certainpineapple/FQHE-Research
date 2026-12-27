import FQHEResearch.ChargedB04Jastrow

namespace FQHEResearch.SingleQP
open Polynomial PowerQP

/-- Put the unique high row into its actual determinant slot.
The permutation is the one used in the paired readout, so that
B.26 and the angular-momentum calculation have the same sign. -/
def order (m : ℕ) : Fin (slots m+1) ≃ Low m ⊕ Fin 1 :=
  chargedQPGroupColumnEquiv (2*m+1) (m+1) 0 (chargedQPPairBaseEquiv m) 1

def high (m : ℕ) := (order m).symm (Sum.inr 0)
def occupied (m : ℕ) (i : Low m) := (order m).symm (Sum.inl i)

noncomputable def frame (P m : ℕ) (d : Row) (i : Fin (slots m+1)) : Row :=
  Sum.elim (low P m) (fun _=>d) (order m i)

theorem frame_low (P m : ℕ) (d : Row) (i : Low m) :
    frame P m d (occupied m i) = low P m i := by
  simp [frame,occupied]

theorem frame_high (P m : ℕ) (d : Row) :
    frame P m d (high m) = d := by
  simp [frame,high]

theorem replace_high (P m : ℕ) (d e : Row) (H : State m) :
    replaceRow (frame P m d) (high m) H e = alt (frame P m e) H := by
  have hu : Function.update (frame P m d) (high m) e = frame P m e := by
    funext i
    obtain ⟨t,rfl⟩ := (order m).symm.surjective i
    cases t with
    | inl j =>
      change Function.update (frame P m d) (high m) e (occupied m j)=frame P m e (occupied m j)
      have hne : occupied m j ≠ high m := by simp [occupied,high]
      rw [Function.update_of_ne hne,frame_low,frame_low]
    | inr j =>
      have hj : j=0 := Subsingleton.elim _ _
      subst j
      change Function.update (frame P m d) (high m) e (high m) = frame P m e (high m)
      rw [Function.update_self,frame_high]
  change alt (Function.update _ _ _) H=_
  rw [hu]

theorem low_term (a : Axis) (P m : ℕ) (d : Row) (H : State m) (i : Low m) :
    replaceRow (frame P m d) (occupied m i) H
      (rotate a P m (frame P m d (occupied m i))) = 0 := by
  rw [frame_low]
  apply low_rotate
  intro j hj
  rw [←frame_low P m d j]
  apply replace_duplicate
  intro h
  exact hj (Sum.inl.inj ((order m).symm.injective h))

theorem high_term (a : Axis) {P m : ℕ} (hP : 1≤P) (d e : Row) (H : State m)
    (hd : Valid P m d) (he : Valid P m e) (c : ℂ)
    (hc : orbit a (m+4) d.2.2 = c • e.2.2) :
    replaceRow (frame P m d) (high m) H (rotate a P m d) =
      c • alt (frame P m e) H := by
  let ℓ := replaceRow (frame P m d) (high m) H
  have hℓ (j : Low m) : ℓ (low P m j) = 0 := by
    rw [←frame_low P m d j]
    apply replace_duplicate
    simp [occupied,high]
  have ht : (rotate a P m d - c • e).2.2 = 0 := by
    rw [Prod.snd_sub,Prod.snd_sub,Prod.smul_snd,Prod.smul_snd,rotate_top,hc,sub_self]
  have hz := low_span hP ℓ hℓ _ ((hd.rotate a).sub (he.smul c)) ht
  rw [map_sub,map_smul,sub_eq_zero] at hz
  exact hz.trans (congrArg (fun y=>c • y) (replace_high P m d e H))

noncomputable def wave (s m : ℕ) (d : Row) : State m :=
  alt (frame (s*slots m) m d) (chargedVandermonde^s)

/-- After filling both low shells the actual electron generators act
only through the principal symbol of the one remaining row. -/
theorem wave_rotate (a : Axis) (s m : ℕ) (hs : 1≤s) (d e : Row)
    (hd : Valid (s*slots m) m d) (he : Valid (s*slots m) m e) (c : ℂ)
    (hc : orbit a (m+4) d.2.2 = c • e.2.2) :
    electron a (s*slots m+m) (wave s m d) = c • wave s m e := by
  have hP : 1 ≤ s*slots m := Nat.mul_pos hs (by unfold slots; omega)
  rw [wave,alt_electron a _ _ _ _ (jastrow_singlet a s (slots m)),
    Finset.sum_eq_single (high m)]
  · rw [frame_high]
    exact high_term a hP d e _ hd he c hc
  · intro i _ hi
    obtain ⟨t,rfl⟩ := (order m).symm.surjective i
    cases t with
    | inl j => exact low_term _ _ _ _ _ j
    | inr j => exact (hi (congrArg (fun k=>(order m).symm (Sum.inr k)) (Subsingleton.elim j 0))).elim
  · simp

/-- The state does not change if the chosen lift of C is altered
within the valid flux bounds. -/
theorem wave_congr (s m : ℕ) (hs : 1≤s) (d e : Row)
    (hd : Valid (s*slots m) m d) (he : Valid (s*slots m) m e) (hc : d.2.2=e.2.2) :
    wave s m d = wave s m e := by
  let P := s*slots m
  have hP : 1 ≤ P := Nat.mul_pos hs (by unfold slots; omega)
  let H := (chargedVandermonde : State m)^s
  let ℓ := replaceRow (frame P m d) (high m) H
  have hℓ (j : Low m) : ℓ (low P m j) = 0 := by
    rw [←frame_low P m d j]
    apply replace_duplicate
    simp [occupied,high]
  have ht : (d-e).2.2 = 0 := by rw [Prod.snd_sub,Prod.snd_sub,hc,sub_self]
  have hz := low_span hP ℓ hℓ _ (hd.sub he) ht
  rw [map_sub,sub_eq_zero] at hz
  exact (replace_high P m d d H).symm.trans (hz.trans (replace_high P m d e H))

end FQHEResearch.SingleQP
