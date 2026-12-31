import FQHEResearch.PairedH03Singles

/-! The two remaining graph polynomials on the six local labels. -/

open Finset
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {R : Type} [CommRing R]
  {U S B D E : Finset I} {p q : I → I}

variable {e : Fin 6 ↪ I} {f : I → R} {w v x y : R}

theorem reduce_pairs (h : Reads e f w v x y) (z : R)
    (hw : e 0 ∉ B) (hv : e 2 ∉ B) (he : B = insert (e 1) (insert (e 3) D))
    (hi : e 1 ∉ D) (hj : e 3 ∉ D) :
    blue z f (six e) B B = forced w v x y * blue z f (six e) B D := by
  have hg : e 0 ∉ insert (e 3) D := fun hm => hw (he.symm ▸ mem_insert_of_mem hm)
  have hk : e 2 ∉ D := fun hm => hv (he.symm ▸ mem_insert_of_mem (mem_insert_of_mem hm))
  have hi' : e 1 ∉ insert (e 3) D := by simp [e.injective.eq_iff,hi]
  have h₀ : f (e 1) = f (e 0) := (h 1).trans (h 0).symm
  have h₂ : f (e 3) = f (e 2) := (h 3).trans (h 2).symm
  conv_lhs => arg 5; rw [he]
  rw [blue_force z B hi' hg (by simp [six,e.injective.eq_iff]) h₀,
    blue_force z B hj hk (by simp [six,e.injective.eq_iff]) h₂,
    ← mul_assoc,blue_pair h z hw hv]

theorem paint_three (h : Reads e f w v x y) (z : R) :
    paint z f (six e) (three e) = local3 z w v x y := by
  have hw : e 0 ∉ three e := by simp [three,e.injective.eq_iff]
  have hv : e 2 ∉ three e := by simp [three,e.injective.eq_iff]
  have ht := reduce_pairs (D:={e 5}) h z hw hv rfl
    (by simp [e.injective.eq_iff]) (by simp [e.injective.eq_iff])
  rw [paint,red_three h,ht,blue_single,
    ysum h z hw (by simp [three]) hv (by simp [three]),
    if_neg (show e 4 ∉ three e by simp [three,e.injective.eq_iff])]
  unfold local3 outer forced
  ring

theorem paint_four (h : Reads e f w v x y) (z : R) :
    paint z f (six e) (four e) = local4 z w v x y := by
  have hw : e 0 ∉ four e := by simp [four,e.injective.eq_iff]
  have hv : e 2 ∉ four e := by simp [four,e.injective.eq_iff]
  have hw' : e 1 ∈ four e := by simp [four]
  have hv' : e 3 ∈ four e := by simp [four]
  have ht := reduce_pairs (D:={e 4,e 5}) h z hw hv rfl
    (by simp [e.injective.eq_iff]) (by simp [e.injective.eq_iff])
  rw [paint,red_four h,ht,blue_two z f (four e) (by simp [six]) (by simp [e.injective.eq_iff]),
    ysum h z hw hw' hv hv',if_pos (show e 4 ∈ four e by simp [four]),
    from_x h z,from_y h z hw hw' hv hv',xy h z]
  unfold local4 outer forced
  ring

end FQHEResearch.PairedH03.Graph
