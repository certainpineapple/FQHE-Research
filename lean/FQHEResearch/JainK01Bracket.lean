import FQHEResearch.JainK01Derivative
import FQHEResearch.JainK01Projection

/-! Paper II, Appendix A1. Translation commutators of a filled
shell connect only distinct occupied rows. -/

open Function
namespace FQHEResearch.JainK01Bracket
open FQHEResearch.JainK01Tensor FQHEResearch.JainK01Rows
open FQHEResearch.JainK01Derivative FQHEResearch.JainK01Projection
open FQHEResearch.JainK01Sphere

variable {n N : ℕ}

noncomputable def down (M : ℕ) (a : Fin n) (r : Fin 3) : Row :=
  (a.val : ℂ) • shift (a.val-1) (projected M r)

noncomputable def up (M : ℕ) (a : Fin n) (r : Fin 3) : Row :=
  (2-(r.val : ℂ)) • shift a.val (projected M ⟨(r.val+1)%3,Nat.mod_lt _ (by decide)⟩)

theorem bracket_shell (M : ℕ) (a : Fin n) (r : Fin 3) :
    bracket (shellRow M (a,r)) = down M a r - up M a r := by
  funext b x
  have hb : (b : ℂ) * shellRow M (a,r) (b-1) x =
      if x+1+r.val = b + a.val then (b : ℂ)*weight M r x else 0 := by
    change (b : ℂ) * (if x+r.val = b-1 + a.val then weight M r x else 0) = _
    split_ifs <;> first | rfl | omega | (rw [show b = 0 by omega]; simp) | exact mul_zero _
  have ha : down M a r b x =
      if x+1+r.val = b + a.val then (a.val : ℂ)*weight M r x else 0 := by
    change (a.val : ℂ) * (if x+r.val = b + (a.val-1) then weight M r x else 0) = _
    split_ifs <;> first | rfl | omega | (rw [show a.val = 0 by omega]; simp) | exact mul_zero _
  rw [bracket,Pi.sub_apply,Pi.sub_apply,hb,ha]
  change ((x : ℂ)+1) * (if x+1+r.val = b + a.val then weight M r (x+1 : ℕ) else 0) - _ = _
  have hu : up M a r b x =
      if x+1+r.val = b + a.val then
        (2-(r.val : ℂ))*weight M ⟨(r.val+1)%3, Nat.mod_lt _ (by decide)⟩ x else 0 := by
    fin_cases r <;> simp [up,shift,projected] <;> split_ifs <;> first | omega | ring
  rw [hu]
  split_ifs with h
  · have hc : (x : ℂ)+1+r.val = (b : ℂ)+a.val := by exact_mod_cast h
    rw [show (a.val : ℂ) = (x : ℂ)+1+r.val-b by rw [hc]; ring]
    fin_cases r <;> norm_num [weight] <;> ring
  · ring

theorem down_mem (s : Shell N n) (M : ℕ) (i : Index N) :
    down M (s i).1 (s i).2 ∈ Submodule.span ℂ
      {R | ∃ j, i ≠ j ∧ R = shellRow M (s j)} := by
  unfold down
  by_cases h : (s i).1.val = 0
  · rw [h,Nat.cast_zero,zero_smul]
    exact Submodule.zero_mem _
  let a : Fin n := ⟨(s i).1.val-1,by omega⟩
  obtain ⟨j,hj⟩ := s.surjective (a,(s i).2)
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨j,fun he => ?_,by rw [hj]; rfl⟩
  have ha : (s i).1.val = (s i).1.val-1 :=
    congrArg (fun l => l.1.val) ((congrArg s he).trans hj)
  omega

theorem up_mem (s : Shell N n) (M : ℕ) (i : Index N) :
    up M (s i).1 (s i).2 ∈ Submodule.span ℂ
      {R | ∃ j, i ≠ j ∧ R = shellRow M (s j)} := by
  unfold up
  let r : Fin 3 := ⟨((s i).2.val+1)%3,Nat.mod_lt _ (by decide)⟩
  obtain ⟨j,hj⟩ := s.surjective ((s i).1,r)
  apply Submodule.smul_mem
  apply Submodule.subset_span
  refine ⟨j,fun he => ?_,by rw [hj]; rfl⟩
  have ha : (s i).2.val = ((s i).2.val+1)%3 :=
    congrArg (fun l => l.2.val) ((congrArg s he).trans hj)
  omega

theorem bracket_mem (s : Shell N n) (M : ℕ) (i : Index N) :
    bracket (shellRow M (s i)) ∈ Submodule.span ℂ
      {R | ∃ j, i ≠ j ∧ R = shellRow M (s j)} := by
  rw [show s i = ((s i).1,(s i).2) from rfl,bracket_shell]
  exact Submodule.sub_mem _ (down_mem s M i) (up_mem s M i)

end FQHEResearch.JainK01Bracket
