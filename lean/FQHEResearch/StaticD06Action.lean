import FQHEResearch.StaticD06Rename

/-! Realization of the frame changes on normalized polynomials. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 MvPolynomial
noncomputable section

def moved (f : Frame) (j k : ℕ) : Slot :=
  if f.2.1 then (f.1,k,j) else (f.1,j,k)

def factor (M : ℕ) (f : Frame) (j k : ℕ) :=
  turn f.2.1 (M-(j+k)) * turn f.2.2.1 j * turn f.2.2.2 k

theorem factor_sq (M : ℕ) (f : Frame) (j k : ℕ) :
    factor M f j k * factor M f j k = 1 := by
  rw [factor,mul_mul_mul_comm,mul_mul_mul_comm _ _ (turn f.2.1 _),turn_sq,turn_sq,turn_sq]
  simp

theorem move_slots (p : ℕ) (f : Frame) (j k : ℕ) :
    moved f j k ∈ slots p ↔ j+k ≤ cutoff p := by
  unfold moved
  split <;> rw [mem_slots]
  omega

theorem change_coord {r : Fin 4 → Fin 4} (hr : Function.Injective r)
    {f : Frame} {t : I} (he : labels f = r ∘ canonical t) (l : I) :
    rename r (coord t l) =
      C (turn (reversed f l) 1) * coord f.1 (source f l) := by
  have hv (i : Fin 4) : direction f l (r i) = axisAt t l i := by
    have hb : labels (base t) = canonical t := by funext a; fin_cases a <;> rfl
    simp only [axisAt,direction,he,hb,Function.comp_apply,hr.eq_iff]
  unfold coord create
  rw [map_sum,Finset.mul_sum,← Equiv.sum_comp
    (Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr))
    (fun i => C (turn (reversed f l) 1) *
      (C (axisAt f.1 (source f l) i : ℂ) * X i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,rename_C,rename_X,← hv,frame_change]
  change C _ * X (r i) = C _ * (C (direction (base f.1) (source f l) (r i) : ℂ) * X (r i))
  cases h : reversed f l <;> simp [turn,phase]

theorem turn_pow (b : Bool) (n : ℕ) : turn b 1 ^ n = turn b n := by
  cases b <;> simp [turn,phase]

theorem change_raw {r : Fin 4 → Fin 4} (hr : Function.Injective r)
    {f : Frame} {t : I} (he : labels f = r ∘ canonical t) (M j k : ℕ) :
    rename r (raw M (t,j,k)) = C (factor M f j k) * raw M (moved f j k) := by
  simp only [raw,ket,map_mul,map_one,map_pow]
  rw [change_coord hr he 0,change_coord hr he 1,change_coord hr he 2]
  simp only [mul_pow,← map_pow,turn_pow]
  unfold factor moved
  cases h : f.2.1 <;>
    simp [h,source,reversed,count,Nat.add_comm j k,map_mul] <;> ring

theorem change_basis {r : Fin 4 → Fin 4} (hr : Function.Injective r)
    {f : Frame} {t : I} (he : labels f = r ∘ canonical t) (M j k : ℕ) :
    rename r (basis M (t,j,k)) = C (factor M f j k) * basis M (moved f j k) := by
  have hw : root M (moved f j k) = root M (t,j,k) := by
    have h : lengthSq 1 = lengthSq 2 := rfl
    unfold moved
    split
    · simp only [root,rawWeight,ketWeight,oscillatorWeight,h,count,Nat.add_comm k j]
      congr 2
      ring
    · rfl
  rw [basis,basis,map_mul,rename_C,change_raw hr he,hw,mul_left_comm]

end
end FQHEResearch.StaticD06
