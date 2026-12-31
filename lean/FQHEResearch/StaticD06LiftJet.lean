import FQHEResearch.StaticD06Taylor

/-! The four outgoing row polynomials are the projected Taylor
coefficients of the original particle-coordinate sources. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four
noncomputable section

def seat (e : Edge) (c : Spin) : Pattern 4 :=
  setPair (ends (opposite e)).1 (ends (opposite e)).2 (fun _ => false) c.1 c.2

variable (e : Edge) (c : Spin) (F : Wave 4) (a : ℕ)

theorem extract_diff (f : P 4) :
    extract e a (diff e f) = (2*((a:ℂ)+1)) • extract e (a+1) f := by
  rw [extract,extract,LinearMap.smul_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,pow_succ,Module.End.mul_apply,smul_smul]
  congr 1
  have hn : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hf : (a.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simp only [oscillatorWeight,lengthSq,if_false,Nat.factorial_succ,
    show (1:I) ≠ 0 by decide, Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ]
  field_simp
  ring

theorem lift_ground :
    center e (taylor e a (ground e (seat e c) F)) =
      (2:ℂ)^a • outputRow e (a+2) c 0 F := by
  rw [center_taylor,← row_00,excited_00]
  congr 1
  let v (i j : Bool) := F (pattern e (i,j) c)
  change extract e a (v false false - (1/2 : ℂ) • diff e (v false true-v true false) -
    (1/4 : ℂ) • diff e (diff e (v true true))) = _
  rw [map_sub,map_sub,map_smul,map_smul,extract_diff,extract_diff,extract_diff,smul_smul,
    smul_smul,smul_smul,map_sub]
  rw [show (1/2:ℂ) * (2*((a:ℂ)+1)) = a+1 by ring]
  have h : (1/4:ℂ) * (2*((a:ℂ)+1)) * (2*((↑(a+1:ℕ):ℂ)+1)) = ((a:ℂ)+1)*(a+2) := by
    push_cast
    ring
  rw [h]
  rfl

theorem lift_anti :
    center e (taylor e a (anti e (seat e c) F)) =
      (2:ℂ)^a • outputRow e (a+1) c 1 F := by
  rw [center_taylor,← row_10,excited_10]
  simp only [anti,mix,LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,
    map_add,map_sub,extract_diff]
  rfl

theorem lift_plus :
    center e (taylor e a (plusBars e (seat e c) F)) =
      (2:ℂ)^a • outputRow e (a+1) c 3 F := by
  rw [center_taylor,← row_01,excited_01,plusBars,LinearMap.add_apply,map_add]
  rfl

theorem lift_two :
    center e (taylor e a (twoBars e (seat e c) F)) =
      (2:ℂ)^a • outputRow e a c 2 F := by
  rw [center_taylor,← row_02,excited_02]
  rfl

end
end FQHEResearch.StaticD06
