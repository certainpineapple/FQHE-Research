import FQHEResearch.ChargedF05DoubleMarkerProjection

/-! The simultaneous two-center readout of an entire marker program.
A final symmetric table carries the even physical amplitude, obtained
by multiplying the alternating coefficient by the center gap. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n p : ℕ}

theorem proj_atom_two_anti (hp : 1 ≤ p) (H : Center 2) (F G : Symbol 2) :
    (fun q : Chart 2 0 => signedAmp p n q *
      (C (eval q.w H) * (proj p q (realize q (n+1) F) * realize q (n+1) G) -
        C (eval (flip q).w H) *
          (proj p (flip q) (realize (flip q) (n+1) F) * realize (flip q) (n+1) G))) ∈ I2 p n := by
  let R : (Chart 2 0 → V (n+1)) → Prop := fun T =>
    (fun q => signedAmp p n q *
      (C (eval q.w H) * (proj p q (realize q (n+1) F) * T q) -
        C (eval (flip q).w H) *
          (proj p (flip q) (realize (flip q) (n+1) F) * T (flip q)))) ∈ I2 p n
  apply expand (specTwo (n:=n+1)) specTwo_restrict R _ _ _ G
  · intro T S hT hS
    dsimp only [R] at hT hS ⊢
    have h := (I2 p n).add_mem hT hS
    convert h using 1
    funext q
    simp only [mul_add,add_sub_add_comm,Pi.add_apply]
  · intro T S hT hS
    dsimp only [R] at hT hS ⊢
    have h := (I2 p n).sub_mem hT hS
    convert h using 1
    funext q
    simp only [mul_sub,Pi.sub_apply]
    ring
  · intro K S hS
    dsimp only [R]
    have h := times_two hp (proj_symbol_two_anti (n:=n) hp (H*K) F) hS
    convert h using 1
    funext q
    simp only [spec_flip _ S hS,map_mul]
    ring

theorem run_two_anti_image (hp : 1 ≤ p) (H : Center 2) (T : Program 2) :
    (fun q : Chart 2 0 => signedAmp p n q *
      (C (eval q.w H) * run p (n+1) T q -
        C (eval (flip q).w H) * run p (n+1) T (flip q))) ∈ I2 p n := by
  induction T with
  | row F G =>
    simp only [run,atom,← proj_eq]
    exact proj_atom_two_anti hp H F G
  | add T S hT hS =>
    have h := (I2 p n).add_mem hT hS
    convert h using 1
    funext q
    simp only [run,mul_add,add_sub_add_comm,Pi.add_apply]
  | scale a T hT =>
    have h := (I2 p n).smul_mem a hT
    change (fun q : Chart 2 0 => a • (signedAmp p n q *
      (C (eval q.w H) * run p (n+1) T q -
        C (eval (flip q).w H) * run p (n+1) T (flip q)))) ∈ I2 p n at h
    convert h using 1
    funext q
    simp only [run,smul_eq_C_mul]
    ring

/-- Every flip-symmetric built table is realized by a single actual
row-image polynomial simultaneously at all ordered distinct pairs.
The scalar 2 arises from antisymmetrization and is explicitly
removed; the gap now has even power 4p+2. -/
theorem built_two_image (hp : 1 ≤ p) {T : Chart 2 0 → V (n+1)}
    (h : Built p T) (hs : ∀ q, T (flip q) = T q) :
    (fun q => doubleAmp p n q * (base p (n+1) * T q)) ∈ I2 p n := by
  obtain ⟨P,hP⟩ := h
  let H : Center 2 := X 1 - X 0
  have h := run_two_anti_image (n:=n) hp H P
  apply scale_out (show (2:ℂ) ≠ 0 by norm_num)
  convert h using 1
  funext q
  simp only [H,map_sub,eval_X,flip_one,flip_zero,hP,hs,Pi.smul_apply,smul_eq_C_mul,
    signedAmp,doubleAmp]
  rw [show (q.w 1-q.w 0)^(4*p+2) =
    (q.w 1-q.w 0)^(4*p+1)*(q.w 1-q.w 0) by
      simpa only [show 4*p+1+1=4*p+2 by omega] using
        (pow_succ (q.w 1-q.w 0) (4*p+1)),map_mul,map_sub]
  simp only [map_ofNat]
  ring

end FQHEResearch.OrbitalWindow.Mark
