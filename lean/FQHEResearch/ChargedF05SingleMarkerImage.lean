import FQHEResearch.ChargedF05Amplitude
import FQHEResearch.ChargedF05Flip
import FQHEResearch.ChargedF05Times

/-! First exact bridge from the abstract marker program to a
simultaneous physical row readout: the single-center case. -/
open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n p : ℕ}

theorem realize_center (q : Chart 1 0) (m : ℕ) (H : Center 1) :
    realize q m (rename (Sum.inl : Fin 1 → Fin 1 ⊕ ℕ) H) =
      C (eval q.w H) := by
  induction H using MvPolynomial.induction_on with
  | C z => simp [realize]
  | add H K h k => simp only [map_add,h,k]
  | mul_X H i h =>
    rw [map_mul,map_mul,h,rename_X]
    simp [realize]

/-- Every free/center symbol in the input of the actual modified
row map is admissible, at all positions of the single pair. -/
theorem proj_symbol_one (hp : 1 ≤ p) (F : Symbol 1) :
    (fun q : Chart 1 0 => amp p n q * proj p q (realize q (n+1) F)) ∈ I1 p n := by
  let R : (Chart 1 0 → V (n+1)) → Prop := fun T =>
    (fun q => amp p n q * proj p q (T q)) ∈ I1 p n
  apply expand (pinOne (n:=n+1)) pinOne_restrict R _ _ _ F
  · intro T S hT hS
    change (fun q => amp p n q * proj p q (T q + S q)) ∈ I1 p n
    simp only [map_add,mul_add]
    exact (I1 p n).add_mem hT hS
  · intro T S hT hS
    change (fun q => amp p n q * proj p q (T q - S q)) ∈ I1 p n
    simp only [map_sub,mul_sub]
    exact (I1 p n).sub_mem hT hS
  · intro H G hG
    obtain ⟨f,hf⟩ := eval_one H
    change (fun q => amp p n q * proj p q (C (eval q.w H) * pinOne q G)) ∈ I1 p n
    have h (q : Chart 1 0) :
        proj p q (C (eval q.w H) * pinOne q G) =
          C (f.eval (q.w 0)) * proj p q (pinOne q G) := by
      rw [← smul_eq_C_mul,map_smul,smul_eq_C_mul,hf]
    simp only [h]
    exact proj_one hp f G hG

/-- A second arbitrary symbol multiplying a program row is likewise
admissible. Polynomial center factors can be absorbed into the
input symbol before projection; a truly symmetric full-particle
factor is handled by the actual times_one theorem. -/
theorem proj_atom_one (hp : 1 ≤ p) (F G : Symbol 1) :
    (fun q : Chart 1 0 => amp p n q * (proj p q (realize q (n+1) F) *
      realize q (n+1) G)) ∈ I1 p n := by
  let R : (Chart 1 0 → V (n+1)) → Prop := fun T =>
    (fun q => amp p n q * (proj p q (realize q (n+1) F) * T q)) ∈ I1 p n
  apply expand (specOne (n:=n+1)) specOne_restrict R _ _ _ G
  · intro T S hT hS
    change (fun q => amp p n q * (proj p q (realize q (n+1) F) * (T q + S q))) ∈ I1 p n
    simp only [mul_add]
    exact (I1 p n).add_mem hT hS
  · intro T S hT hS
    change (fun q => amp p n q * (proj p q (realize q (n+1) F) * (T q - S q))) ∈ I1 p n
    simp only [mul_sub]
    exact (I1 p n).sub_mem hT hS
  · intro H S hS
    let F' : Symbol 1 := rename (Sum.inl : Fin 1 → Fin 1 ⊕ ℕ) H * F
    have h := times_one hp (proj_symbol_one (n:=n) hp F') hS
    have hF (q : Chart 1 0) :
        proj p q (realize q (n+1) F') =
          C (eval q.w H) * proj p q (realize q (n+1) F) := by
      dsimp only [F']
      rw [map_mul,realize_center,← smul_eq_C_mul,map_smul,smul_eq_C_mul]
    change (fun q => amp p n q * (proj p q (realize q (n+1) F) *
      (C (eval q.w H) * specOne q S))) ∈ I1 p n
    convert h using 1
    funext q
    rw [hF]
    ring

theorem run_one_image (hp : 1 ≤ p) (T : Program 1) :
    (fun q : Chart 1 0 => amp p n q * run p (n+1) T q) ∈ I1 p n := by
  induction T with
  | row F G =>
    simp only [run,atom,← proj_eq]
    exact proj_atom_one hp F G
  | add T S hT hS =>
    simp only [run,mul_add]
    exact (I1 p n).add_mem hT hS
  | scale a T hT =>
    have h := (I1 p n).smul_mem a hT
    change (fun q : Chart 1 0 => a • (amp p n q * run p (n+1) T q)) ∈ I1 p n at h
    convert h using 1
    funext q
    simp only [run,smul_eq_C_mul]
    ring

/-- The abstract one-center ladder now has an actual U-valued
preimage simultaneously at every complex center. -/
theorem built_one_image (hp : 1 ≤ p) {T : Chart 1 0 → V (n+1)} (h : Built p T) :
    (fun q => amp p n q * (base p (n+1) * T q)) ∈ I1 p n := by
  obtain ⟨P,hP⟩ := h
  simpa only [hP] using run_one_image (n:=n) hp P

end FQHEResearch.OrbitalWindow.Mark
