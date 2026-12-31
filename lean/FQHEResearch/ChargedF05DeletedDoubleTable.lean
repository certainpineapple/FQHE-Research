import FQHEResearch.ChargedF05DeletedReadAmplitude
import FQHEResearch.ChargedF05SingleTableSymbol
import FQHEResearch.ChargedF05ExactImage

/-! Realize the literal deleted witness table by the existing
double-center abstract ladder and its actual physical row lift. -/
open MvPolynomial Equiv
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n p : ℕ}

theorem realize_free_two (q : Chart 2 0) (F : MvPolynomial ℕ ℂ) :
    realize q (n+1) (rename (Sum.inr : ℕ → Fin 2 ⊕ ℕ) F) = realizeFree (n+1) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [realize,realizeFree]
  | add F G hF hG => simp only [map_add,hF,hG]
  | mul_X F i hF =>
    rw [map_mul,map_mul,map_mul,hF,rename_X]
    simp [realize,realizeFree]

theorem pinned_sym (x : ℂ) : Sym (pinned (n+1) x) := by
  intro σ
  simp only [pinned,map_prod,map_sub,rename_X,rename_C]
  exact Equiv.prod_comp σ (fun i => (X i : V (n+1))-C x)

theorem deletedTable_symbol (n p : ℕ) (x : ℂ) :
    ∃ F : Symbol 2, ∀ q : Chart 2 0, realize q (n+1) F = deletedTailTable n p x q := by
  have hs : Sym (pinned (n+1) x^(p+1)) := by
    intro σ
    rw [map_pow,pinned_sym]
  obtain ⟨G,hG⟩ := realizeFree_exists _ hs
  let F : Symbol 2 := C (deletedMultiplicity n : ℂ) *
    ((X (.inl 0)-C x)^(2*p)*(X (.inl 1)-C x)^(2*p)) *
      rename (Sum.inr : ℕ → Fin 2 ⊕ ℕ) G
  refine ⟨F,fun q => ?_⟩
  simp only [F,map_mul,map_pow,map_sub,realize_free_two,hG]
  simp only [realize,aeval_C,aeval_X,Sum.elim_inl,algebraMap_eq,deletedTailTable,
    map_mul,map_pow,map_sub]

theorem even_gap (q : Chart 2 0) (b : ℕ) :
    gap q^(2*b) = (q.w 1-q.w 0)^(2*b) := by
  rw [gap,← neg_sub (q.w 1) (q.w 0),(even_two_mul b).neg_pow]

theorem deleted_two_image (hp : 2 ≤ p) (hn : 1 ≤ n) (x : ℂ) :
    (fun q : Chart 2 0 => twoRead (n:=n) p (q.w 0) (q.w 1)
      (deletedOmega n p x)) ∈ I2 p n := by
  obtain ⟨F,hF⟩ := deletedTable_symbol n p x
  have hNormal (q : Chart 2 0) : Normal p (n+1) q := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    exact all_normal (n:=m) (by omega) q
  have hb := double_table hp hNormal F
  have hb' : Built p (fun q : Chart 2 0 =>
      C ((q.w 1-q.w 0)^(2*(n+1))) * deletedTailTable n p x q) := by
    simpa only [even_gap,hF] using hb
  have hs (q : Chart 2 0) :
      C (((flip q).w 1-(flip q).w 0)^(2*(n+1))) * deletedTailTable n p x (flip q) =
      C ((q.w 1-q.w 0)^(2*(n+1))) * deletedTailTable n p x q := by
    simp only [flip_one,flip_zero,deletedTailTable_flip]
    rw [← neg_sub (q.w 1) (q.w 0),(even_two_mul (n+1)).neg_pow]
  have h := built_two_image (by omega : 1 ≤ p) hb' hs
  have h' := (I2 p n).smul_mem (((p-1).factorial:ℂ)^2) h
  simpa only [Pi.smul_apply,deleted_twoRead (by omega : 1 ≤ p)] using h'

end FQHEResearch.OrbitalWindow.Mark
