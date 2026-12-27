import FQHEResearch.JainA05ExtensionCore

/-! Track the leading spectator coefficient in the nested polynomial
ring used for the slice operation. Every crossing is monic. -/

open MvPolynomial
namespace FQHEResearch.JainA05Extension
open JainA02RelativeIdeal JainA05RankStability.Exterior

variable {r L : ℕ}

noncomputable def point (k : ℕ) : Exp 0 := Finsupp.single 0 k

def Leading (L : ℕ) (G : Nested 0 r) (f : P r) : Prop :=
  coeff (point L) G = f ∧ ∀ k, L < k → coeff (point k) G = 0

theorem leading_C (f : P r) : Leading 0 (C f) f := by
  constructor
  · simp [point]
  · intro k hk
    have hn : (0 : Exp 0) ≠ point k := by
      intro he
      have H := DFunLike.congr_fun he 0
      simp [point] at H
      omega
    simp [hn]

theorem leading_step (a : P r) (G : Nested 0 r) (k : ℕ) :
    coeff (point (k+1)) ((X 0 - C a) * G) =
      coeff (point k) G - a * coeff (point (k+1)) G := by
  rw [sub_mul,coeff_sub,coeff_C_mul]
  have he : point (k+1) = Finsupp.single 0 1 + point k := by
    rw [Nat.add_comm]; simp only [point,Finsupp.single_add]
  conv_lhs => lhs; rw [he,coeff_X_mul]

variable {G : Nested 0 r} {f : P r}

theorem Leading.step (hg : Leading L G f) (a : P r) :
    Leading (L+1) ((X 0 - C a) * G) f := by
  constructor
  · rw [leading_step,hg.1,hg.2 _ (by omega),mul_zero,sub_zero]
  · intro k hk
    obtain ⟨k,rfl⟩ : ∃ t, k = t+1 := ⟨k-1,by omega⟩
    rw [leading_step,hg.2 _ (by omega),hg.2 _ (by omega),mul_zero,sub_zero]

theorem Leading.pow (hg : Leading L G f) (a : P r) (n : ℕ) :
    Leading (L+n) ((X 0 - C a)^n * G) f := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ',mul_assoc]
    exact ih.step a

theorem Leading.prod (hg : Leading L G f) (s : Finset (Fin (r+1))) (n : ℕ) :
    Leading (L+s.card*n) ((∏ i ∈ s, (X 0-C (X i))^n) * G) f := by
  induction s using Finset.induction_on with
  | empty => simpa
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_not_mem hi,Nat.succ_mul,← Nat.add_assoc,Finset.prod_insert hi,
      mul_assoc]
    exact ih.pow _ _

end FQHEResearch.JainA05Extension
