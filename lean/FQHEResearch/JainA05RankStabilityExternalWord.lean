import FQHEResearch.JainA05RankStabilityDown

/-! Paper I, §11. The cleared external word, including all
negative labels retained in the enlarged basis. -/

open MvPolynomial Matrix
namespace FQHEResearch.JainA05RankStability.Exterior
open JainA02RelativeIdeal

variable {n c q : ℕ}

noncomputable def projectOut (n c q p L : ℕ) (u : List ℕ+)
    (S : Finset (Fin (2*(n+c)))) : P q :=
  wedgeDet (lowered n c p L (degreeWord u)) (powerWord (except X) u * chargedVandermonde^p) S

theorem projectOut_step (p L : ℕ) (u : List ℕ+) (j : ℕ+)
    (S : BlockRows (2*(n+c)) (q+1)) (hs : Safe (degreeWord u + j.val) S.val) :
    projectOut n c q p L (u++[j]) S.val =
      ∑ T, rho (laurentDown n c p j) T S.val • projectOut n c q p L u T := by
  let d := degreeWord u
  let H : P q := powerWord (except X) u * chargedVandermonde^p
  let R := lowered n c p L d
  let F := lowered n c p L (d+j.val)
  have hr : shift j.val ∘ F ∘ inside S = R ∘ inside S := by
    funext i
    exact shift_lowered p L j.val (inside S i) (hs _ (inside_mem S i))
  have he := detOn_rho R H S (laurentDown n c p j) F
    (fun i hi => down_shift p L j i (hs i hi))
  rw [projectOut, wedgeDet_apply, degreeWord_snoc, powerWord_snoc, mul_assoc, detOn_negative]
  change (∑ i, detOn (Function.update (shift j.val ∘ F ∘ inside S) i (F (inside S i))) H) = _
  rw [hr]
  exact he

theorem projectOut_word (p L : ℕ) (u : List ℕ+)
    (S : BlockRows (2*(n+c)) (q+1)) (hs : Safe (degreeWord u) S.val) :
    projectOut n c q p L u S.val =
      ∑ T, word (laurentDown n c p) u T S.val •
        wedgeDet (lowered n c p L 0) ((chargedVandermonde : P q)^p) T := by
  induction u using List.reverseRecOn generalizing S with
  | nil =>
    simp only [word,List.map_nil,List.prod_nil,Matrix.one_apply,ite_smul,one_smul,zero_smul,
      Finset.sum_ite_eq',Finset.mem_univ,if_true]
    simp [projectOut,degreeWord,powerWord]
  | append_singleton u j ih =>
    rw [degreeWord_snoc] at hs
    rw [projectOut_step p L u j S hs,word_snoc]
    simp only [Matrix.mul_apply, Finset.sum_smul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    by_cases hb : rho (laurentDown n c p j) B S.val = 0
    · simp only [hb,zero_smul,mul_zero,Finset.sum_const_zero]
    have hc : B.card = q+1 := (rho_card _ hb).trans S.property
    have hw := safe_transfer p j hs hb
    have hi := ih ⟨B,hc⟩ hw
    dsimp only at hi
    rw [hi,Finset.smul_sum]
    exact Finset.sum_congr rfl fun T _ => by rw [smul_smul,mul_comm]

end FQHEResearch.JainA05RankStability.Exterior
