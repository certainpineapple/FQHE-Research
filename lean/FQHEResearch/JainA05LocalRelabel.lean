import FQHEResearch.JainA05LocalRestriction

/-! Paper I, §12. Transporting a local term with its labels.
The operator on the relabelled subset uses the same local matrix. -/

open MvPolynomial Equiv
namespace FQHEResearch.JainA05LocalRelabel
open JainA02RelativeIdeal JainA05RankStability.Exterior JainA05LocalAction
open JainA05LocalOrders JainA05Detector

variable {N u q : ℕ}

def relabel (e : Split N u q) (σ : Perm (Fin (N+1))) : Split N u q :=
  σ.symm.trans e

theorem inside_relabel (e : Split N u q) (σ : Perm (Fin (N+1))) :
    insideSet (relabel e σ) = (insideSet e).image σ := by
  rw [insideSet,insideSet,Finset.image_image]
  rfl

theorem extend_relabel (e : Split N u q) (σ : Perm (Fin (N+1))) (h : Action q) (F : P N) :
    extend (relabel e σ) h (rename σ F) = rename σ (extend e h F) := by
  induction F using pure_induction e with
  | hadd F G hF hG => simp only [map_add,hF,hG]
  | hmul f g =>
    rw [(extend_acts e h).pure,map_mul (rename σ),map_mul (rename σ),
      rename_rename,rename_rename,rename_rename]
    exact (extend_acts (relabel e σ) h).pure f g

theorem inside_exists (S : Finset (Fin (N+1))) (hs : S.card = q+1)
    (hlt : S.card < N+1) : ∃ (u : ℕ) (e : Split N u q), insideSet e = S := by
  obtain ⟨u,e,he,hj⟩ := exists_split S hs hlt
  refine ⟨u,e,Finset.ext fun i => ?_⟩
  simp only [insideSet,Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨by rintro ⟨j,rfl⟩; exact he j,hj i⟩

end FQHEResearch.JainA05LocalRelabel
