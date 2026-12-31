import FQHEResearch.JainA05NestedAction
import FQHEResearch.ChargedF04Support

/-! Paper IV, P.1. Tracing two successive sets of spectator variables
gives precisely the support for their union, with no dimension hypothesis. -/

open MvPolynomial
namespace FQHEResearch.OrderJump
open JainA05RankStability.Exterior JainA02RelativeIdeal
open JainA05Detector JainA05NestedAction ParticleSupport

variable {n u r v s : ℕ}

theorem coefficient_combine (e : Split n u r) (f : Split r v s)
    (a : Exp (u+1+v)) (F : P n) :
    coefficient (combine e f) a F =
      coefficient f (restrictExp (right u v) a) (coefficient e (restrictExp (left u v) a) F) := by
  ext b
  let g := combine e f
  let d := Finsupp.mapDomain (outIdx g) a + Finsupp.mapDomain (inIdx g) b
  obtain ⟨ha,hb⟩ := (split_exp g a b d).mp rfl
  have hl : restrictExp (left u v) a = restrictExp (outIdx e) d := by
    rw [ha]
    ext i
    exact congrArg d (congrFun (combine_left e f) i)
  have hr : restrictExp (right u v) a =
      restrictExp (outIdx f) (restrictExp (inIdx e) d) := by
    rw [ha]
    ext i
    exact congrArg d (congrFun (combine_right e f) i)
  have hi : b = restrictExp (inIdx f) (restrictExp (inIdx e) d) := hb
  rw [hl,hr]
  conv_lhs => rw [ha,hb,← coeff_separate g]
  rw [hi,← coeff_separate f,← coeff_separate e]

theorem support_combine (e : Split n u r) (f : Split r v s)
    (S : Submodule ℂ (P n)) : support (combine e f) S = support f (support e S) := by
  apply le_antisymm
  · refine support_le.mpr fun F hF d => ?_
    rw [coefficient_combine]
    exact slice_mem f (slice_mem e hF _) _
  refine support_le.mpr ?_
  intro G hG b
  suffices support e S ≤ (support (combine e f) S).comap (coefficient f b) from this hG
  refine support_le.mpr fun F hF a => ?_
  let z : Split (u+1+v) u v := (@finSumFinEquiv (u+1) (v+1)).symm
  let d := Finsupp.mapDomain (outIdx z) a + Finsupp.mapDomain (inIdx z) b
  obtain ⟨ha,hb⟩ := (split_exp z a b d).mp rfl
  have hm := slice_mem (combine e f) hF d
  rw [coefficient_combine] at hm
  rw [ha,hb]
  exact hm

theorem support_line_le (e : Split n u r) (F : P n) (T : Submodule ℂ (P r)) :
    support e (Submodule.span ℂ {F}) ≤ T ↔ ∀ d, coefficient e d F ∈ T := by
  rw [support_le]
  refine ⟨fun h => h F (Submodule.subset_span (Set.mem_singleton _)),?_⟩
  intro h G hG d
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hG
  rw [map_smul]
  exact T.smul_mem a (h d)

theorem split_exists (h : n = u+1+r) : Nonempty (Split n u r) := by
  exact ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_sum,Fintype.card_fin]; omega)⟩

theorem factor_split (f : Split r v s) (h : Split n (u+1+v) s) :
    ∃ e : Split n u r, combine e f = h := by
  let a := (Equiv.sumCongr (Equiv.refl (Fin (u+1))) f).trans
    ((Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)))
  refine ⟨h.trans a.symm,?_⟩
  change (h.trans a.symm).trans a = h
  ext i
  exact a.apply_symm_apply (h i)

theorem proper_from_last {S T : Submodule ℂ (P (r+1))}
    (h : ∀ e : Split (r+1) 0 r, support e S ≤ support e T)
    (g : Split (r+1) u s) : support g S ≤ support g T := by
  have hc := Fintype.card_congr g
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hc
  cases u with
  | zero =>
    have hs : s = r := by omega
    subst s
    exact h g
  | succ v =>
    revert g
    rw [show v+1 = 0+1+v by omega]
    intro g
    obtain ⟨f⟩ := split_exists (n:=r) (u:=v) (r:=s) (by omega)
    obtain ⟨e,rfl⟩ := factor_split f g
    rw [support_combine,support_combine]
    exact support_mono _ (h e)

end FQHEResearch.OrderJump
