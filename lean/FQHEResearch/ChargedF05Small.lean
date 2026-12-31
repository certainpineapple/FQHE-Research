import FQHEResearch.ChargedF05Transfer
import FQHEResearch.ChargedF06Six

/-! W.5 through six particles. At the first three sizes take the A06
forbidden columns. At six particles use the second A02 singlet. -/

open MvPolynomial
namespace FQHEResearch.OrbitalWindow
open JainA02RelativeIdeal JainA05LocalRows JainA08Occupation

variable {p n k ℓ b : ℕ}

theorem small_witness (hp : 1 ≤ p) (hl : 1 ≤ n) (hu : n ≤ 4) :
    ∃ f : P (n+1), Statistics p f ∧ IsHomogeneous f (target p (n+2)) ∧
      (∀ d, firstCoeff d f ∈ U n p) ∧ f ∉ U (n+1) p := by
  rcases hu.eq_or_lt with rfl|h
  · obtain ⟨f,hb,hg,hout⟩ := OrderJump.six_column hp
    have ht : target p (4+2) = 15*p+3 := by norm_num [target,Nat.choose]; omega
    rw [ht]
    exact ⟨f.val,hb.stats,hg,fun d =>
      OrderJump.proper_U hp hl le_rfl hb (headSplit 4) (Finsupp.equivFunOnFinite.symm (fun _ => d)),hout⟩
  · have h₁ : 2 ≤ n+1 := by omega
    have h₂ : n+1 ≤ 4 := h
    obtain ⟨_,hb,_,hg,_⟩ := JainA06.column_spec hp h₁ h₂
    have ht : target p (n+2) = JainA06.deficit p (n+1) := by
      interval_cases n <;> norm_num [target,JainA06.deficit,Nat.choose] <;> omega
    rw [ht]
    exact ⟨_,hb.stats,hg,fun d => OrderJump.proper_U hp hl hu hb (headSplit n)
      (Finsupp.equivFunOnFinite.symm (fun _ => d)),
      OrderJump.column_out hp h₁ h₂⟩

theorem through_six (hp : 2 ≤ p) (he : Even p) (hk : shellSize p ℓ ≤ k)
    {c : Fin ℓ → ℂ} (hn : ∀ i, c i ≠ 0)
    {H : Interaction ℓ} (h : H.Selects b (scaled c (schmidt k p ℓ)))
    (a : ℕ) (hl : 3 ≤ a) (hu : a ≤ 6) (hm : a ≤ ℓ) (ht : threshold p a ≤ ℓ) :
    a ≤ b := by
  obtain ⟨n,rfl⟩ : ∃ n, a = n+2 := ⟨a-2,by omega⟩
  obtain ⟨_,hs,hg,hc,hout⟩ := small_witness (p:=p) (n:=n) (by omega) (by omega) (by omega)
  exact order_bound hp he hk hm ht hn h hs hg hc hout

end FQHEResearch.OrbitalWindow
