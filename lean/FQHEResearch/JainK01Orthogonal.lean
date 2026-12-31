import FQHEResearch.JainK01Crossing
import FQHEResearch.JainA09Coefficients

/-! Paper II, Appendix A3. A physical orthogonal splitting avoids
a choice of linear functional in the quotient. The same projection
can be used against each of the possible extra spectators. -/

namespace FQHEResearch.JainK01Orthogonal
open FQHEResearch
open JainA02PhysicalHilbert JainA02PhysicalRelative JainA09Pole
open JainA09Coefficients JainA09Rule JainA09Invariant JainK01Crossing

variable {N M t : ℕ} {S : Finset (Fin (N+1))} {W : Submodule ℂ (H N M)}

theorem le_accepted (hW : Invariant S W) : W ≤ accepted S t W := by
  apply le_core hW
  exact fun x hx => stable_pole hW t x hx

theorem reject_high (hW : Invariant S W) (ht : 2*t ≤ S.card*M) (o : Fin (N+1))
    (ho : o ∈ S) {x : H N M} (hx : x ∈ highRelativeSpan S (t+1) ⊔ W) :
    reject W x ∈ highRelativeSpan S (t+1) := by
  have h0 : Invariant S (⊥ : Submodule ℂ (H N M)) := by
    constructor <;> intro y hy <;> rw [Submodule.mem_bot] at hy <;> simp [hy]
  have he : accepted S t (⊥ : Submodule ℂ (H N M)) = highRelativeSpan (M:=M) S (t+1) := by
    rw [accepted_eq h0 ht o ho,sup_bot_eq]
  have hb : accepted S t W ⊓ Wᗮ ≤ accepted S t ⊥ := by
    apply le_core ((core_invariant _ _).inf hW.orth)
    intro y hy
    have hm : pole S t y ∈ W := Submodule.mem_comap.mp (core_le _ _ hy.1)
    have hn := stable_pole hW.orth t y hy.2
    change pole S t y = 0
    exact (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal W _).mp hn _ hm))
  rw [← he]
  apply hb
  rw [← accepted_eq hW ht o ho] at hx
  change x - (W.orthogonalProjection x : H N M) ∈ _
  exact ⟨Submodule.sub_mem _ hx (le_accepted hW (W.orthogonalProjection x).prop),
    W.sub_orthogonalProjection_mem_orthogonal x⟩

theorem recover {x : H N M} (hx : reject W x ∈ highRelativeSpan S (t+1)) :
    x ∈ highRelativeSpan S (t+1) ⊔ W :=
  Submodule.mem_sup.mpr ⟨_,hx,_,(W.orthogonalProjection x).prop,sub_add_cancel _ _⟩

end FQHEResearch.JainK01Orthogonal
