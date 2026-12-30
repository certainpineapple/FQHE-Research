import FQHEResearch.JainA09Internal
import FQHEResearch.JainA09Descent

/-! Paper I, §27. Above-threshold components cannot affect
the internal conditions of the leading six-body jet. -/

open MvPolynomial
namespace FQHEResearch.JainA09Leading
open FQHEResearch.JainA02RelativeIdeal
open FQHEResearch.JainA02FluxBasis
open FQHEResearch.JainA02PhysicalHilbert
open FQHEResearch.JainA02PhysicalRelative
open FQHEResearch.JainA02PhysicalH0
open FQHEResearch.JainA09Jet
open FQHEResearch.JainA09Minimum
open FQHEResearch.JainA09Internal

variable {N M p t : ℕ} {S : Finset (Fin (N+1))} {o : Fin (N+1)}

theorem leading_internal (ho : o ∈ S) (f : FluxSpace N M)
    (hx : physicalEquiv _ _ f ∈ highRelativeSpan S (t+1) ⊔ internal S p)
    (d : Fin (N+1) →₀ ℕ) (hd : coeff d (centered o f.val) ≠ 0)
    (he : order o S d = t) (T : Finset (Fin (N+1))) (ht : T ∈ activeClusters N)
    (hT : T ⊆ S) (hot : o ∈ T) : cutoff p T.card ≤ order o T d := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,rfl⟩ := (physicalEquiv N M).surjective x
  obtain ⟨b,rfl⟩ := (physicalEquiv N M).surjective y
  have hsum : a+b = f := (physicalEquiv N M).injective (by rw [map_add,hxy])
  rw [← relative_equals_highest_sectors S o ho,relativeH_mem,ideal_iff ho] at hx
  have ha : coeff d (centered o a.val) = 0 := by
    by_contra hn
    have := hx d hn
    omega
  unfold centered at hd ha
  rw [← hsum,Submodule.coe_add,map_add,coeff_add,ha,zero_add] at hd
  have hb := (internal_mem S p _).mp hy T ht hT o hot
  rw [relativeH_mem,ideal_iff hot] at hb
  exact hb d hd

theorem leading_six (f : FluxSpace N M)
    (h : ∀ S : Finset (Fin (N+1)), S.card = 6 →
      physicalEquiv _ _ f ∈ highRelativeSpan S (15*p+3) ⊓
        (highRelativeSpan S (15*p+3+1) ⊔ internal S p)) : SixJet p f.val := by
  intro S hs o ho d hd
  obtain ⟨h0,h1⟩ := Submodule.mem_inf.mp (h S hs)
  rw [← relative_equals_highest_sectors S o ho,relativeH_mem,ideal_iff ho] at h0
  refine ⟨h0 d hd,?_⟩
  intro he T hT hot
  constructor <;> intro ht
  · have ha : T ∈ activeClusters N := by simp [activeClusters,ht]
    simpa [cutoff,ht] using leading_internal ho f h1 d hd he T ha hT hot
  · have ha : T ∈ activeClusters N := by simp [activeClusters,ht]
    simpa [cutoff,ht] using leading_internal ho f h1 d hd he T ha hT hot

end FQHEResearch.JainA09Leading
