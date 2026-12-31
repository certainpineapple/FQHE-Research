import FQHEResearch.StaticD06LiftJet
import FQHEResearch.StaticD06Build

/-! The labelled spin and order sums of the polar integral, without
duplicating the spectator patterns. -/

namespace FQHEResearch.StaticD06
open StaticD03.Plane StaticD05 StaticD05.Four StaticD01
noncomputable section

theorem sum_orders (p : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ o : Order p, f o.val.1.val o.val.2.val) =
      ∑ b ∈ Finset.range p, ∑ a ∈ Finset.range p, if a+b < p then f a b else 0 := by
  let S := (Finset.range p) ×ˢ (Finset.range p)
  let T := S.filter fun u => u.2 + u.1 < p
  have ht : (∑ x ∈ T, f x.2 x.1) =
      ∑ b ∈ Finset.range p, ∑ a ∈ Finset.range p, if a+b < p then f a b else 0 := by
    unfold T S
    rw [Finset.sum_filter,Finset.sum_product]
  rw [← ht]
  refine Finset.sum_bij (fun o _ => (o.val.2.val,o.val.1.val)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro o _
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr o.val.2.isLt,Finset.mem_range.mpr o.val.1.isLt⟩,o.prop⟩
  · intro a _ b _ he
    exact Subtype.ext (Prod.ext (Fin.ext (Prod.mk.inj he).2) (Fin.ext (Prod.mk.inj he).1))
  · rintro ⟨b,a⟩ h
    simp only [T,S,Finset.mem_filter,Finset.mem_product,Finset.mem_range] at h
    exact ⟨⟨(⟨a,h.1.2⟩,⟨b,h.1.1⟩),h.2⟩,Finset.mem_univ _,rfl⟩

theorem seat_spin : ∀ e c, spin e (seat e c) = low ∧ spin (opposite e) (seat e c) = c :=
  by decide +kernel

theorem seat_full (e : Edge) (s : Pattern 4) (h : spin e s = low) :
    seat e (spin (opposite e) s) = s := by
  have hv : ∀ a b c d : Bool, ∀ i : Edge, ∀ k : Fin 4, spin i ![a,b,c,d] = low →
      seat i (spin (opposite i) ![a,b,c,d]) k = ![a,b,c,d] k := by decide +kernel
  have hs : ![s 0,s 1,s 2,s 3] = s := by funext i; fin_cases i <;> rfl
  funext k
  have he := hv (s 0) (s 1) (s 2) (s 3) e k
  rw [hs] at he
  exact he h

theorem sum_seats (e : Edge) (f : Pattern 4 → ℝ) :
    (∑ s, if spin e s = low then f s else 0) = ∑ c, f (seat e c) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun c _ => seat e c) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun c _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(seat_spin e c).1⟩
  · intro c _ d _ he
    exact (seat_spin e c).2.symm.trans ((congrArg (spin (opposite e)) he).trans (seat_spin e d).2)
  · exact fun s h => ⟨_,Finset.mem_univ _,seat_full e s (Finset.mem_filter.mp h).2⟩

theorem pair_seats (p : ℕ) (e : Edge) (F : Wave 4) :
    pair p e F = planeWeight p / 2 * ∑ c, ∑ o : Order p,
      if (o.val.1.val+o.val.2.val+1)%2 = p%2 then
        Four.jetEnergy e (seat e c) F o.val.1.val o.val.2.val else 0 := by
  let f := fun s => ∑ o : Order p, if (o.val.1.val+o.val.2.val+1)%2 = p%2 then
    Four.jetEnergy e s F o.val.1.val o.val.2.val else 0
  change pair p e F = _ * ∑ c, f (seat e c)
  rw [pair,StaticD05.contact,← sum_seats e f]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [spin,low,Prod.mk.injEq,f,Four.jetEnergy,displaced,StaticD01.Plane.coeffAt]
  split_ifs with h
  · simp only [h.1,h.2,true_and]
  · refine Finset.sum_eq_zero fun o _ => if_neg fun hv => h ⟨hv.1,hv.2.1⟩

end
end FQHEResearch.StaticD06
