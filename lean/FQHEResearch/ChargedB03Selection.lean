import FQHEResearch.ChargedB03Contact

/-! Selecting the actual particle labels above the four sites.
The two centers each have two preimages and the two singletons
each have one. No order of the remaining particles is prescribed. -/

open MvPolynomial
namespace FQHEResearch.SingleHole
open JainA02RelativeIdeal JainA05PairMap JainA02FirstPairPhysical

variable {N k s : ℕ} {f : Fin (N+1) → Site k s}

def Sites.six (q : Sites k s) : Fin 6 → Site k s :=
  ![.inl q.i,.inl q.i,.inl q.j,.inl q.j,.inr q.t,.inr q.u]

theorem Sites.select (q : Sites k s) (hf : Paired f) :
    ∃ e : Fin 6 ↪ Fin (N+1), f ∘ e = q.six ∧
      ∀ l, l ∉ Set.range e → ∀ a b x y, q.velocity a b x y (f l) = 0 := by
  obtain ⟨a,b,hab,hi⟩ := Finset.card_eq_two.mp (hf.center q.i)
  obtain ⟨c,d,hcd,hj⟩ := Finset.card_eq_two.mp (hf.center q.j)
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp (hf.single q.t)
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (hf.single q.u)
  let e : Fin 6 → Fin (N+1) := ![a,b,c,d,t,u]
  have h (l) (r) : f l = r ↔ l ∈ preFiber f r := by simp [preFiber]
  have he : f ∘ e = q.six := by
    funext r
    fin_cases r <;> simp [e,six,h,hi,hj,ht,hu]
  have inj : Function.Injective e := by
    intro l r hlr
    have hs : q.six l = q.six r := by rw [← he]; exact congrArg f hlr
    fin_cases l <;> fin_cases r <;>
      simp [six,q.ij,q.ij.symm,q.tu,q.tu.symm] at hs ⊢ <;>
      simp [e,hab,hcd,hab.symm,hcd.symm] at hlr
  refine ⟨⟨e,inj⟩,he,?_⟩
  intro l hl A B x y
  have hn (m : Fin 6) : e m ≠ l := fun h' => hl ⟨m,h'⟩
  have hi' : f l ≠ .inl q.i := by
    rw [ne_eq,h,hi,Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨(hn 0).symm,(hn 1).symm⟩
  have hj' : f l ≠ .inl q.j := by
    rw [ne_eq,h,hj,Finset.mem_insert,Finset.mem_singleton]
    exact not_or.mpr ⟨(hn 2).symm,(hn 3).symm⟩
  have ht' : f l ≠ .inr q.t := by
    rw [ne_eq,h,ht,Finset.mem_singleton]
    exact (hn 4).symm
  have hu' : f l ≠ .inr q.u := by
    rw [ne_eq,h,hu,Finset.mem_singleton]
    exact (hn 5).symm
  cases hfl : f l with
  | inl r => simp [velocity,show r ≠ q.i by rintro rfl; contradiction,
      show r ≠ q.j by rintro rfl; contradiction]
  | inr r => simp [velocity,show r ≠ q.t by rintro rfl; contradiction,
      show r ≠ q.u by rintro rfl; contradiction]

theorem Sites.six_equal (q : Sites k s) {z : Point k s} (hz : q.joined z) (l : Fin 6) :
    z (q.six l) = z (.inl q.i) := by
  fin_cases l <;> simp [six,← hz.1,← hz.2.1,← hz.2.2]

theorem Sites.six_velocity (q : Sites k s) (v x y : ℂ) (l : Fin 6) :
    q.velocity 0 v x y (q.six l) = ![0,0,v,v,x,y] l := by
  fin_cases l <;> simp [six,velocity,q.ij.symm,q.tu.symm]

end FQHEResearch.SingleHole
