import FQHEResearch.ChargedB05Sector

namespace FQHEResearch.Exciton
open JainA02RelativeIdeal JainA05LocalRows JainA02FluxOperators JainA02GlobalRaise JainA02PhysicalHilbert

variable {q p m J : ℕ}

/-- A genuine electronic highest vector chosen in the orthogonal
complement of the entire two-shell sector. J is twice the spin. -/
structure Peak (p m J : ℕ) (v : H q (p*q+m)) : Prop where
  ne : v ≠ 0
  extra : v ∈ (sector p m q)ᗮ
  mem : v ∈ admitted p m q
  raise : up q (p*q+m) v = 0
  weight : twiceZ q (p*q+m) v = (J:ℂ) • v

theorem sector_in_admitted (hp : 1 ≤ p) (hm : m+4 ≤ q+1) :
    sector p m q ≤ admitted p m q := fun _ h=>ordinary_sub_U hp hm h

theorem sector_zero (x : H q (p*q+m)) (h : x ∈ sector p m q)
    (h' : x ∈ (sector p m q)ᗮ) : x = 0 :=
  inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp h' x h)

theorem split_peak (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (x : H q (p*q+m))
    (hU : x ∈ admitted p m q) (hne : x ∉ sector p m q)
    (hr : up q (p*q+m) x ∈ sector p m q)
    (hz : twiceZ q (p*q+m) x = (J:ℂ) • x) :
    ∃ v : H q (p*q+m), Peak p m J v ∧ x-v ∈ sector p m q := by
  let W := sector p m q
  letI : CompleteSpace W := FiniteDimensional.complete ℂ W
  obtain ⟨w,hw,v,hv,h⟩ := Submodule.exists_add_mem_mem_orthogonal W x
  have hw' : x-v ∈ W := by rw [h,add_sub_cancel_right]; exact hw
  have hi := physical_stable _ (ordinary_axis hp hm)
  have ho := sector_orthogonal hp hm
  refine ⟨v,⟨?_,hv,?_,?_,?_⟩,hw'⟩
  · intro e
    apply hne
    rwa [h,e,add_zero]
  · rw [show v=x-w by rw [h]; abel]
    exact (admitted p m q).sub_mem hU (sector_in_admitted hp hm hw)
  · apply sector_zero _ _ (ho.1 v hv)
    rw [show v=x-w by rw [h]; abel,map_sub]
    exact W.sub_mem hr (hi.1 w hw)
  · apply sub_eq_zero.mp
    apply sector_zero _ _ (Wᗮ.sub_mem (ho.2.2 v hv) (Wᗮ.smul_mem _ hv))
    rw [show v=x-w by rw [h]; abel,map_sub,hz,smul_sub]
    rw [show ∀ a b c : H q (p*q+m),a-b-(a-c)=c-b by intros; abel]
    exact W.sub_mem (W.smul_mem _ hw) (hi.2.2 w hw)

theorem theta_peak (hp : 1 ≤ p) (hm : m+4 ≤ q+1) (hm' : 1 ≤ m)
    (T : Fin q → Row) (ht : ∀ i,InK (p*q) m (T i))
    (hne : theta p m T ∉ ordinary p m q)
    (hr : globalRaise (theta p m T) ∈ ordinary p m q)
    (hz : zLinear (p*q+m) Finset.univ (theta p m T) = (J:ℂ) • theta p m T) :
    ∃ v : H q (p*q+m), Peak p m J v ∧
      coherent p m (head (e m) T) - polynomial q (p*q+m) v ∈ ordinary p m q := by
  let x := physicalEquiv q (p*q+m) ⟨theta p m T, theta_flux hp hm hm' T ht⟩
  have hx : polynomial q (p*q+m) x = theta p m T := polynomial_eq _
  have h1 : x ∈ admitted p m q := by
    rw [admitted,Submodule.mem_comap,hx]
    exact theta_in_U _ _ _
  have h2 : x ∉ sector p m q := by rwa [sector,Submodule.mem_comap,hx]
  have h3 : up q (p*q+m) x ∈ sector p m q := by
    rw [sector,Submodule.mem_comap,polynomial_up,hx]
    exact hr
  have h4 : twiceZ q (p*q+m) x = (J:ℂ) • x := by
    apply polynomial_injective
    rwa [polynomial_twiceZ,map_smul,hx]
  obtain ⟨v,hv,h⟩ := split_peak hp hm x h1 h2 h3 h4
  rw [sector,Submodule.mem_comap,map_sub,hx] at h
  exact ⟨v,hv,by simpa using Submodule.add_mem _ (coherent_mod hp hm hm' T ht) h⟩

end FQHEResearch.Exciton
