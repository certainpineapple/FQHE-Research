import FQHEResearch.PairedH03Fill
import FQHEResearch.PairedH03Scene

/-! Choose one fixed blue particle at each occupied center. At most
one further blue particle is available for displacement there. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open SingleHole

variable {u : Fin b → Fin a}

theorem Complete.representatives (hu : Complete R u) :
    ∃ S : Finset (Fin b), S.image u = univ.image u ∧
      Set.InjOn u S ∧ Set.InjOn u ↑(Sᶜ) := by
  classical
  obtain ⟨s,he,hi⟩ := Set.exists_image_eq_and_injOn (f:=u) (s:=Set.univ)
  let S := s.toFinset
  have hs : S.image u = univ.image u := by
    apply Finset.coe_injective
    simpa [S] using he
  refine ⟨S,hs,by simpa [S] using hi,?_⟩
  intro i hi j hj hij
  replace hi : i ∉ S := mem_compl.mp hi
  replace hj : j ∉ S := mem_compl.mp hj
  have hk : u j ∈ S.image u := hs.symm ▸ mem_image_of_mem u (mem_univ j)
  obtain ⟨k,hk,hkj⟩ := mem_image.mp hk
  by_contra hn
  have h : ({i,j,k} : Finset _) ⊆ univ.filter (fun l => u l = u j) := by
    intro l hl
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> simp [hij,hkj]
  have hc := (card_le_card h).trans (hu.1 (u j))
  have hik : i ≠ k := fun e => hi (e.symm ▸ hk)
  have hjk : j ≠ k := fun e => hj (e.symm ▸ hk)
  simp [hn,hik,hjk] at hc

theorem count_node {S : Finset (Fin b)} (hi : Set.InjOn u S) (x : Fin a) :
    (S.filter fun i => u i = x).card = bit (S.image u) x := by
  unfold bit
  split
  · rename_i hx
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext l
    simp only [mem_filter,mem_singleton]
    exact ⟨fun h => hi h.1 hi' h.2,fun e => e.symm ▸ ⟨hi',rfl⟩⟩
  · rename_i hx
    rw [card_eq_zero,filter_eq_empty_iff]
    exact fun i hi' e => hx (mem_image.mpr ⟨i,hi',e⟩)

end FQHEResearch.PairedH03
