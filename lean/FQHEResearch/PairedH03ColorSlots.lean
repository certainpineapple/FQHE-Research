import FQHEResearch.PairedH03Scene
import FQHEResearch.PairedH03Ordinary
import FQHEResearch.PairedH03Relabel

/-! Matching counts for the two alphabets identify a specialization
up to separate permutations of the input labels. -/

open MvPolynomial Finset
noncomputable section
namespace FQHEResearch.PairedH03
open JainA02RelativeIdeal Graph

variable {N a b j R : ℕ} {t : ℂ}

open JainA02RestrictionOrbit

variable {n : ℕ} {K L : Finset (Fin n)}
  {u v : PairVar a b → Fin n × Bool}

theorem blue_slots (u : PairVar a b → Fin n × Bool) (i : Fin n) (c : Bool) :
    (slots u i c ∩ blueSet a b).card =
      (univ.filter (fun l : Fin b => u (.inr l) = (i,c))).card := by
  have he : slots u i c ∩ blueSet a b =
      (univ.filter (fun l : Fin b => u (.inr l) = (i,c))).image Sum.inr := by
    ext l
    cases l <;> simp
  rw [he,card_image_of_injective _ Sum.inr_injective]

theorem red_slots (u : PairVar a b → Fin n × Bool) (i : Fin n) (c : Bool) :
    (slots u i c \ blueSet a b).card =
      (univ.filter (fun l : Fin a => u (.inl l) = (i,c))).card := by
  have he : slots u i c \ blueSet a b =
      (univ.filter (fun l : Fin a => u (.inl l) = (i,c))).image Sum.inl := by
    ext l
    cases l <;> simp
  rw [he,card_image_of_injective _ Sum.inl_injective]

theorem color_orbit (H : Fits u (blueSet a b) K L) (G : Fits v (blueSet a b) K L) :
    ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin b)),
      u = v ∘ Equiv.sumCongr σ τ := by
  have ha (x : Fin n × Bool) :
      Fintype.card {i // (u ∘ Sum.inl) i = x} = Fintype.card {i // (v ∘ Sum.inl) i = x} := by
    rcases x with ⟨i,c⟩
    simp only [Fintype.card_subtype,Function.comp_apply,← red_slots]
    cases c <;> simp [H.redBase,G.redBase,H.redExtra,G.redExtra]
  have hb (x : Fin n × Bool) :
      Fintype.card {i // (u ∘ Sum.inr) i = x} = Fintype.card {i // (v ∘ Sum.inr) i = x} := by
    rcases x with ⟨i,c⟩
    simp only [Fintype.card_subtype,Function.comp_apply,← blue_slots]
    cases c <;> simp [H.blueBase,G.blueBase,H.blueExtra,G.blueExtra]
  refine ⟨fiberPermutation _ _ ha,fiberPermutation _ _ hb,?_⟩
  funext x
  cases x with
  | inl i => exact congrFun (fiberPermutation_commutes _ _ ha).symm i
  | inr i => exact congrFun (fiberPermutation_commutes _ _ hb).symm i

def atSlots (t : ℂ) (z : Fin n → ℂ) (u : PairVar a b → Fin n × Bool) (Q : Poly (PairVar a b)) :=
  paint (Polynomial.C (t/2-1)) (shift z ∘ u) univ (blueSet a b) *
    eval₂Hom Polynomial.C (shift z ∘ u) Q

theorem slots_eq {Q : Poly (PairVar a b)} (hQ : separate Q)
    (H : Fits u (blueSet a b) K L) (G : Fits v (blueSet a b) K L) (t : ℂ) (z : Fin n → ℂ) :
    atSlots t z u Q = atSlots t z v Q := by
  obtain ⟨σ,τ,rfl⟩ := color_orbit H G
  let e := Equiv.sumCongr σ τ
  have hp (i) : e i ∈ blueSet a b ↔ i ∈ blueSet a b := by cases i <;> simp [e]
  have hs : rename e Q = Q := by
    have he : ⇑e = Sum.map σ (id : Fin b → Fin b) ∘ Sum.map (id : Fin a → Fin a) τ := by
      funext x; cases x <;> rfl
    rw [he,← rename_rename,hQ.2,hQ.1]
  unfold atSlots
  rw [← Function.comp_assoc,paint_perm e hp]
  congr 1
  rw [← eval₂Hom_rename,hs]

end FQHEResearch.PairedH03
