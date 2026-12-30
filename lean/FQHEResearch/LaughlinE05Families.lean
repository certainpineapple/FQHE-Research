import FQHEResearch.LaughlinE05TripleKernel
import FQHEResearch.LaughlinE05Density

namespace FQHEResearch.LaughlinE05
open Finset
noncomputable section

variable {ι : Type} [Fintype ι] {a L : ℕ}

def squareFamily (f : ι → Module.Dual ℝ (State a L)) : Block a L :=
  squares (f ∘ (Fintype.equivFin ι).symm)

theorem squareFamily_local (f : ι → Module.Dual ℝ (State a L)) :
    Local (squareFamily f) := squares_local _

theorem squareFamily_penalty (f : ι → Module.Dual ℝ (State a L)) :
    Penalty (squareFamily f) := squares_penalty _

theorem squareFamily_kills (f : ι → Module.Dual ℝ (State a L)) (x : Ket a L) :
    Kills (squareFamily f) x ↔ ∀ i, f i x.1 = 0 ∧ f i x.2 = 0 := by
  rw [squareFamily,squares_kills]
  constructor
  · intro h i
    simpa only [Function.comp_apply,Equiv.symm_apply_apply,value_zero] using
      (value_zero (f i) x).mp (by simpa using h ((Fintype.equivFin ι) i))
  · intro h i
    exact (value_zero _ _).mpr (h _)

def pairFamily (L : ℕ) : ((Fin (L+1) × Bool) ⊕ Unit) → Module.Dual ℝ (State 2 L)
  | .inl (K,b) => pairOp L K.val (weightTwo K.val (if b then 1 else 3))
  | .inr _ => pairOp L (L+1) (boundaryWeight (L+1))

def tripleFamily (L : ℕ) (i : Fin (L-4)) : Module.Dual ℝ (State 3 L) :=
  tripleOp L (L+7+i.val)

theorem pairFamily_zero (x : State 2 L) :
    (∀ i, pairFamily L i x = 0) ↔ pairPass x := by
  constructor
  · intro h
    refine ⟨?_,h (.inr ())⟩
    intro K hK s hs
    rcases hs with rfl | rfl
    · exact h (.inl (⟨K,by omega⟩,true))
    · exact h (.inl (⟨K,by omega⟩,false))
  · rintro ⟨h,hb⟩ (⟨K,b⟩ | u)
    · cases b
      · exact h K.val (by have := K.isLt; omega) 3 (Or.inr rfl)
      · exact h K.val (by have := K.isLt; omega) 1 (Or.inl rfl)
    · exact hb

theorem tripleFamily_zero (x : State 3 L) :
    (∀ i, tripleFamily L i x = 0) ↔ triplePass x := by
  constructor
  · intro h K hK hK'
    have hi : K-(L+7) < L-4 := by omega
    simpa [tripleFamily,show L+7+(K-(L+7))=K by omega] using h ⟨K-(L+7),hi⟩
  · intro h i
    exact h _ (by omega) (by have := i.isLt; omega)

theorem pairFamily_kills (x : Ket 2 L) (hL : 2 ≤ L) :
    Kills (squareFamily (pairFamily L)) x ↔ InSpace
      (windowSupport 2 5 L (show 5+1=2*3 by decide)) x := by
  rw [squareFamily_kills]
  simp only [forall_and,pairFamily_zero,InSpace,pairPass_iff hL]

end
end FQHEResearch.LaughlinE05
