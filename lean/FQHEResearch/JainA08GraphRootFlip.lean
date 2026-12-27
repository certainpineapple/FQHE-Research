import FQHEResearch.JainA08GraphRootPack

/-! Independent flips inside the merged pairs, and the induced orbit of
the labelled root. Only the middle pairs contribute a factor of two. -/

namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel

variable {h r m : ℕ}

def exchange (b : Slot h r → Bool) : Vertex h r → Vertex h r
  | .inl (.inl s) => if b s then coreB s else coreA s
  | .inr (.inl s) => if b s then coreA s else coreB s
  | .inl (.inr i) => extraA i
  | .inr (.inr i) => extraB i

theorem exchange_twice (b : Slot h r → Bool) (v : Vertex h r) :
    exchange b (exchange b v) = v := by
  rcases v with (s|i) | (s|i)
  · cases he : b s <;> simp [exchange, coreA, coreB, he]
  · rfl
  · cases he : b s <;> simp [exchange, coreA, coreB, he]
  · rfl

def flips (b : Slot h r → Bool) : Equiv.Perm (Vertex h r) :=
  ⟨exchange b, exchange b, exchange_twice b, exchange_twice b⟩

theorem flip_site (b : Slot 1 r → Bool) (v : Vertex 1 r) : site (flips b v) = site v := by
  change site (exchange b v) = _
  rcases v with (s | i) | (s | i)
  · cases he : b s <;> simp [exchange, coreA, coreB, he, site]
  · rfl
  · cases he : b s <;> simp [exchange, coreA, coreB, he, site]
  · rfl

def middleBits (b : Fin r → Bool) : Slot 1 r → Bool
  | .inr (.inr j) => b j
  | _ => false

noncomputable def shuffle (hN : m = 2*(r+3)) (b : Fin r → Bool) : Equiv.Perm (Fin m) :=
  ((seats hN).symm.trans (flips (middleBits b))).trans (seats hN)

noncomputable def shuffled (hN : m = 2*(r+3)) (b : Fin r → Bool) :=
  Finsupp.mapDomain (shuffle hN b) (rootLabel hN 1)

theorem shuffled_pos (hN : m = 2*(r+3)) (b : Fin r → Bool) (v : Vertex 1 r) :
    shuffled hN b (position hN v) = occupation (exchange (middleBits b) v) := by
  rw [shuffled, Finsupp.mapDomain_equiv_apply]
  change rootLabel hN 1 (seats hN ((flips (middleBits b)).symm
    ((seats hN).symm (seats hN v)))) = _
  rw [Equiv.symm_apply_apply]
  exact root_position hN _

theorem shuffled_pack (hN : m = 2*(r+3)) (b : Fin r → Bool) :
    Finsupp.mapDomain (cluster hN) (shuffled hN b) = packed r := by
  have he : (cluster hN ∘ shuffle hN b) = cluster hN := by
    ext i
    simp [cluster, shuffle, flip_site]
  rw [shuffled, ← Finsupp.mapDomain_comp, he, pack_root]

theorem shuffled_injective (hN : m = 2*(r+3)) : Function.Injective (shuffled hN) := by
  intro a b hab
  funext j
  have he := DFunLike.congr_fun hab (position hN (coreA (regular j)))
  rw [shuffled_pos,shuffled_pos] at he
  cases ha : a j <;> cases hb : b j <;>
    simp [coreA,regular,exchange,middleBits,ha,hb,occupation,coreB] at he ⊢

end FQHEResearch.JainA08Graph
