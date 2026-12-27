import FQHEResearch.JainA08GraphRootOne

/-! At n = 2 identify the first and last pairs. Their total powers
are 0 and 6. The cap of three forces the labelled powers uniquely. -/

open MvPolynomial
namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Support
open FQHEResearch.JainA08Occupation

noncomputable abbrev fourRoot : Fin 4 →₀ ℕ := rootLabel (n := 2) rfl 1

def twoGroups (i : Fin 4) : Fin 2 := if i.val < 2 then 0 else 1

noncomputable def pairPowers : Fin 2 →₀ ℕ := Finsupp.single 1 6

theorem twoGroup_powers (d : Fin 4 →₀ ℕ) :
    Finsupp.mapDomain twoGroups d = pairPowers ↔ d 0 + d 1 = 0 ∧ d 2 + d 3 = 6 := by
  constructor
  · intro he
    have h₁ := DFunLike.congr_fun he 0
    have h₂ := DFunLike.congr_fun he 1
    rw [map_at] at h₁ h₂
    simp [Fin.sum_univ_succ,twoGroups,pairPowers,Finsupp.single_apply] at h₁ h₂
    omega
  · rintro ⟨h₁,h₂⟩
    ext i
    rw [map_at]
    fin_cases i <;> simp [Fin.sum_univ_succ,twoGroups,pairPowers,Finsupp.single_apply] <;> omega

theorem fourRoot_values :
    fourRoot 0 = 0 ∧ fourRoot 1 = 0 ∧ fourRoot 2 = 3 ∧ fourRoot 3 = 3 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem four_fusion {f : MvPolynomial (Fin 4) ℂ}
    (hs : Supported 1 (indexedRoot (n := 2) rfl 1) f) :
    coeff pairPowers (rename twoGroups f) = coeff fourRoot f := by
  rw [merged_coeff,Finset.sum_filter]
  have hroot : Finsupp.mapDomain twoGroups fourRoot = pairPowers := by
    rw [twoGroup_powers]; exact ⟨rfl,rfl⟩
  rw [Finset.sum_eq_single fourRoot]
  · rw [if_pos hroot]
  · intro d hd hne
    apply if_neg
    intro he
    obtain ⟨a,b⟩ := (twoGroup_powers d).mp he
    obtain ⟨e₀,e₁,e₂,e₃⟩ := fourRoot_values
    have cap (i : Fin 4) : d i ≤ 3 :=
      allowed_cap (n := 2) rfl le_rfl le_rfl (hs d (mem_support_iff.mp hd)) i
    have h₂ := cap 2
    have h₃ := cap 3
    apply hne
    ext i
    fin_cases i
    · change d 0 = fourRoot 0; omega
    · change d 1 = fourRoot 1; omega
    · change d 2 = fourRoot 2; omega
    · change d 3 = fourRoot 3; omega
  · intro he
    rw [if_pos hroot,not_mem_support_iff.mp he]

abbrev PairName := Slot 0 1
abbrev Four := Vertex 0 1

def fourIndex : Four → Fin 4
  | .inl (.inl (.inl _)) => 0
  | .inr (.inl (.inl _)) => 1
  | .inl (.inl (.inr (.inr _))) => 2
  | .inr (.inl (.inr (.inr _))) => 3

noncomputable def fourSeats : Four ≃ Fin 4 :=
  Equiv.ofBijective fourIndex ((Fintype.bijective_iff_injective_and_card _).mpr (by
    refine ⟨?_,by rw [card_vertex,Fintype.card_fin]⟩
    rintro (((⟨⟩|i|j)|k)|((⟨⟩|i|j)|k)) (((⟨⟩|i'|j')|k')|((⟨⟩|i'|j')|k'))
    all_goals first | exact Fin.elim0 i | exact Fin.elim0 k | exact Fin.elim0 i' | exact Fin.elim0 k' |
      simp [fourIndex]
    all_goals exact Subsingleton.elim _ _))

def pairNumber : PairName → Fin 2
  | .inl _ => 0
  | .inr _ => 1

theorem twoGroups_fourSeats (v : Four) : twoGroups (fourSeats v) = pairNumber (slot v) := by
  rcases v with ((⟨⟩ | i | j) | k) | ((⟨⟩ | i | j) | k)
  all_goals first | rfl | exact Fin.elim0 i | exact Fin.elim0 k

end FQHEResearch.JainA08Graph
