import FQHEResearch.ChargedB09ShellCoverage

namespace FQHEResearch.ChargedB09

theorem sectorRange_le_jointRange {I : Type*} [Fintype I] [DecidableEq I]
    (K H : I → ℕ) (i : I) :
    LinearMap.range (exteriorSynthesis (K i) (H i)) ≤ LinearMap.range (jointSynthesis K H) := by
  rw [exteriorSynthesis_range,jointSynthesis_range]
  apply Submodule.span_le.mpr
  rintro _ ⟨S,rfl⟩
  exact Submodule.subset_span ⟨⟨i,S⟩,rfl⟩

theorem exteriorSlater_mem_shellCut {k h a d : ℕ} (S : ExteriorRows k h)
    (hk : 2 ≤ k) (hkd : k ≤ d) (ha : h ≤ a) :
    exteriorSlater S ∈ shellCut a d := by
  classical
  let R := exteriorPick S
  let L : Fin 8 → ℕ := fun i => level k (R i).val
  let I : Fin 8 → ℕ := fun i => orbit (R i).val
  let T := Finset.univ.filter fun i : Fin 8 => 10 ≤ (R i).val
  have himage : T.image R = highRows S.val := by
    ext r
    simp only [T,highRows,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact ⟨exteriorPick_mem S i,hi⟩
    · rintro ⟨hr,hhi⟩
      have he : r ∈ Set.range R := by rw [exteriorPick_range]; exact hr
      obtain ⟨i,hi⟩ := he
      exact ⟨i,hi.symm ▸ hhi,hi⟩
  have hc : T.card=h := by
    rw [← Finset.card_image_of_injective T (exteriorPick_strictMono S).injective,himage]
    exact S.property.2
  apply Submodule.subset_span
  refine ⟨L,I,T,by rw [hc]; exact ha,?_,?_,rfl⟩
  · intro i
    change level k (R i).val ≤ if i∈T then d else 1
    by_cases hi : i∈T
    · have hh : 10 ≤ (R i).val := (Finset.mem_filter.mp hi).2
      rw [if_pos hi]
      unfold level
      split_ifs <;> omega
    · have hh : ¬ 10 ≤ (R i).val := by
        intro H
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)
      rw [if_neg hi]
      unfold level
      split_ifs <;> omega
  · intro i
    have hh := orbit_level_bound (R i).isLt
    change orbit (R i).val < 4+2*level k (R i).val
    omega

theorem shellCut_one_eq_jointRange (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 14) :
    shellCut 1 d = LinearMap.range (jointSynthesis (@oneK d) (@oneH d)) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,I,S,hS,hL,hI,rfl⟩
    obtain ⟨p,hpc,hp⟩ := one_high_shell d hd hD L S hS hL
    have hk : 2 ≤ oneK p := by
      rcases p.property with h|h
      · change 2 ≤ p.val.1.val
        rw [h.1]
      · exact h.1
    apply sectorRange_le_jointRange (@oneK d) (@oneH d) p
    rw [hpc]
    exact shellTuple_sector_range (oneK p) hk L I hp hI
  · rw [jointSynthesis_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,S⟩,rfl⟩
    have hk : 2 ≤ oneK p := by
      rcases p.property with h|h
      · change 2 ≤ p.val.1.val
        rw [h.1]
      · exact h.1
    have hkd : oneK p ≤ d := by
      rcases p.property with h|h
      · change p.val.1.val ≤ d
        rwa [h.1]
      · exact h.2.1
    have hh : oneH p ≤ 1 := by
      have hp := p.val.2.isLt
      change p.val.2.val ≤ 1
      omega
    exact exteriorSlater_mem_shellCut S hk hkd hh

theorem shellCut_two2_eq_jointRange :
    shellCut 2 2 = LinearMap.range (jointSynthesis twoK twoH) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨L,I,S,hS,hL,hI,rfl⟩
    let A := Finset.univ.filter fun i : Fin 8 => 1<L i
    have hsub : A ⊆ S := by
      intro i hi
      have hh := (Finset.mem_filter.mp hi).2
      by_contra hn
      have hb := hL i
      rw [if_neg hn] at hb
      omega
    have hc : A.card ≤ 2 := (Finset.card_le_card hsub).trans hS
    let p : TwoTag := ⟨A.card,by omega⟩
    have hval : ∀ i, L i=0 ∨ L i=1 ∨ L i=2 := by
      intro i
      have hh := hL i
      split_ifs at hh <;> omega
    exact sectorRange_le_jointRange twoK twoH p (shellTuple_sector_range 2 (by decide) L I hval hI)
  · rw [jointSynthesis_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨p,S⟩,rfl⟩
    exact exteriorSlater_mem_shellCut S (by change 2≤2; decide) (by change 2≤2; decide) (Nat.le_of_lt_succ p.isLt)

end FQHEResearch.ChargedB09
