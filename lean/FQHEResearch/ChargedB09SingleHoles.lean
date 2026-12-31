import FQHEResearch.ChargedB09RowwordSupport

namespace FQHEResearch.ChargedB09

def rowIDs {k h : ℕ} (S : ExteriorRows k h) : Finset ℕ :=
  S.val.image Fin.val

theorem rowIDs_card {k h : ℕ} (S : ExteriorRows k h) : (rowIDs S).card = 8 := by
  rw [rowIDs,Finset.card_image_of_injective _ Fin.val_injective,S.property.1]

theorem rowIDs_high_card {k h : ℕ} (S : ExteriorRows k h) :
    ((rowIDs S).filter (fun j => 10≤j)).card = h := by
  have he : (rowIDs S).filter (fun j => 10≤j) = (highRows S.val).image Fin.val := by
    ext j
    simp only [rowIDs,highRows,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,hj⟩
      exact ⟨i,⟨hi,hj⟩,rfl⟩
    · rintro ⟨i,⟨hi,hj⟩,rfl⟩
      exact ⟨⟨i,hi,rfl⟩,hj⟩
  rw [he,Finset.card_image_of_injective _ Fin.val_injective,S.property.2]

theorem rowIDs_sum {k h : ℕ} (S : ExteriorRows k h) (f : ℕ → ℕ) :
    (∑ j ∈ rowIDs S, f j) = ∑ i : Fin 8, f (exteriorPick S i).val := by
  rw [rowIDs,Finset.sum_image (fun i _ j _ he => Fin.ext he),← exteriorPick_sum]

/-- Exactly three holes among ten ordinary rows and one promoted row.
The original SingleWeight predicate follows from the genuine finite
exterior configuration and the original angular grade, not a numerical
check on a few witness vectors. -/
theorem configWord_singleWeight {k L : ℕ} (S : ExteriorRows k 1)
    (hg : ExteriorGrade S L) :
    ∃ a b c i : ℕ, a<b ∧ b<c ∧ c<10 ∧ i<4+2*k ∧
      configWord S.val = 1023-2^a-2^b-2^c+2^(10+i) ∧
      15+level k a+level k b+level k c+i+L =
        12+orbit a+orbit b+orbit c+k := by
  classical
  let rows := rowIDs S
  let high := rows.filter (fun j => 10≤j)
  let low := rows.filter (fun j => j<10)
  let holes := Finset.range 10 \ low
  have hhigh : high.card=1 := rowIDs_high_card S
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hhigh
  have hu' : u ∈ high := by rw [hu]; simp
  have hu10 : 10≤u := (Finset.mem_filter.mp hu').2
  have hub : u < 14+2*k := by
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hu').1
    exact he ▸ a.isLt
  let i := u-10
  have hi : i<4+2*k := by dsimp [i]; omega
  have hui : u=10+i := by dsimp [i]; omega
  have hlowdiff : low=rows\high := by
    ext j
    simp only [low,high,Finset.mem_filter,Finset.mem_sdiff]
    constructor
    · rintro ⟨hj,hg⟩
      refine ⟨hj,?_⟩
      rintro ⟨_,he⟩
      omega
    · rintro ⟨hj,hg⟩
      refine ⟨hj,?_⟩
      by_contra! hn
      exact hg ⟨hj,hn⟩
  have hhighsub : high ⊆ rows := Finset.filter_subset _ _
  have hlow : low.card=7 := by rw [hlowdiff,Finset.card_sdiff hhighsub,rowIDs_card S,hhigh]
  have hlowsub : low ⊆ Finset.range 10 := fun j hj =>
    Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
  have hholes : holes.card=3 := by
    change (Finset.range 10 \ low).card=3
    rw [Finset.card_sdiff hlowsub,Finset.card_range,hlow]
  let pick := holes.orderEmbOfFin hholes
  let a := pick 0
  let b := pick 1
  let c := pick 2
  have hab : a<b := pick.strictMono (by decide : (0:Fin 3)<1)
  have hbc : b<c := pick.strictMono (by decide : (1:Fin 3)<2)
  have hcm : c∈holes := Finset.orderEmbOfFin_mem _ _ _
  have hc : c<10 := Finset.mem_range.mp (Finset.mem_sdiff.mp hcm).1
  have hset : holes = {a,b,c} := by
    ext j
    constructor
    · intro hj
      have he : j ∈ Set.range pick := by
        rw [show Set.range pick = (↑holes : Set ℕ) from Finset.range_orderEmbOfFin _ _]
        exact hj
      obtain ⟨s,rfl⟩ := he
      fin_cases s <;> simp [a,b,c]
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl|rfl|rfl) <;> exact Finset.orderEmbOfFin_mem _ _ _
  have hsum (f : ℕ → ℕ) :
      (∑ j ∈ rows, f j) + f a + f b + f c =
        (∑ j ∈ Finset.range 10, f j) + f u := by
    have hsum1 := Finset.sum_sdiff hhighsub (f:=f)
    rw [← hlowdiff,hu,Finset.sum_singleton] at hsum1
    have hsum2 := Finset.sum_sdiff hlowsub (f:=f)
    change (∑ j ∈ holes,f j)+(∑ j ∈ low,f j)=_ at hsum2
    rw [hset,Finset.sum_insert (by simp [Ne.symm (Nat.ne_of_lt hab),Nat.ne_of_lt hab,
        Nat.ne_of_lt (hab.trans hbc)]),
      Finset.sum_insert (by simp [Nat.ne_of_lt hbc]),Finset.sum_singleton] at hsum2
    omega
  have hp := hsum (fun j => 2^j)
  have hword : (∑ j ∈ rows,2^j) = configWord S.val := by
    rw [rowIDs_sum,configWord]
    exact exteriorPick_sum S (fun j => 2^j.val)
  have hfull : (∑ j ∈ Finset.range 10,(2:ℕ)^j)=1023 := by decide +kernel
  rw [hword,hfull,hui] at hp
  have hbound : 2^a+2^b+2^c ≤ 1023 := by
    have hh := Finset.sum_sdiff hlowsub (f:=fun j=>2^j)
    change (∑ j ∈ holes,2^j)+(∑ j ∈ low,2^j)=_ at hh
    rw [hset,Finset.sum_insert (by simp [Nat.ne_of_lt hab,Nat.ne_of_lt (hab.trans hbc)]),
      Finset.sum_insert (by simp [Nat.ne_of_lt hbc]),Finset.sum_singleton,hfull] at hh
    omega
  have hlev := hsum (level k)
  have horb := hsum orbit
  have hlevFull : (∑ j ∈ Finset.range 10,level k j)=6 := by
    rw [show (fun j : ℕ => level k j) = fun j => if j<4 then 0 else if j<10 then 1 else k from rfl]
    -- The range is finite and independent of k.
    have he : (∑ j ∈ Finset.range 10,(if j<4 then 0 else if j<10 then 1 else k)) =
        ∑ j ∈ Finset.range 10,(if j<4 then 0 else 1) := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [Finset.mem_range.mp hj]
    rw [he]
    decide +kernel
  have horbFull : (∑ j ∈ Finset.range 10,orbit j)=21 := by decide +kernel
  have hlevu : level k u=k := by unfold level; split_ifs <;> omega
  have horbu : orbit u=i := by unfold orbit; dsimp [i]; split_ifs <;> omega
  rw [rowIDs_sum,hlevFull,hlevu] at hlev
  rw [rowIDs_sum,horbFull,horbu] at horb
  change exteriorLevelSum S+level k a+level k b+level k c=6+k at hlev
  change exteriorOrbitSum S+orbit a+orbit b+orbit c=21+i at horb
  unfold ExteriorGrade at hg
  exact ⟨a,b,c,i,hab,hbc,hc,hi,by omega,by omega⟩

theorem sparseExteriorVector_singleWeight (k L : ℕ) (x : ExteriorHilbert k 1)
    (hg : ∀ S, x S ≠ 0 → ExteriorGrade S L) :
    SingleWeight k L (sparseExteriorVector k 1 x) := by
  intro r hn
  classical
  have he : ∃ S : ExteriorRows k 1, configWord S.val=r := by
    by_contra he
    exact hn (sparseExteriorVector_outside k 1 x r he)
  obtain ⟨S,rfl⟩ := he
  have hx : x S≠0 := by
    intro hz
    apply hn
    rw [sparseExteriorVector_at,hz,zero_div]
  exact configWord_singleWeight S (hg S hx)

end FQHEResearch.ChargedB09
