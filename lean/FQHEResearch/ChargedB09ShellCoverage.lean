import FQHEResearch.ChargedB09JointRange

namespace FQHEResearch.ChargedB09

def rowID (l i : ℕ) : ℕ := if l=0 then i else if l=1 then 4+i else 10+i

theorem rowID_spec {k l i : ℕ} (hk : 2 ≤ k)
    (hl : l=0 ∨ l=1 ∨ l=k) (hi : i < 4+2*l) :
    rowID l i < 14+2*k ∧ level k (rowID l i) = l ∧ orbit (rowID l i) = i := by
  rcases hl with rfl|rfl|rfl
  · have h4 : i<4 := by omega
    simp [rowID,level,orbit,h4] <;> omega
  · have h4 : ¬4+i<4 := by omega
    have h10 : 4+i<10 := by omega
    simp [rowID,level,orbit,h4,h10] <;> omega
  · have h0 : l≠0 := by omega
    have h1 : l≠1 := by omega
    have h4 : ¬10+i<4 := by omega
    have h10 : ¬10+i<10 := by omega
    simp [rowID,level,orbit,h0,h1,h4,h10] <;> omega

def inputHighCount (L : Fin 8 → ℕ) : ℕ :=
  (Finset.univ.filter fun i => 1 < L i).card

/-- Original tuple of pure shell rows is either zero (a repeated row)
or one actual sorted exterior determinant, up to its nonzero sign. -/
theorem shellTuple_sector_range (k : ℕ) (hk : 2 ≤ k) (L I : Fin 8 → ℕ)
    (hl : ∀ i, L i=0 ∨ L i=1 ∨ L i=k) (hi : ∀ i, I i < 4+2*L i) :
    Promotion.slater (q:=7) (m:=3) 2 (fun i => (orbital (L i) (I i)).op) ∈
      LinearMap.range (exteriorSynthesis k (inputHighCount L)) := by
  classical
  let r : Fin 8 → ShellRow k := fun i => ⟨rowID (L i) (I i),(rowID_spec hk (hl i) (hi i)).1⟩
  have hlevel (i : Fin 8) : level k (r i).val = L i := (rowID_spec hk (hl i) (hi i)).2.1
  have horbit (i : Fin 8) : orbit (r i).val = I i := (rowID_spec hk (hl i) (hi i)).2.2
  have hhigh (i : Fin 8) : 10 ≤ (r i).val ↔ 1 < L i := by
    rw [← hlevel i]
    unfold level
    split_ifs <;> omega
  by_cases hr : Function.Injective r
  · let rows := Finset.univ.image r
    have hcard : rows.card=8 := by
      rw [Finset.card_image_of_injective _ hr]
      simp
    have hfilter : highRows rows = (Finset.univ.filter fun i => 1<L i).image r := by
      ext a
      simp only [highRows,rows,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,hi⟩,ha⟩
        exact ⟨i,(hhigh i).mp (hi.symm ▸ ha),hi⟩
      · rintro ⟨i,hi,hi'⟩
        exact ⟨⟨i,hi'⟩,hi' ▸ (hhigh i).mpr hi⟩
    have hhc : (highRows rows).card = inputHighCount L := by
      rw [hfilter,Finset.card_image_of_injective _ hr]
      rfl
    let S : ExteriorRows k (inputHighCount L) := ⟨rows,hcard,hhc⟩
    have hmem (i : Fin 8) : r i ∈ Set.range (exteriorPick S) := by
      rw [exteriorPick_range]
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    let g : Fin 8 → Fin 8 := fun i => Classical.choose (hmem i)
    have hg (i : Fin 8) : exteriorPick S (g i) = r i := Classical.choose_spec (hmem i)
    have hginj : Function.Injective g := by
      intro i j h
      apply hr
      rw [← hg i,← hg j,h]
    let σ : Equiv.Perm (Fin 8) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
    have he : (fun i => (orbital (L i) (I i)).op) = exteriorRowOp S ∘ σ := by
      funext i
      change (orbital (L i) (I i)).op =
        (orbital (level k (exteriorPick S (g i)).val) (orbit (exteriorPick S (g i)).val)).op
      rw [hg,hlevel,horbit]
    rw [he,physicalSlater_row_perm]
    apply Submodule.smul_mem
    rw [exteriorSynthesis_range]
    exact Submodule.subset_span ⟨S,rfl⟩
  · unfold Function.Injective at hr
    push_neg at hr
    obtain ⟨i,j,hijEq,hijNe⟩ := hr
    have he : (orbital (L i) (I i)).op = (orbital (L j) (I j)).op := by
      rw [← hlevel i,← horbit i,← hlevel j,← horbit j,hijEq]
    rw [physicalSlater_duplicate_zero _ hijNe he]
    exact Submodule.zero_mem _

/-- Exactly the ordinary sector and the single higher-shell sectors
through the named cutoff. Ordinary rows use k=2 merely as the unused
higher-shell label; h=0 prohibits any higher row. -/
abbrev OneTag (d : ℕ) :=
  {p : Fin 15 × Fin 2 // (p.1.val=2 ∧ p.2.val=0) ∨
    (2 ≤ p.1.val ∧ p.1.val ≤ d ∧ p.2.val=1)}

def oneK {d : ℕ} (p : OneTag d) : ℕ := p.val.1.val
def oneH {d : ℕ} (p : OneTag d) : ℕ := p.val.2.val

abbrev TwoTag := Fin 3
def twoK (_ : TwoTag) : ℕ := 2
def twoH (i : TwoTag) : ℕ := i.val

/-- Pure shell tuple with at most one high row has one unique higher
shell (or none). This is not an assertion about HW lifts of its image. -/
theorem one_high_shell (d : ℕ) (hd : 2 ≤ d) (hD : d ≤ 14)
    (L : Fin 8 → ℕ) (S : Finset (Fin 8)) (hS : S.card ≤ 1)
    (hL : ∀ i, L i ≤ if i ∈ S then d else 1) :
    ∃ p : OneTag d, oneH p = inputHighCount L ∧
      ∀ i, L i=0 ∨ L i=1 ∨ L i=oneK p := by
  classical
  let A := Finset.univ.filter (fun i : Fin 8 => 1<L i)
  have hsub : A ⊆ S := by
    intro i hi
    have hh := (Finset.mem_filter.mp hi).2
    by_contra hn
    have hb := hL i
    rw [if_neg hn] at hb
    omega
  have hc : A.card ≤ 1 := (Finset.card_le_card hsub).trans hS
  by_cases h0 : A.card=0
  · let p : OneTag d := ⟨(⟨2,by decide⟩,⟨0,by decide⟩),Or.inl ⟨rfl,rfl⟩⟩
    refine ⟨p,h0.symm,?_⟩
    intro i
    have hno : i ∉ A := by
      intro hi
      have hp := Finset.card_pos.mpr ⟨i,hi⟩
      omega
    have hle : L i ≤ 1 := by
      by_contra! hh
      exact hno (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
    omega
  · have h1 : A.card=1 := by omega
    obtain ⟨i,hA⟩ := Finset.card_eq_one.mp h1
    have hi : i∈A := by rw [hA]; simp
    have hi' : 1<L i := (Finset.mem_filter.mp hi).2
    have hdi : L i≤d := by
      have hh := hL i
      rw [if_pos (hsub hi)] at hh
      exact hh
    let p : OneTag d := ⟨(⟨L i,by omega⟩,⟨1,by decide⟩),Or.inr ⟨by change 2≤L i; omega,hdi,rfl⟩⟩
    refine ⟨p,h1.symm,?_⟩
    intro j
    by_cases hj : 1<L j
    · have hjA : j∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
      have hij : j=i := by rw [hA] at hjA; exact Finset.mem_singleton.mp hjA
      subst j
      exact Or.inr (Or.inr rfl)
    · omega

end FQHEResearch.ChargedB09
