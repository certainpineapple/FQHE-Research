import FQHEResearch.JainA05RankStabilityPaired

/-! Paper I, §11. Truncating negative indices after each lowering
step is exact on the retained exterior coordinates. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {K G J : Type*} [LinearOrder K] [LinearOrder G]

/-- The upper block is the specified matrix and omitted columns
have zero entries in retained rows. -/
def Truncates (f : K ↪ G) (A : Matrix K K ℂ) (B : Matrix G G ℂ) : Prop :=
  (∀ i j, B (f i) (f j) = A i j) ∧ (∀ i j, j ∉ Set.range f → B (f i) j = 0)

private theorem elementary_map {f : K ↪ G} (hf : StrictMono f) (i j : K) (t s : Finset K) :
    elementary (f i) (f j) (t.map f) (s.map f) = elementary i j t s := by
  simp only [elementary, Matrix.of_apply, Finset.mem_map', f.injective.eq_iff,
    ← Finset.map_erase, ← Finset.map_insert, Finset.map_inj, insertion_map hf]

private theorem retained_input {f : K ↪ G} {i j : G} {t : Finset K} {s : Finset G}
    (h : elementary i j (t.map f) s ≠ 0) :
    i ∈ Set.range f ∧ (j ∈ Set.range f → s ∈ Set.range (Finset.map f)) := by
  simp only [elementary, Matrix.of_apply] at h
  split at h
  · rename_i he
    obtain ⟨hj,hi,ht⟩ := he
    have hm : i ∈ t.map f := ht.symm ▸ Finset.mem_insert_self _ _
    obtain ⟨a,_,rfl⟩ := Finset.mem_map.mp hm
    have hn : f a ∉ s.erase j := by
      rcases hi with h | h
      · exact fun h' => h (Finset.mem_erase.mp h').2
      · exact h.symm ▸ Finset.not_mem_erase j s
    refine ⟨⟨a,rfl⟩, ?_⟩
    rintro ⟨b,rfl⟩
    exact ⟨insert b (t.erase a), by
      rw [Finset.map_insert, Finset.map_erase, ht, Finset.erase_insert hn, Finset.insert_erase hj]⟩
  · exact False.elim (h rfl)

variable [Fintype K] [Fintype G] {f : K ↪ G} {A : Matrix K K ℂ} {B : Matrix G G ℂ}

theorem Truncates.exterior (h : Truncates f A B) (hf : StrictMono f) :
    Truncates (Finset.mapEmbedding f).toEmbedding (rho A) (rho B) := by
  constructor
  · intro t s
    change rho B (t.map f) (s.map f) = rho A t s
    simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    symm
    refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
    · intro i hi
      refine Finset.sum_eq_zero fun j _ => ?_
      have he : elementary i j (t.map f) (s.map f) = 0 := by
        by_contra he
        exact hi (retained_input he).1
      rw [he, mul_zero]
    · intro i
      refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
      · intro j hj
        rw [h.2 i j hj, zero_mul]
      · intro j
        rw [h.1 i j, elementary_map hf]
  · intro t s hs
    change rho B (t.map f) s = 0
    simp only [rho, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases he : elementary i j (t.map f) s = 0
    · rw [he, mul_zero]
    obtain ⟨⟨a,rfl⟩,ha⟩ := retained_input he
    rw [h.2 a j (fun hj => hs (ha hj)), zero_mul]

omit [LinearOrder K] [LinearOrder G] in
theorem Truncates.mul {A' : Matrix K K ℂ} {B' : Matrix G G ℂ}
    (h : Truncates f A B) (h' : Truncates f A' B') : Truncates f (A * A') (B * B') := by
  constructor
  · intro i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective f f.injective _ _ ?_ ?_
    · intro u hu
      rw [h.2 _ _ hu, zero_mul]
    · intro u
      rw [h.1, h'.1]
  · intro i j hj
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u ∈ Set.range f
    · obtain ⟨a, rfl⟩ := hu
      rw [h'.2 a j hj, mul_zero]
    · rw [h.2 i u hu, zero_mul]

theorem word_truncates {S : J → Matrix K K ℂ} {T : J → Matrix G G ℂ}
    (h : ∀ j, Truncates f (S j) (T j)) (hf : StrictMono f) (u : List J) :
    Truncates (Finset.mapEmbedding f).toEmbedding (word S u) (word T u) := by
  induction u with
  | nil =>
    constructor
    · intro t s
      change (1 : Matrix (Finset G) (Finset G) ℂ) (t.map f) (s.map f) =
        (1 : Matrix (Finset K) (Finset K) ℂ) t s
      simp [Matrix.one_apply]
    · intro t s hs
      change (1 : Matrix (Finset G) (Finset G) ℂ) (t.map f) s = 0
      rw [Matrix.one_apply, if_neg (show t.map f ≠ s from fun he => hs ⟨t,he⟩)]
  | cons j u ih => exact ((h j).exterior hf).mul ih

end FQHEResearch.JainA05RankStability.Exterior
