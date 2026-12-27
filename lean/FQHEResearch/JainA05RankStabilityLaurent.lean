import FQHEResearch.JainA05RankStabilityTruncate
import FQHEResearch.JainA05RankStabilityTensor

/-! Paper I, §11. Retain both Laurent families to index −c, while
keeping the original coefficient of the highest row during the
negative shifts. The clearing map is applied only afterwards. -/

open Matrix
namespace FQHEResearch.JainA05RankStability.Exterior

variable {n c : ℕ}

/-- A retained e-column moves up c slots. The d-family and the
last row move up 2c slots because the e-family has also grown. -/
def embed (n c : ℕ) : Fin (2*n) ↪ Fin (2*(n+c)) where
  toFun i := ⟨if i.val+1 < n then i.val+c else i.val+2*c, by split <;> omega⟩
  inj' := by
    intro i j h
    have hv := congrArg Fin.val h
    simp only at hv
    apply Fin.ext
    split_ifs at hv <;> omega

theorem embed_lt (n c : ℕ) : StrictMono (embed n c) := by
  intro i j hij
  change i.val < j.val at hij
  change (if i.val+1 < n then i.val+c else i.val+2*c) <
    (if j.val+1 < n then j.val+c else j.val+2*c)
  split_ifs <;> omega

private theorem embed_e (i : Fin (2*n)) :
    (embed n c i).val+1 < n+c ↔ i.val+1 < n := by
  simp only [embed, Function.Embedding.coeFn_mk]
  split <;> omega

private theorem embed_top (i : Fin (2*n)) :
    (embed n c i).val+1 = 2*(n+c) ↔ i.val+1 = 2*n := by
  simp only [embed, Function.Embedding.coeFn_mk]
  split <;> omega

theorem embed_weight (i : Fin (2*n)) :
    rowWeight (embed n c i) = rowWeight i + c := by
  simp only [rowWeight, embed, Function.Embedding.coeFn_mk]
  split_ifs <;> omega

theorem embed_mem {b : Fin (2*(n+c))}
    (he : b.val+1 < n+c → c < rowWeight b)
    (hd : ¬ b.val+1 < n+c → c ≤ rowWeight b) (hn : 0 < n) :
    b ∈ Set.range (embed n c) := by
  unfold rowWeight at he hd
  by_cases h : b.val+1 < n+c
  · specialize he h
    rw [if_pos h] at he
    refine ⟨⟨b.val-c, by omega⟩, Fin.ext ?_⟩
    simp only [embed, Function.Embedding.coeFn_mk]
    split <;> omega
  · specialize hd h
    rw [if_neg h] at hd
    refine ⟨⟨b.val-2*c, by omega⟩, Fin.ext ?_⟩
    simp only [embed, Function.Embedding.coeFn_mk]
    split <;> omega

noncomputable def laurentDown (n c p : ℕ) (j : ℕ+) :
    Matrix (Fin (2*(n+c))) (Fin (2*(n+c))) ℂ :=
  Matrix.of fun a b =>
    if rowWeight a + j.val = rowWeight b then
      if b.val+1 = 2*(n+c) then
        if a.val+1 < n+c then ((p*(2*n-1)+n : ℕ) : ℂ) else -1
      else if (a.val+1 < n+c ↔ b.val+1 < n+c) then 1 else 0
    else 0

theorem laurent_truncates (n c p : ℕ) (j : ℕ+) :
    Truncates (embed n c) (down n p j) (laurentDown n c p j) := by
  constructor
  · intro a b
    simp only [laurentDown, down, Matrix.of_apply, embed_e, embed_top, embed_weight,
      Nat.add_right_comm (rowWeight a) c, Nat.add_right_cancel_iff]
  · intro a b hb
    have hj : 0 < j.val := j.2
    have ha := a.isLt
    simp only [laurentDown, Matrix.of_apply, embed_weight]
    rw [if_neg (show rowWeight a + c + j.val ≠ rowWeight b by
      intro h
      exact hb (embed_mem (fun _ => by omega) (fun _ => by omega) (by omega)))]

theorem laurent_word (n c p : ℕ) (u : List ℕ+) (t s : Finset (Fin (2*n))) :
    word (laurentDown n c p) u (t.map (embed n c)) (s.map (embed n c)) =
      word (down n p) u t s :=
  (word_truncates (laurent_truncates n c p) (embed_lt n c) u).1 t s

end FQHEResearch.JainA05RankStability.Exterior
