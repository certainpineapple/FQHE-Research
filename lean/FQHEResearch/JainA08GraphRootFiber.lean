import FQHEResearch.JainA08GraphRootFlip

/-! Equal collapsed exponents force each merged pair to carry its two
root powers, in either order. The proof uses the lower bound on the
prefix together with either member of the next pair. -/

namespace FQHEResearch.JainA08Graph
open FQHEResearch.JainA08Squeeze
open FQHEResearch.JainA08Root
open FQHEResearch.JainA08RootLabel
open FQHEResearch.JainA08Support
open FQHEResearch.JainA08Occupation

variable {r m n p : ℕ} {d : Fin m →₀ ℕ}

theorem minimum_next (h : m = 2*n) (hd : Allowed p (indexedRoot h p) d)
    (i j : Fin m) (hij : i ≤ j)
    (he : prefixSum d i.val = prefixSum (rootLabel h p) i.val) :
    rootLabel h p i ≤ d j := by
  have hn : j ∉ Finset.Iio i := by simpa using hij
  have H := allowed_subset hd (insert j (Finset.Iio i))
  rw [Finset.card_insert_of_not_mem hn,Fin.card_Iio, Finset.sum_insert hn,
    ← prefixSum_eq_Iio, he, prefix_next _ _ i.isLt] at H
  change prefixSum (rootLabel h p) i.val + rootLabel h p i ≤ _ at H
  omega

theorem allowed_cap (h : m = 2*n) (hn : 2 ≤ n) (hp : 1 ≤ p)
    (hd : Allowed p (indexedRoot h p) d) (i : Fin m) : d i ≤ JainA08Root.flux n p := by
  obtain ⟨σ,_,ht⟩ := hd
  obtain ⟨j,rfl⟩ := σ.surjective i
  exact ht.flux_bound (fun i => root_le_flux hn hp (Fin.cast h i)) j

variable {h : m = 2*(r+3)}

private theorem middle_minimum (hd : Allowed 1 (indexedRoot h 1) d)
    (he : Finsupp.mapDomain (cluster h) d = packed r) (j : Fin r) :
    4+3*j.val ≤ d (position h (coreA (regular j))) ∧
    4+3*j.val ≤ d (position h (coreB (regular j))) := by
  have hp := congrArg (fun e : Site r →₀ ℕ => prefixSum e (2+j.val))
    (he.trans (pack_root h).symm)
  dsimp only at hp
  rw [pack_prefix _ _ j.isLt.le,pack_prefix _ _ j.isLt.le] at hp
  let i := position h (coreA (regular j))
  let k := position h (coreB (regular j))
  have hik : i ≤ k := by simp [i,k,position,Fin.le_def,coreA,coreB,regular]
  have ha := minimum_next h hd i i le_rfl hp
  have hb := minimum_next h hd i k hik hp
  unfold i at ha hb
  rw [root_position] at ha hb
  exact ⟨ha,hb⟩

theorem shuffled_of_allowed (hd : Allowed 1 (indexedRoot h 1) d)
    (he : Finsupp.mapDomain (cluster h) d = packed r) :
    ∃ b : Fin r → Bool, shuffled h b = d := by
  obtain ⟨ha,hb,hc,ht,hu⟩ := pack_read h d
  rw [he] at ha hb hc ht hu
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := packed_spec (r := r)
  have cap (i : Fin m) : d i ≤ 3*r+6 := by
    have H := allowed_cap h (by omega) le_rfl hd i
    unfold JainA08Root.flux at H
    omega
  let b (j : Fin r) := decide (d (position h (coreA (regular j))) ≠ 4+3*j.val)
  refine ⟨b, ?_⟩
  ext i
  obtain ⟨v,rfl⟩ := (seats h).surjective i
  change shuffled h b (position h v) = d (position h v)
  rw [shuffled_pos]
  have midpair (j : Fin r) :
      (if b j then 5+3*j.val else 4+3*j.val) = d (position h (coreA (regular j))) ∧
      (if b j then 4+3*j.val else 5+3*j.val) = d (position h (coreB (regular j))) := by
    obtain ⟨hl,hr⟩ := middle_minimum hd he j
    have H := (hc j).symm.trans (h₃ j)
    simp only [b,decide_eq_true_eq]
    split_ifs <;> omega
  have c₁ := cap (position h (coreA (small 0)))
  have c₂ := cap (position h (coreB (small 0)))
  rcases v with ((⟨⟩ | i | j) | k) | ((⟨⟩ | i | j) | k)
  · change 0 = d (position h (coreA big)); omega
  · rw [Subsingleton.elim i 0]
    change 3*r+6 = d (position h (coreA (small 0))); omega
  · cases he' : b j <;> simpa [exchange,middleBits,coreA,regular,coreB,he',occupation]
      using (midpair j).1
  · rw [Subsingleton.elim k 0]; exact h₄.symm.trans ht
  · change 0 = d (position h (coreB big)); omega
  · rw [Subsingleton.elim i 0]
    change 3*r+6 = d (position h (coreB (small 0))); omega
  · cases he' : b j <;> simpa [exchange,middleBits,coreA,regular,coreB,he',occupation]
      using (midpair j).2
  · rw [Subsingleton.elim k 0]; exact h₂.symm.trans hb

end FQHEResearch.JainA08Graph
