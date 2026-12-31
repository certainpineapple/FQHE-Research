import FQHEResearch.PairedH03Stationary

/-! For a displaced blue row, the two first-order summands have
identical difference products, with weights 1 and t/2−1. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

variable {z : Fin n → ℂ} {i j k : I}

omit [Fintype I] in
theorem omit_eq (x : I → ℂ[X]) (hj : j ∈ B) (hk : k ∈ B)
    (hne : j ≠ k) (he : x j = x k) (i : I) :
    rowProd x (B.erase j) i = rowProd x (B.erase k) i := by
  unfold rowProd
  rw [← mul_prod_erase _ _ (mem_erase.mpr ⟨hne.symm,hk⟩ : k ∈ B.erase j),
    ← mul_prod_erase (B.erase k) _ (mem_erase.mpr ⟨hne,hj⟩),he,erase_right_comm]

theorem Fits.moved_order (H : Fits u B K L) (hz : Function.Injective z)
    (hi : i ∈ moved u B) (hj : j ∈ univ.erase i) :
    Starts (if (u j).1 = (u i).1 then 1 else 2)
      (rowProd (shift z ∘ u) ((univ.erase i).erase j) i) := by
  have hiL := H.moved_center hi
  have hiK := H.sub hiL
  have hn := (mem_erase.mp hj).1
  have he (l) (hl : l ∈ (univ.erase i).erase j) : u i ≠ u l := by
    intro h
    have hb : l ∈ B := by
      by_contra h'
      have hd := H.red h'
      rw [← h,(mem_moved.mp hi).2] at hd
      contradiction
    exact (mem_erase.mp (mem_erase.mp hl).2).1 (H.blue_inj hb (mem_moved.mp hi).1 h.symm)
  have hr := row_starts hz u he
  split
  · rename_i h
    rw [H.same_count hiK hn.symm h,bit,if_pos hiL] at hr
    exact hr
  rename_i h
  have hs : j ∉ (packet (owner u) (u i).1).erase i := by simp [packet,owner,h]
  rw [near_erase,erase_eq_of_not_mem hs,card_erase_of_mem (by simp [packet,owner]),
    owner,H.toScene.size,bit,if_pos hiK,bit,if_pos hiL] at hr
  exact hr

theorem Fits.moved_row (H : Fits u B K L) (hz : Function.Injective z)
    {c : ℂ} (hc : 1+c ≠ 0) (hi : i ∈ moved u B) :
    FirstRow (C c) (shift z ∘ u) univ B (moved u B) i := by
  obtain ⟨j,hj,hju⟩ := H.red_exists (u i).1
  obtain ⟨k,hk,hku⟩ := H.blue_exists (H.sub (H.moved_center hi))
  have ht := (mem_moved.mp hi).2
  have hj' : j ∈ univ.erase i := by
    have h : j ≠ i := fun e => hj (e.symm ▸ (mem_moved.mp hi).1)
    simp [h]
  have hk' : k ∈ univ.erase i := by
    have h : k ≠ i := by
      intro he
      have hg : (u k).2 = false := congrArg Prod.snd hku
      rw [he,ht] at hg
      contradiction
    simp [h]
  have hn : j ≠ k := by rintro rfl; contradiction
  refine ⟨?_,j,hj',k,hk',by simp [hj],by simp [hku],hn,?_,?_⟩
  · intro l hl
    apply dvd_mul_of_dvd_right
    have h := (H.moved_order hz hi hl).dvd
    split_ifs at h
    · simpa using h
    exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h
  · have he := omit_eq (shift z ∘ u) hj' hk' hn (congrArg (shift z) (hju.trans hku.symm)) i
    rw [blueRow,blueRow,if_neg hj,if_pos hk,← he,← add_mul,show (1:ℂ[X])+C c = C (1+c) by simp]
    have hg := H.moved_order hz hi hj'
    rw [if_pos (congrArg Prod.fst hju)] at hg
    simpa using (starts_zero (F:=C (1+c)) (by simpa using hc)).mul hg
  intro l hl hlj hlk
  have h : (u l).1 ≠ (u i).1 := by
    intro he
    by_cases hb : l ∈ B
    · have hl' : (u l).2 = false := by
        by_contra! h'
        exact (mem_erase.mp hl).1 (H.blue_inj hb (mem_moved.mp hi).1
          (Prod.ext he (by simpa [ht] using h')))
      exact hlk (H.blue_inj hb hk ((show u l = ((u i).1,false) from Prod.ext he hl').trans hku.symm))
    exact hlj (H.red_inj hb hj (he.trans (congrArg Prod.fst hju).symm))
  exact dvd_mul_of_dvd_right (by simpa [h] using (H.moved_order hz hi hl).dvd) _

end FQHEResearch.PairedH03.Graph
