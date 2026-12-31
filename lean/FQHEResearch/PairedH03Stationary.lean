import FQHEResearch.PairedH03Geometry

/-! Exact orders for the stationary rows. A compulsory blue row
contributes one zero exactly when its center has a displaced partner. -/

open Finset Polynomial
noncomputable section
namespace FQHEResearch.PairedH03.Graph

variable {I : Type} [DecidableEq I] [Fintype I] {n : ℕ}
  {u : I → Fin n × Bool} {B : Finset I} {K L : Finset (Fin n)}

variable {z : Fin n → ℂ} {i j : I}

theorem near_erase (u : I → Fin n × Bool) (i j : I) :
    (((univ.erase i).erase j).filter fun l => (u i).1 = (u l).1) =
      ((packet (owner u) (u i).1).erase i).erase j := by
  ext l
  simp [packet,owner,eq_comm,and_assoc]

theorem Fits.same_count (H : Fits u B K L) (hi : (u i).1 ∈ K) (hne : i ≠ j)
    (hj : (u j).1 = (u i).1) :
    ((((univ.erase i).erase j).filter fun l => (u i).1 = (u l).1)).card = bit L (u i).1 := by
  have h : j ∈ (packet (owner u) (u i).1).erase i := by simp [packet,owner,hj,hne.symm]
  have g : i ∈ packet (owner u) (u i).1 := by simp [packet,owner]
  rw [near_erase,card_erase_of_mem h,card_erase_of_mem g,owner,H.toScene.size,bit,if_pos hi]
  omega

theorem Fits.red_starts (H : Fits u B K L) (hz : Function.Injective z) :
    Starts 0 (Graph.red (shift z ∘ u) (univ \ B)) := by
  have he (i) (hi : i ∈ univ \ B) : Starts 0 (rowProd (shift z ∘ u) ((univ \ B).erase i) i) := by
    have h (j) (hj : j ∈ (univ \ B).erase i) : Starts 0 (shift z (u i)-shift z (u j)) :=
      shift_distinct hz (fun g => (mem_erase.mp hj).1 (H.red_inj (mem_sdiff.mp hi).2
        (mem_sdiff.mp (mem_erase.mp hj).2).2 g).symm)
    simpa only [sum_const_zero,Function.comp_apply,rowProd] using prod_starts
      (fun j => shift z (u i)-shift z (u j)) (fun _ => 0) h
  simpa only [sum_const_zero,Graph.red] using prod_starts _ (fun _ => 0) he

theorem Fits.anchor_row (H : Fits u B K L) (hz : Function.Injective z) (h : ℂ[X])
    (hi : i ∈ ground u B) (hj : j ∉ B) (he : u j = u i) :
    Starts (bit L (u i).1) (blueRow h (shift z ∘ u) univ B i j) := by
  have hb := (mem_ground.mp hi).1
  have hne : i ≠ j := by rintro rfl; contradiction
  rw [blueRow,if_neg hj,one_mul,← H.same_count (H.ground_center hi) hne (congrArg Prod.fst he)]
  apply row_starts hz
  intro l hl h'
  obtain ⟨hlj,hl⟩ := mem_erase.mp hl
  by_cases hg : l ∈ B
  · exact (mem_erase.mp hl).1 (H.blue_inj hg hb h'.symm)
  exact hlj (H.red_inj hg hj (congrArg Prod.fst (h'.symm.trans he.symm)))

theorem Fits.order_sum (H : Fits u B K L) :
    ∑ i ∈ ground u B, bit L (u i).1 = L.card := by
  have he (a) : (ground u B).filter (fun i => (u i).1 = a) = slots u a false ∩ B := by
    ext i
    simp [Prod.ext_iff,and_comm,and_left_comm,and_assoc]
  rw [← sum_fiberwise_of_maps_to' (g:=fun i => (u i).1)
    (show ∀ i ∈ ground u B, (u i).1 ∈ K from fun _ => H.ground_center) (bit L)]
  simp only [he,sum_const,smul_eq_mul,H.blueBase]
  have hw : K.filter (fun i => i ∈ L) = L := by
    ext i
    rw [mem_filter]; exact ⟨And.right,fun h => ⟨H.sub h,h⟩⟩
  calc
    _ = ∑ i ∈ K, bit L i := sum_congr rfl fun i hi => by rw [bit,if_pos hi,one_mul]
    _ = _ := by simp only [bit,← sum_filter,hw,sum_const,smul_eq_mul,mul_one]

end FQHEResearch.PairedH03.Graph
