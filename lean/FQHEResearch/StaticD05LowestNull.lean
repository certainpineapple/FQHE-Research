import FQHEResearch.StaticD05FirstFour
import FQHEResearch.StaticD05GaussianFive

namespace FQHEResearch.StaticD05
open StaticD03.Plane MvPolynomial
noncomputable section

variable {n p M : ℕ} {i j : Fin n} {x : P n}

theorem lowest_contact_zero_of_dvd (hne : i ≠ j)
    (hd : (X j - X i)^p ∣ x) :
    contact i j p (lowest x) = 0 := by
  have hm (s : Pattern n) : Matches i j p (lowest x) 0 s := by
    have hi : setPair i j s true false ≠ (fun _ => false) := by
      intro h
      simpa [setPair,hne] using congrFun h i
    have hj (a : Bool) : setPair i j s a true ≠ (fun _ => false) := by
      intro h
      simpa [setPair] using congrFun h j
    have h1 : lowest x (setPair i j s true false) = 0 := if_neg hi
    have h2 : lowest x (setPair i j s false true) = 0 := if_neg (hj false)
    have h3 : lowest x (setPair i j s true true) = 0 := if_neg (hj true)
    refine ⟨?_,?_,?_,?_⟩
    · simpa only [regular,h1,h2,h3,Pi.zero_apply,map_zero,sub_zero,add_zero]
        using (lowest_dvd hd (setPair i j s false false))
    · simp only [leftBar,h1,h3,Pi.zero_apply,map_zero,sub_zero]
      exact dvd_zero _
    · simp only [rightBar,h2,h3,Pi.zero_apply,map_zero,sub_zero]
      exact dvd_zero _
    · simp only [h3,Pi.zero_apply,sub_zero]
      exact dvd_zero _
  rw [contact_match hne (G := 0) (fun s _ _ => hm s),contact_zero]

namespace Sector

theorem restricted_nonneg (p : ℕ) (I : Labels n) (F : Wave n) :
    0 ≤ restricted p I F := by
  unfold restricted
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => ?_
  split_ifs
  · exact contact_nonneg (i:=i) (j:=j) (p:=p) F
  · exact le_rfl

theorem eliminated_zero_of_all_pairs (hx : Relative n M x)
    (hd : ∀ i j : Fin n, i < j → (X j - X i)^p ∣ x)
    (I : Labels n) : eliminated p M x I = 0 := by
  have hz : restricted p I (lowest x) = 0 := by
    unfold restricted
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    split_ifs with h
    · exact lowest_contact_zero_of_dvd h.ne (hd i j h)
    · rfl
  exact (StaticD03.minimum_eq (lowest_mem hx) (fun F _ =>
    hz.le.trans (restricted_nonneg p I F))).trans hz

theorem connected_zero_of_all_pairs (hx : Relative n M x)
    (hd : ∀ i j : Fin n, i < j → (X j - X i)^p ∣ x) :
    connected p M x = 0 := by
  simp only [connected,eliminated_zero_of_all_pairs hx hd,mul_zero,Finset.sum_const_zero]

end Sector
end
end FQHEResearch.StaticD05
