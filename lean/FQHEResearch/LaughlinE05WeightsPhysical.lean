import FQHEResearch.LaughlinE05TripleRank

namespace FQHEResearch.LaughlinE05
open FQHEResearch.LaughlinE04 Finset
noncomputable section

def orbitalWeight (flux : ℕ) (e : Expo a) : ℝ :=
  ∏ i, Real.sqrt (flux.choose (e i))

theorem weight_inverse (hf : L ≤ flux) (e : Expo a) (he : Fits L e) :
    orbitalWeight flux e * normFactor flux e = 1 := by
  unfold orbitalWeight normFactor
  rw [← prod_mul_distrib]
  apply prod_eq_one
  intro i _
  apply mul_inv_cancel₀
  apply ne_of_gt
  apply Real.sqrt_pos.mpr
  exact_mod_cast Nat.choose_pos ((he i).trans hf)

theorem physical_coordinate (hf : L ≤ flux) (e : Expo a) (he : Fits L e) (x : State a L) :
    x.val (orbitalTest L e) = orbitalWeight flux e *
      (normFactor flux e * x.val (orbitalTest L e)) := by
  rw [← mul_assoc,weight_inverse hf e he,one_mul]

theorem physical_amplitudes (hf : L ≤ flux) (e : Occupation a L S) (x : State a L) :
    x.val (orbitalTest L e.val) = orbitalWeight flux e.val * amplitudes a L S flux x e :=
  physical_coordinate hf e.val e.property.2.1 x

end
end FQHEResearch.LaughlinE05
