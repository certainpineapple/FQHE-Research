import FQHEResearch.StaticD05FiveLiftOrbit
import FQHEResearch.StaticD05FiveMissingTriple

/-! A fixed, separation-vacuum local lift when only two disjoint
internal pairs of the 3+2 partition are required. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial
noncomputable section

variable {s : ℕ}

private theorem lower_difference_zero {i j : Fin s} {v : Axis s}
    (hv : v i=v j) : lower v (X j-X i) = 0 := by
  simp [lower_apply,pderiv_X,Pi.single_apply,map_sub,mul_sub,Finset.sum_sub_distrib,hv]

theorem boost_vacuum {i j : Fin s} {v : Axis s} (hv : v i=v j)
    (l : ℕ) (F : Wave s) (hF : ∀ b, lower v (F b)=0) (b : Pattern s) :
    lower v (boost i j l F b)=0 := by
  rw [boost,lower_mul,hF,mul_zero,add_zero]
  have hOne : lower v (1 : P s)=0 := by simp [lower_apply]
  have ht : lower v (tilt i j l (b i) (b j))=0 := by
    cases h₁ : b i <;> cases h₂ : b j <;>
      simp [tilt,h₁,h₂,C_mul',map_neg,map_smul,lower_difference_zero hv,hOne]
  rw [ht,zero_mul]

theorem five_local_input_vacuum (A : Finset (Fin 5)) (l : ℕ) :
    lower (fiveAxis A) (fiveLocalInput A l)=0 := by
  simp only [fiveLocalInput,fiveSignedBase,C_mul',map_smul,five_packet_base_vacuum,smul_zero]

private theorem five_local_input_dvd {A : Finset (Fin 5)} {e : Fin 5 × Fin 5}
    (he : e∈fiveInternal A) (l : ℕ) :
    (X e.2-X e.1 : P 5)^l ∣ fiveLocalInput A l := by
  unfold fiveLocalInput fiveSignedBase
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (five_packet_base_dvd he l) _) _

theorem fixed_double_boost {M l : ℕ} {x : P s} {i j k m : Fin s} {v : Axis s}
    (hx : Relative s M x) (hV : lower v x=0)
    (hij : i≠j) (hkm : k≠m) (ha : Apart i j k m)
    (hvij : v i=v j) (hvkm : v k=v m)
    (h₁ : (X j-X i)^l ∣ x) (h₂ : (X m-X k)^l ∣ x) :
    ∃ G∈Lifts M x, (∀ b, lower v (G b)=0) ∧
      contact i j (l+1) G=0 ∧ contact k m (l+1) G=0 := by
  let G := boost i j l (boost k m l (lowest x))
  have hlow (b : Pattern s) : lower v (lowest x b)=0 := by
    unfold lowest
    split_ifs
    · exact hV
    · simp
  refine ⟨G,boost_lifts hij l (boost_lifts hkm l (lowest_mem hx)),?_,?_,?_⟩
  · exact fun b => boost_vacuum hvij l _ (boost_vacuum hvkm l _ hlow) b
  · exact boost_zero hij (boost_dvd (lowest_dvd h₁) k m l)
  · dsimp [G]
    rw [boost_commute ha]
    exact boost_zero hkm (boost_dvd (lowest_dvd h₂) i j l)

theorem five_fixed_internal_pairs_zero {A : Finset (Fin 5)} (hA : A.card=3)
    {i j k m : Fin 5} (hij : i<j) (hkm : k<m)
    (hi : i∈A) (hj : j∈A) (hk : k∉A) (hm : m∉A) (l : ℕ) :
    ∃ G∈Lifts (4*l) (fiveLocalInput A l),
      (∀ b, lower (fiveAxis A) (G b)=0) ∧
      contact i j (l+1) G=0 ∧ contact k m (l+1) G=0 := by
  have ha : Apart i j k m :=
    ⟨fun h => hk (h ▸ hi),fun h => hm (h ▸ hi),
      fun h => hk (h ▸ hj),fun h => hm (h ▸ hj)⟩
  have h₁ : (i,j)∈fiveInternal A := by simp [fiveInternal,hij,hi,hj]
  have h₂ : (k,m)∈fiveInternal A := by simp [fiveInternal,hkm,hk,hm]
  apply fixed_double_boost (five_local_input_relative hA l) (five_local_input_vacuum A l)
    hij.ne hkm.ne ha
  · simp [fiveAxis,rawFiveAxis,hi,hj]
  · simp [fiveAxis,rawFiveAxis,hk,hm]
  · exact five_local_input_dvd h₁ l
  · exact five_local_input_dvd h₂ l

end
end FQHEResearch.StaticD05
