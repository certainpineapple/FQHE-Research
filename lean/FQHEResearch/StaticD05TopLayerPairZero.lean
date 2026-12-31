import FQHEResearch.StaticD05ExactBarLayer

/-! The highest occupied cyclotron layer of an actual contact-null
wave satisfies the older exact polynomial PairZero condition.
No stronger contact constraints on lower layers are asserted. -/
namespace FQHEResearch.StaticD05
open StaticD03.Plane StaticD04 MvPolynomial JainDifferencePrime
noncomputable section

variable {n p m : ℕ} {i j : Fin (n+1)} {F : Wave (n+1)}

private theorem reset_restore (b : Pattern (n+1)) (c d : Bool)
    (hi : b i=c) (hj : b j=d) :
    setPair i j (setPair i j b false false) c d=b := by
  rw [setPair_reset_reset,← hi,← hj,setPair_restore]

theorem top_layer_pair_zero (hp : p=1 ∨ p=2) (hne : i≠j)
    (hs : Statistics (p-1) F) (hz : contact i j p F=0)
    (hhigh : ∀ b,m<bars b → F b=0) :
    PairZero (p-1) (exactBarLayer m F) i j := by
  intro b
  have hp1 : p-1+1=p := by omega
  by_cases hb : bars b=m
  · simp only [exactBarLayer,hb,if_true,bars_relabel_wave]
    let B := setPair i j b false false
    have Bi : B i=false := reset_pair_false_left hne b
    have Bj : B j=false := reset_pair_false_right i j b
    have hbars (c d : Bool) := bars_setPair_from_false hne B Bi Bj c d
    have hrec (c d : Bool) (hi : b i=c) (hj : b j=d) :
        setPair i j B c d=b := reset_restore b c d hi hj
    by_cases heq : b i=b j
    · rw [if_pos heq,hp1]
      apply (vanish_iff i j hne p _).mpr
      have hpar := hs i j hne b
      rw [swap_fixed heq] at hpar
      apply actual_hol_zero_dvd hp hne hpar
      cases hi : b i with
      | false =>
        have hj : b j=false := heq.symm.trans hi
        have h00 := hrec false false hi hj
        have hB := hbars false false
        rw [h00,hb] at hB
        simp at hB
        have h01 : F (setPair i j B false true)=0 := by
          apply hhigh
          rw [hbars false true]
          simp
          omega
        have h10 : F (setPair i j B true false)=0 := by
          apply hhigh
          rw [hbars true false]
          simp
          omega
        have h11 : F (setPair i j B true true)=0 := by
          apply hhigh
          rw [hbars true true]
          simp
          omega
        have H := zero_contact_ground_higher_zero hp hne hz B Bi Bj h01 h10 h11
        rwa [h00] at H
      | true =>
        have hj : b j=true := heq.symm.trans hi
        have H := zero_contact_double_hol hp hne hz B Bi Bj
        rwa [hrec true true hi hj] at H
    · rw [if_neg heq,hp1]
      have hpar := physical_mixed_sum_parity hs hne b
      have hol : pairCenterRead i j (pairJetDerive p i j
          (F b+F (b∘Equiv.swap i j)))=0 := by
        have H := zero_contact_mixed_hol hp hne hz B Bi Bj
        cases hi : b i with
        | false =>
          have hj : b j=true := by cases hj : b j <;> simp_all
          have h01 := hrec false true hi hj
          have h10 : setPair i j B true false=b∘Equiv.swap i j := by
            rw [← setPair_comp_swap hne B false true,h01]
          rwa [h01,h10] at H
        | true =>
          have hj : b j=false := by cases hj : b j <;> simp_all
          have h10 := hrec true false hi hj
          have h01 : setPair i j B false true=b∘Equiv.swap i j := by
            rw [← setPair_comp_swap hne B true false,h10]
          rw [h01,h10] at H
          rw [add_comm (F b) (F (b∘Equiv.swap i j))]
          exact H
      refine ⟨(vanish_iff i j hne p _).mpr (actual_hol_zero_dvd hp hne hpar hol),?_⟩
      rcases hp with rfl|rfl
      · intro k hk
        omega
      · have h11 : F (setPair i j B true true)=0 := by
          apply hhigh
          have hB : m=bars B+1 := by
            cases hi : b i with
            | false =>
              have hj : b j=true := by cases hj : b j <;> simp_all
              have H := hbars false true
              rw [hrec false true hi hj,hb] at H
              simpa using H
            | true =>
              have hj : b j=false := by cases hj : b j <;> simp_all
              have H := hbars true false
              rw [hrec true false hi hj,hb] at H
              simpa using H
          rw [hbars true true]
          simp
          omega
        have H := zero_contact_mixed_anti_higher_zero hne hz B Bi Bj h11
        have hd : centerHom i j (F b-F (b∘Equiv.swap i j))=0 := by
          cases hi : b i with
          | false =>
            have hj : b j=true := by cases hj : b j <;> simp_all
            have h01 := hrec false true hi hj
            have h10 : setPair i j B true false=b∘Equiv.swap i j := by
              rw [← setPair_comp_swap hne B false true,h01]
            rw [h01,h10] at H
            exact H
          | true =>
            have hj : b j=false := by cases hj : b j <;> simp_all
            have h10 := hrec true false hi hj
            have h01 : setPair i j B false true=b∘Equiv.swap i j := by
              rw [← setPair_comp_swap hne B true false,h10]
            rw [h01,h10] at H
            have H' : centerHom i j (F (b∘Equiv.swap i j)-F b)=0 := H
            rw [← neg_sub, map_neg,H',neg_zero]
        apply (vanish_iff i j hne 1 _).mpr
        simpa only [pow_one,difference] using (actual_center_zero_iff hne _).mp hd
  · simp only [exactBarLayer,hb,if_false,bars_relabel_wave,zero_add,sub_zero]
    split_ifs <;> simp [Vanish]

end
end FQHEResearch.StaticD05
