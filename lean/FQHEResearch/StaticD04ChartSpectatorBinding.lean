import FQHEResearch.StaticD04ChartCenterSpectatorMoment

/-! Literal spectator occupation has zero exponents at both pair slots.
Its Fischer mass and Kronecker matching are the original labelled
chart spectator metric. -/
namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD04 MvPolynomial StaticD01
open StaticD03.Chart
noncomputable section
variable {s : ℕ}

def outsidePowers (i j : Fin s) (w : Word s) : StaticD04.Index s :=
  Finsupp.equivFunOnFinite.symm fun r=>if r=i ∨ r=j then 0 else (w r).2

def outsidePattern (i j : Fin s) (w : Word s) (b : Pattern s) : Prop :=
  ∀ r∈(Finset.univ.erase i).erase j,b r=(w r).1

instance (i j : Fin s) (w : Word s) (b : Pattern s) :
    Decidable (outsidePattern i j w b) := by
  unfold outsidePattern
  infer_instance

@[simp] theorem outside_powers_apply (i j : Fin s) (w : Word s) (r : Fin s) :
    outsidePowers i j w r=(if r=i ∨ r=j then 0 else (w r).2) := by
  simp [outsidePowers]

theorem spectator_eval {i j : Fin s} (hne : i≠j) (w : Word s)
    (b : Pattern s) (u : Sample s) :
    spectatorValue i j w b (gaussian i u) =
      if outsidePattern i j w b then
        Sector.evaluate u (MvPolynomial.monomial (outsidePowers i j w) 1) else 0 := by
  classical
  by_cases hb : outsidePattern i j w b
  · rw [if_pos hb]
    unfold spectatorValue
    rw [monomial_eq]
    simp only [map_mul,map_one,one_mul,Finsupp.prod,map_prod,map_pow]
    have hT (r : Fin s) :
        r∈(Finset.univ.erase i).erase j ↔ r≠i ∧ r≠j := by simp [and_comm]
    calc
      _ = ∏ r∈(Finset.univ.erase i).erase j,
          (Four.sample (u r))^(w r).2 := by
        refine Finset.prod_congr rfl fun r hr=>?_
        rw [if_pos (hb r hr)]
        simp [gaussian,(hT r).1 hr |>.1,Four.sample]
      _ = ∏ r∈(outsidePowers i j w).support,
          (Sector.evaluate u (X r))^(outsidePowers i j w r) := by
        symm
        have hs : (outsidePowers i j w).support ⊆ (Finset.univ.erase i).erase j := by
          intro r hr
          rw [hT]
          have hn := Finsupp.mem_support_iff.mp hr
          simp only [outside_powers_apply] at hn
          split_ifs at hn with h
          · contradiction
          · exact not_or.mp h
        rw [Finset.prod_subset hs]
        · refine Finset.prod_congr rfl fun r hr=>?_
          simp [outside_powers_apply,not_or.mpr ((hT r).mp hr),Sector.evaluate]
        · intro r _ hr
          rw [Finsupp.not_mem_support_iff.mp hr,pow_zero]
  · rw [if_neg hb]
    unfold outsidePattern at hb
    push_neg at hb
    obtain ⟨r,hr,he⟩:=hb
    exact Finset.prod_eq_zero hr (if_neg he)

theorem outside_mass (i j : Fin s) (w : Word s) :
    StaticD04.mass (outsidePowers i j w) =
       ∏ r,if r=i ∨ r=j then 1 else ((w r).2.factorial:ℝ) := by
  unfold StaticD04.mass
  refine Finset.prod_congr rfl fun r _=>?_
  simp only [outside_powers_apply]
  split_ifs <;> simp

theorem outside_match (i j : Fin s) (w v : Word s) :
    outsidePowers i j w=outsidePowers i j v ↔
      ∀ r∈(Finset.univ.erase i).erase j,(w r).2=(v r).2 := by
  constructor
  · intro h r hr
    have he := congrArg (fun m : StaticD04.Index s=>m r) h
    simpa [outside_powers_apply,(Finset.mem_erase.mp hr).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1] using he
  · intro h
    ext r
    simp only [outside_powers_apply]
    split_ifs with he
    · rfl
    · exact h r (by simp [(not_or.mp he).1,(not_or.mp he).2])

end
end FQHEResearch.StaticD05.ChartBinding
