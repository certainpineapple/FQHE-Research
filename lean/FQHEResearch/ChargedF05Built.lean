import FQHEResearch.ChargedF05Ladder

/-! Linear closure and multiplication by augmented symmetric powers. -/

open MvPolynomial
noncomputable section
namespace FQHEResearch.OrbitalWindow.Mark

variable {n k j p : ℕ}
variable {T S : Chart k j → V n}

theorem Built.add (h : Built p T) (g : Built p S) : Built p (fun q => T q + S q) := by
  obtain ⟨t,ht⟩ := h
  obtain ⟨s,hs⟩ := g
  exact ⟨.add t s,fun q => by rw [run,ht,hs,mul_add]⟩

theorem Built.scale (a : ℂ) (h : Built p T) : Built p (fun q => C a * T q) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨.scale a t,fun q => by rw [run,ht,mul_left_comm]⟩

theorem Built.sub (h : Built p T) (g : Built p S) : Built p (fun q => T q - S q) := by
  simpa only [map_neg,map_one,neg_one_mul,sub_eq_add_neg] using h.add (g.scale (-1))

theorem Built.sum {I : Type*} (s : Finset I) (T : I → Chart k j → V n)
    (h : ∀ i ∈ s, Built p (T i)) : Built p (fun q => ∑ i ∈ s, T i q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.scale 0 (.row 1 1),fun q => by simp [run]⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun l hl => h l (by simp [hl]))

def attach (F : Symbol k) : Program k → Program k
  | .row U V => .row U (V*F)
  | .add t s => .add (attach F t) (attach F s)
  | .scale a t => .scale a (attach F t)

theorem attach_run (F : Symbol k) (q : Chart k j) (t : Program k) :
    run p n (attach F t) q = run p n t q * realize q n F := by
  induction t with
  | row U V => rw [attach,run,run,atom,atom,map_mul,mul_assoc]
  | add t s h g => rw [attach,run,run,h,g,add_mul]
  | scale a t h => rw [attach,run,run,h,mul_assoc]

theorem Built.times (h : Built p T) (F : Symbol k) :
    Built p (fun q => T q * realize q n F) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨attach F t,fun q => by rw [attach_run,ht,mul_assoc]⟩

def Free (p : ℕ) (T : Chart k j → V n) :=
  Built p (fun q => wall n q * T q)

theorem Free.add (h : Free p T) (g : Free p S) : Free p (fun q => T q + S q) := by
  unfold Free at *
  simp only [mul_add]
  exact h.add g

theorem Free.scale (h : Free p T) (a : ℂ) : Free p (fun q => a • T q) := by
  unfold Free at *
  simp only [smul_eq_C_mul,mul_left_comm _ (C a)]
  exact h.scale a

end FQHEResearch.OrbitalWindow.Mark
