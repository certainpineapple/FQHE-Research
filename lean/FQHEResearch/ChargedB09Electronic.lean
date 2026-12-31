import FQHEResearch.ChargedB09Masks

/-! Exact electronic translation rows. Reuse the mod-199 minor
verification, now on the entire fermionic weight sector. -/

namespace FQHEResearch.ChargedB09.Electronic
open ChargedB06

def good (a : ℕ → ℕ) :=
  (List.range 7).all (fun i => a i < a (i+1)) && a 7 < 18

def label (a : ℕ → ℕ) := word ((List.range 8).map a)

def derivative (a : ℕ → ℕ) : ChargedB06.Row :=
  (List.range 8).filterMap fun i =>
    let j := a i
    if j+1 < (if i == 7 then 18 else a (i+1)) then
      some (label a + (1 <<< j),j+1)
    else none

def equation (tests : List ChargedB06.Row) (q : ℕ) : ChargedB06.Row :=
  if q < 1099511627776 then
    let a := atBits 5 q
    if good a then derivative a else []
  else tests[q-1099511627776]?.getD []

def columns (t : Table) (r : ChargedB06.Row) : ChargedB06.Row :=
  r.map fun p => (t.pos p.1,p.2)

def Supported (D : ℕ) (x : ℕ → ℂ) :=
  ∀ r, x r ≠ 0 → ∃ l : List ℕ, l.Pairwise (· > ·) ∧
    (∀ j ∈ l, j < 18) ∧ l.length = 8 ∧ l.sum = D ∧ word l = r

structure System where
  D : ℕ
  t : Table
  targets : ℕ → ℕ
  tests : List ChargedB06.Row
  triangular : ℕ → ChargedB06.Row
  earlier : ℕ → ChargedB06.Row

namespace System

variable (s : System)

def u (i : ℕ) := if i < s.t.size then pack unitWord (s.triangular i) else 0

def row (i : ℕ) := columns s.t (equation s.tests (s.targets i))

def verify := indexed fun i =>
  step s.t.size i (indexed s.u) (s.row i) (s.earlier i)

structure Valid : Prop where
  allMasks : seen s.t s.t.size = masks 18 8 s.D
  pivots : run s.verify 0 s.t.size = true

theorem row_action (r : ChargedB06.Row) (x : ℕ → ℂ)
    (h : ∀ k, x k ≠ 0 → s.t.pos k < s.t.size)
    (v : Fin s.t.size → ℂ) (hv : ∀ i, v i = x (s.t.key i.val)) :
    (∑ i : Fin s.t.size, (entry (columns s.t r) i.val : ℂ) * v i) = eval x r := by
  induction r with
  | nil => simp [columns,entry,pack,eval]
  | cons a r ih =>
    have he (i : ℕ) : entry (columns s.t (a::r)) i =
        a.2 * (if s.t.pos a.1 = i then 1 else 0) + entry (columns s.t r) i := rfl
    rw [eval]
    simp only [he,Nat.cast_add,add_mul,Finset.sum_add_distrib,ih]
    congr 1
    by_cases hi : s.t.pos a.1 < s.t.size
    · have hk : s.t.key (s.t.pos a.1) = a.1 := by
        unfold Table.pos at hi ⊢
        by_cases hh : s.t.key (s.t.addr a.1) = a.1 <;> simp [hh] at hi ⊢
      rw [Finset.sum_eq_single (⟨s.t.pos a.1,hi⟩ : Fin s.t.size)]
      · simp [hv,hk]
      · intro j _ hn
        simp [show s.t.pos a.1 ≠ j.val from fun e => hn (Fin.ext e.symm)]
      · simp
    · have hz : x a.1 = 0 := by by_contra hn; exact hi (h a.1 hn)
      rw [hz,mul_zero]
      apply Finset.sum_eq_zero
      intro j _
      simp [show s.t.pos a.1 ≠ j.val by omega]

theorem separates (h : s.Valid) {x : ℕ → ℂ} (hw : Supported s.D x)
    (he : ∀ q, eval x (equation s.tests q) = 0) : x = 0 := by
  have hh (r : ℕ) (hr : x r ≠ 0) : s.t.pos r < s.t.size ∧ s.t.key (s.t.pos r) = r := by
    obtain ⟨l,hl,hm,hn,hd,rfl⟩ := hw _ hr
    apply seen_sound
    rw [h.allMasks, ← hn, ← hd]
    exact contains _ l hl hm
  have hp := h.pivots
  simp only [verify,indexed_eq] at hp
  let v : Fin s.t.size → ℂ := fun i => x (s.t.key i.val)
  have hv := echelon (m := s.t.size) s.u s.row s.earlier
    (fun j hj => by simp [u, Nat.not_lt.mpr hj])
    (fun i hi => run_iff.mp hp i (Nat.zero_le _) (by simpa using hi)) v (fun i =>
      (s.row_action _ x (fun r hr => (hh r hr).1) v (fun _ => rfl)).trans (he _))
  funext r
  change x r = 0
  by_contra hn
  obtain ⟨hr,ht⟩ := hh r hn
  apply hn
  exact (congrArg x ht.symm).trans (congrFun hv ⟨s.t.pos r,hr⟩)

end System
end FQHEResearch.ChargedB09.Electronic
