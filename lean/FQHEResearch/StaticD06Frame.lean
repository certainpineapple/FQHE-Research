import FQHEResearch.StaticD06Bands

/-! The 24 oriented pair frames. The first column is twice the
inter-pair oscillator. Each other column is √2 times its pair oscillator. -/

namespace FQHEResearch.StaticD06

abbrev Frame := I × Bool × Bool × Bool

def canonical : I → Fin 4 → Fin 4 :=
  ![![0,1,2,3],![0,2,1,3],![0,3,1,2]]

noncomputable def labels (f : Frame) : Fin 4 → Fin 4 :=
  let r := canonical f.1
  let a : Fin 4 := if f.2.1 then 2 else 0
  let b : Fin 4 := if f.2.1 then 0 else 2
  ![r (if f.2.2.1 then a+1 else a),r (if f.2.2.1 then a else a+1),
    r (if f.2.2.2 then b+1 else b),r (if f.2.2.2 then b else b+1)]

def flag (b : Bool) : ℕ := if b then 1 else 0

def inversions (r : Fin 4 → Fin 4) : ℕ :=
  flag (r 0 > r 1) + flag (r 0 > r 2) + flag (r 0 > r 3) +
  flag (r 1 > r 2) + flag (r 1 > r 3) + flag (r 2 > r 3)

set_option maxRecDepth 2048

theorem frame_parity : ∀ f, inversions (labels f) % 2 =
    (flag (f.1 = 1) + flag f.2.2.1 + flag f.2.2.2) % 2 := by decide +kernel

theorem frame_injective : ∀ f i j, labels f i = labels f j → i = j := by decide +kernel

theorem frames_cover (r : Fin 4 → Fin 4) (hr : Function.Injective r) :
    ∃ f, labels f = r := by
  have hc : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ f, labels f 0 = a ∧ labels f 1 = b ∧ labels f 2 = c ∧ labels f 3 = d := by
    decide +kernel
  obtain ⟨f,h₀,h₁,h₂,h₃⟩ := hc (r 0) (r 1) (r 2) (r 3) (hr.ne (by decide))
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    (hr.ne (by decide)) (hr.ne (by decide))
  refine ⟨f,?_⟩
  funext i
  fin_cases i <;> assumption

noncomputable def direction (f : Frame) (l : I) (i : Fin 4) : ℤ :=
  let r := labels f
  let d : Fin 4 → ℤ := fun a => if i = r a then 1 else 0
  ![d 0 + d 1 - d 2 - d 3,d 1 - d 0,d 3 - d 2] l

def base (t : I) : Frame := (t,false,false,false)

theorem frame_orthogonal : ∀ f l m, StaticD03.TK.isum (fun i =>
    direction f l i * direction f m i) =
    if l = m then (if l = 0 then 4 else 2) else 0 := by decide +kernel

theorem cuts_orthogonal : ∀ t u, t ≠ u → StaticD03.TK.isum (fun i =>
    direction (base t) 0 i * direction (base u) 0 i) = 0 := by decide +kernel

def source (f : Frame) (l : I) : I :=
  if l = 0 then 0 else if f.2.1 then (if l = 1 then 2 else 1) else l

def reversed (f : Frame) : I → Bool := ![f.2.1,f.2.2.1,f.2.2.2]

theorem frame_change : ∀ f l i, direction f l i =
    (if reversed f l then -1 else 1) * direction (base f.1) (source f l) i := by
  decide +kernel

end FQHEResearch.StaticD06
