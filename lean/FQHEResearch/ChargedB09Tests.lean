import FQHEResearch.ChargedB09Electronic
import FQHEResearch.ChargedB09L1
import FQHEResearch.ChargedB09L2
import FQHEResearch.ChargedB09Test

/-! The electronic minor uses nonnegative rows. In the six-body test
we may omit the negative term because it is a separately tested
coordinate. This is used only to separate the common kernel. -/

namespace FQHEResearch.ChargedB09.Electronic

def positive (obs : Obs) : ChargedB06.Row :=
  obs.filterMap fun t =>
    if 0 < t.1 then some (word (electronic t.2),t.1.toNat) else none

def tests (t : List Obs) (p : List Probe) : List ChargedB06.Row :=
  (t ++ p.map one).map positive

def t0 := tests (contacts.map one) probes
def t1 := tests L1.T L1.P
def t2 := tests L2.T L2.P

def raw (x : ℕ → ℂ) (g : Obs) :=
  (g.map (fun a => (a.1 : ℂ) * x (word (electronic a.2)))).sum

theorem coordinate (x : ℕ → ℂ) (p : Probe) :
    ChargedB06.eval x (positive (one p)) = raw x (one p) := by
  simp [positive,one,raw,ChargedB06.eval]

theorem six (x : ℕ → ℂ) (p q r : Probe) (hr : x (word (electronic r)) = 0) :
    ChargedB06.eval x (positive [(49,p),(283,q),(-20,r)]) =
      raw x [(49,p),(283,q),(-20,r)] := by
  change (49 : ℕ) * x (word (electronic p)) + ((283 : ℕ) * x (word (electronic q)) + 0) = _
  norm_num [raw,hr]

theorem redundant {t : List Obs} {p : List Probe} {x : ℕ → ℂ}
    (h : ∀ g ∈ t, (∃ a, g = one a) ∨
      ∃ a b c, c ∈ p ∧ g = [(49,a),(283,b),(-20,c)])
    (ht : ∀ g ∈ t, raw x g = 0) (hp : ∀ a ∈ p, x (word (electronic a)) = 0)
    (r : ChargedB06.Row) (hr : r ∈ tests t p) : ChargedB06.eval x r = 0 := by
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp hg with h'|h'
  · rw [← ht g h']
    rcases h g h' with ⟨a,rfl⟩|⟨a,b,c,hc,rfl⟩
    · exact coordinate x a
    · exact six x a b c (hp c hc)
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h'
    rw [coordinate]
    simp [one,raw,hp a ha]

end FQHEResearch.ChargedB09.Electronic
