import FQHEResearch.ChargedB09Singlet

/-! Contact and distinguishing coordinates at spin zero. A probe stores
the first four exponents in reverse order for the Laplace recursion. -/

namespace FQHEResearch.ChargedB09

def t0 : Probe := ([8,2,1,0],[9,15,16,17])
def t1 : Probe := ([7,2,1,0],[10,15,16,17])
def t2 : Probe := ([6,2,1,0],[11,15,16,17])
def t3 : Probe := ([5,2,1,0],[12,15,16,17])
def t4 : Probe := ([4,2,1,0],[13,15,16,17])
def t5 : Probe := ([9,2,1,0],[10,13,16,17])
def t6 : Probe := ([8,2,1,0],[11,13,16,17])
def t7 : Probe := ([5,4,1,0],[12,13,16,17])

def contacts := [t0,t1,t2,t3,t4,t5,t6,t7]
def probes := [p0,p1,p2,p3]
def electronic (p : Probe) := p.1.reverse ++ p.2

theorem valid_singlet_probes :
    ∀ p ∈ contacts ++ probes, p.1.length = 4 ∧ p.2.length = 4 ∧
      (List.zip (electronic p) (electronic p).tail).all (fun t => t.1 < t.2) = true ∧ (electronic p).all (· ≤ 17) = true ∧
      (electronic p).sum = 68 := by
  simp only [contacts,probes,List.cons_append,List.nil_append,List.mem_cons,
    List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  all_goals decide +kernel

theorem low_contacts :
    ∀ p ∈ contacts, (electronic p).take 3 = [0,1,2] ∨
      (electronic p).take 4 = [0,1,4,5] := by
  simp only [contacts,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  all_goals decide +kernel

def double (p : Probe) : List Term :=
  let side (a b : Half) := contract (lastColumn 2 a 2) (minor 2 b 0)
  side p.1 p.2 ++ block 2 p.1 p.2 1 1 ++ side p.2 p.1

end FQHEResearch.ChargedB09
