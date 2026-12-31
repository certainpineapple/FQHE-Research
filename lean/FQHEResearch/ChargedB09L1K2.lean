import FQHEResearch.ChargedB09L1K2A
import FQHEResearch.ChargedB09L1K2B

namespace FQHEResearch.ChargedB09.L1K2
open L1

def contacts : MatrixRows :=
  [r0,
   r1,
   r2,
   r3,
   r4,
   r5,
   r6,
   r7]

def probes : MatrixRows := [r8,r9]

theorem contacts_eq : matrix (single 2) T = contacts := by
  simp only [matrix,T,List.map_cons,List.map_nil,one_eq]
  simp only [contacts,List.append_assoc,get0, get1, get2, get3, get4, get5, get6, get7 ]

theorem probes_eq : P.map (single 2) = probes := by
  simp only [P,List.map_cons,List.map_nil]
  simp only [probes,get8, get9]

end FQHEResearch.ChargedB09.L1K2
