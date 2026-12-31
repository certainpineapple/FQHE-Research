import FQHEResearch.ChargedB09L2K3A
import FQHEResearch.ChargedB09L2K3B
import FQHEResearch.ChargedB09L2K3C
import FQHEResearch.ChargedB09L2K3D
import FQHEResearch.ChargedB09L2K3E
import FQHEResearch.ChargedB09L2K3F
import FQHEResearch.ChargedB09L2K3G

namespace FQHEResearch.ChargedB09.L2K3
open L2

def contacts : MatrixRows :=
  [r0,
   r1,
   r2,
   r3,
   r4,
   r5,
   r6,
   r7,
   r8,
   r9,
   r10,
   r11,
   r12,
   r13,
   r14,
   r15,
   r16,
   r17,
   r18,
   r19,
   r20,
   r21,
   r22,
   r23,
   r24,
   r25,
   scale (49) r26 ++ scale (283) r27 ++ scale (-20) r28]

def probes : MatrixRows := [r28,r29,r30,r31,r32]

theorem contacts_eq : matrix (single 3) T = contacts := by
  simp only [matrix,T,List.map_cons,List.map_nil,one_eq]
  unfold observe
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  simp only [contacts,List.append_assoc,get0, get1, get2, get3, get4, get5, get6, get7, get8, get9, get10, get11, get12, get13, get14, get15, get16, get17, get18, get19, get20, get21, get22, get23, get24, get25, get26, get27, get28 ]

theorem probes_eq : P.map (single 3) = probes := by
  simp only [P,List.map_cons,List.map_nil]
  simp only [probes,get28, get29, get30, get31, get32]

end FQHEResearch.ChargedB09.L2K3
