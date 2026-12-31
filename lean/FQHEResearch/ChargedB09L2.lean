import FQHEResearch.ChargedB09Functional

/-! Spin 2: contact coordinates and additional coefficients of
total electronic degree 66. -/

namespace FQHEResearch.ChargedB09.L2

def e0 : Probe := ([7,2,1,0],[8,15,16,17])
def e1 : Probe := ([6,2,1,0],[9,15,16,17])
def e2 : Probe := ([5,2,1,0],[10,15,16,17])
def e3 : Probe := ([4,2,1,0],[11,15,16,17])
def e4 : Probe := ([7,2,1,0],[9,14,16,17])
def e5 : Probe := ([6,2,1,0],[10,14,16,17])
def e6 : Probe := ([5,2,1,0],[11,14,16,17])
def e7 : Probe := ([4,2,1,0],[12,14,16,17])
def e8 : Probe := ([8,2,1,0],[9,13,16,17])
def e9 : Probe := ([7,2,1,0],[10,13,16,17])
def e10 : Probe := ([6,2,1,0],[11,13,16,17])
def e11 : Probe := ([5,2,1,0],[12,13,16,17])
def e12 : Probe := ([8,2,1,0],[10,12,16,17])
def e13 : Probe := ([7,2,1,0],[11,12,16,17])
def e14 : Probe := ([9,2,1,0],[10,11,16,17])
def e15 : Probe := ([8,2,1,0],[9,14,15,17])
def e16 : Probe := ([7,2,1,0],[10,14,15,17])
def e17 : Probe := ([6,2,1,0],[11,14,15,17])
def e18 : Probe := ([8,2,1,0],[10,13,15,17])
def e19 : Probe := ([7,2,1,0],[11,13,15,17])
def e20 : Probe := ([9,2,1,0],[10,12,15,17])
def e21 : Probe := ([9,2,1,0],[10,13,14,17])
def e22 : Probe := ([5,4,1,0],[10,13,16,17])
def e23 : Probe := ([5,4,1,0],[11,12,16,17])
def e24 : Probe := ([5,4,1,0],[11,13,15,17])
def e25 : Probe := ([7,4,1,0],[8,13,16,17])
def e26 : Probe := ([6,5,1,0],[10,11,16,17])
def e27 : Probe := ([7,4,1,0],[10,11,16,17])
def e28 : Probe := ([7,4,1,0],[9,12,16,17])
def e29 : Probe := ([8,4,1,0],[9,11,16,17])
def e30 : Probe := ([7,4,1,0],[9,13,15,17])
def e31 : Probe := ([8,4,1,0],[9,12,15,17])
def e32 : Probe := ([8,4,1,0],[9,13,14,17])

def T : List Obs :=
  [one e0,
   one e1,
   one e2,
   one e3,
   one e4,
   one e5,
   one e6,
   one e7,
   one e8,
   one e9,
   one e10,
   one e11,
   one e12,
   one e13,
   one e14,
   one e15,
   one e16,
   one e17,
   one e18,
   one e19,
   one e20,
   one e21,
   one e22,
   one e23,
   one e24,
   one e25,
   [(49,e26),(283,e27),(-20,e28)]]

def P : List Probe := [e28,e29,e30,e31,e32]

end FQHEResearch.ChargedB09.L2
