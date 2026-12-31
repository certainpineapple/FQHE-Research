import FQHEResearch.ChargedB09Functional

/-! Spin 1: contact coordinates and additional coefficients of
total electronic degree 67. -/

namespace FQHEResearch.ChargedB09.L1

def e0 : Probe := ([7,2,1,0],[9,15,16,17])
def e1 : Probe := ([6,2,1,0],[10,15,16,17])
def e2 : Probe := ([5,2,1,0],[11,15,16,17])
def e3 : Probe := ([8,2,1,0],[10,13,16,17])
def e4 : Probe := ([7,2,1,0],[11,13,16,17])
def e5 : Probe := ([6,2,1,0],[12,13,16,17])
def e6 : Probe := ([9,2,1,0],[10,12,16,17])
def e7 : Probe := ([9,2,1,0],[10,13,15,17])
def e8 : Probe := ([7,4,1,0],[9,13,16,17])
def e9 : Probe := ([8,4,1,0],[9,12,16,17])

def T : List Obs :=
  [one e0,
   one e1,
   one e2,
   one e3,
   one e4,
   one e5,
   one e6,
   one e7]

def P : List Probe := [e8,e9]

end FQHEResearch.ChargedB09.L1
