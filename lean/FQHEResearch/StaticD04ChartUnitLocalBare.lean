import FQHEResearch.StaticD04ChartNormalizedIsolatedEnergy

namespace FQHEResearch.StaticD05.ChartBinding
open StaticD03.Plane StaticD03.Chart StaticD03 StaticD04 MvPolynomial
noncomputable section
variable {a : ℕ}

def unitLocalBare (f : P (a+1)) : P (a+1) :=
  (1/(‖localNormFactor (a+1) • f‖:ℂ)) • (localNormFactor (a+1) • f)

end
end FQHEResearch.StaticD05.ChartBinding
