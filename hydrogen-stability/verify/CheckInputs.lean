import Solution
import Assembly

-- Check the exact upstream propositions and combine the case split. The
-- two hypotheses remaining in this theorem are supplied by the paper.
open HydrogenMatter HydrogenFinite

example : Stab.LTC1Stmt (26085 / 10000) := Stab.ltc1_new
example : PerParticleBound (92101 / 100000) := hydrogen_bound

theorem sharp_from_finite (minority : Minority) (rays : RayBounds) : SharpStability :=
  assemble hydrogen_bound minority rays

#check Stab.ltc1_new
#print axioms Stab.ltc1_new
#check hydrogen_bound
#print axioms hydrogen_bound
#check sharp_from_finite
#print axioms sharp_from_finite
