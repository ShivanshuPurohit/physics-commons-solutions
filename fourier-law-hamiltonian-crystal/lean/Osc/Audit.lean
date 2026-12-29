import Osc.Main
import Osc.LMain
import Osc.Reservoirs
import Osc.PaperH
import Osc.PaperStatements
import Osc.ReservoirsFrame
import Osc.Examples
open Osc Osc.Loc
#print axioms Osc.exists_pulses
#print axioms Osc.exists_isFlow
#print axioms Osc.motion_eq_run
#print axioms Osc.hamiltonian_heatEquation
#print axioms Osc.hamiltonian_localEquilibrium
#print axioms Osc.hamiltonian_correlation
#print axioms Osc.hamiltonian_greenKubo
#print axioms Osc.conductivity
#print axioms Osc.reservoirs
#print axioms Osc.Loc.exists_LPulses
#print axioms Osc.Loc.exists_isFlowL
#print axioms Osc.Loc.motion_eq_runL
#print axioms Osc.Loc.local_heatEquation
#print axioms Osc.Loc.local_greenKubo
#print axioms Osc.Paper.H_eq_paper
#print axioms Osc.Paper.HL_eq_paper
#print axioms Osc.theorem2_full
#print axioms Osc.greenKubo_ratio
#print axioms Osc.reservoirs_rot
#print axioms Osc.Loc.motion_follows
#print axioms Osc.Loc.local_heatEquation_upper
#print axioms Osc.Examples.crystal_not_vacuous
#print axioms Osc.Examples.local_not_vacuous
#check @Osc.hamiltonian_localEquilibrium
#check @Osc.Loc.local_heatEquation
#check @Osc.Loc.local_greenKubo
#check @Osc.Loc.exists_isFlowL
