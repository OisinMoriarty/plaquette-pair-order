/-
FH.R19_Parts. Finished inputs of `Asm.AsmP`, checked against the exact statements of FH/W14_Asm.lean.
-/
import FH.R19_Indep
import FH.W18_Probe
import FH.W18_Thr
import FH.W19_Start
import FH.W13L_MdP
import FH.RQ_Dens
import FH.Q9_Rf
namespace FH.R19
theorem start : FH.W14.Probe.StartP := FH.W19.startP
theorem md : FH.W14.Probe.MdP := FH.W13.L.MdP.mdP
theorem lc : FH.W14.Asm.LcP := FH.W18.Probe.lcP
theorem lok : FH.W14.Asm.LokP := FH.W18.Probe.lokP
theorem thr : FH.W14.Asm.ThrP := FH.W18.Probe.thrP
theorem rw' : FH.W14.Asm.RwP := FH.RQ.rwP
theorem rf' : FH.W14.Asm.RfP := FH.Q9.rfP
theorem rd : FH.W14.Asm.RdP := FH.RQ.rdP
/-- what is left for `IndepU` -/
theorem indepU_left (a : FH.W14.Asm.AsmP) (mo : FH.W14.Probe.ModP) : FH.RQ.IndepU := indepU_of (a start md mo lc lok thr rw' rf' rd)
#print axioms indepU_left
end FH.R19
