/- H.11 for the fixed smooth profile of HY_Prof. The pointwise estimates
   follow from the concrete multiplier estimates for each frequency band. -/
import FH.Q84K_Cut
import FH.Q84S_Bands
import FH.Q84K_Decay
import FH.Q84D_Sum

noncomputable section
namespace FH.Q84

theorem smoothBands : SmoothBands :=
  S.smoothBands_of_cut cut_bound

theorem single_band : DecayBands :=
  decayBands countBands smoothBands

/-- Includes every nonzero period and every cutoff in [0,1]. -/
theorem full_decay : DecayFull :=
  decayFull single_band

/-- The pointwise kernel and first-neighbor bounds, uniformly for each K. -/
theorem H11pt_prof : FH.HY.H11pt FH.HY.prof :=
  pointwise_of_full full_decay

/-- Lemma H.11, including the annular, dyadic and path estimates. -/
theorem H_11_prof : FH.HI.H_11 FH.HY.prof :=
  FH.HY.H_11_pt H11pt_prof

end FH.Q84

#check FH.Q84.H11pt_prof
#check FH.Q84.H_11_prof
#print axioms FH.Q84.smoothBands
#print axioms FH.Q84.single_band
#print axioms FH.Q84.full_decay
#print axioms FH.Q84.H11pt_prof
#print axioms FH.Q84.H_11_prof
