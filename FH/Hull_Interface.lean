/-
INTERFACE of S2 and of the bookkeeping for S4. Everything here is PROVED. Namespace FH.RiskH.NP.Hull.

Hull_Geo      meets_hull      (a) S not disjoint from cls' Q: a cell of Q lies in hul S (sides positive)
              support_lift    (a) for the stages: hul (sup u) = projection X, X meets V, cdiam X ≤ 9 R_k
              proj_inj_cube   (b) projection is injective on such X
              phi_zero        (c) Φ_k X h mk = 0 unless X is nonempty and cdiam X ≤ 9 R_k; any marks
Hull_Compare  same_ag         the same exterior gives weak agreement on supports disjoint from cls' Q
              energy_split    the torus energy at one history = sum over X near V, minus the labels Tail
              planar_sum      the planar sum is a finite sum over the same X
              compare_at      the comparison with free prices per cell
              compare         price 9/80 per cell of B; either axis
Hull_View     term            h0 / hm for one X from Clip.NeedShift, LookAt and a torus witness
support_lift, proj_inj_cube and compare ask 128 < V.1.s (true for R_k ≤ V.1.s, 3000 ≤ R₀).
The converse of (a) is not claimed: a label can be Tail, see energy_split.
-/
import FH.Hull_View
#print axioms FH.RiskH.NP.Hull.support_lift
#print axioms FH.RiskH.NP.Hull.proj_inj_cube
#print axioms FH.RiskH.NP.Hull.phi_zero
#print axioms FH.RiskH.NP.Hull.energy_split
#print axioms FH.RiskH.NP.Hull.planar_sum
#print axioms FH.RiskH.NP.Hull.compare
