/-
FH.HX_A1c: kernel checks for the two-plaquette equations `(h_x + h_y) z = W|ab>` of Lemma A.1.
-/
import FH.HX_A1d
import FH.HX_A1f
set_option maxRecDepth 100000
noncomputable section
namespace FH.HX
namespace A1
open T
def SS : ℤ := 2^100
/-- residuals `4 (S H - e) Z - 4W0 (a⊗b)` and `(S H - e) Z - W1 (a⊗b)` -/
def rs0 (e : ℤ) (Z a b : T) : T := ad (sm 4 (ad (sm SS (OE.H2.run Z)) (sm (-e) Z))) (sm (-1) (OE.W0.run (tn a b)))
def rs1 (e : ℤ) (Z a b : T) : T := ad (ad (sm SS (OE.H2.run Z)) (sm (-e) Z)) (sm (-1) (OE.W1.run (tn a b)))
def small (t : T) (N : ℕ) (b : ℤ) : Bool := wf t N && decide (ip t t ≤ b)
def al : ℕ → Bool := fun _ => true
theorem r220 : small (rs0 (2*eN2) Z220 V2 V2) 16 (2^220) = true := by decide +kernel
theorem z220 : (small Z220 16 (2^214) && pd Z220 al 4) = true := by decide +kernel
theorem r221 : small (rs1 (2*eN2) Z221 V2 V2) 16 (2^220) = true := by decide +kernel
theorem z221 : (small Z221 16 (2^214) && pd Z221 al 4) = true := by decide +kernel
theorem q2200 : ip (OE.W0.run (tn V2 V2)) Z220 = 141657332724374846342310385235889438297515724561807796369424621742133561286100725482112576 := by decide +kernel
theorem q2201 : ip (OE.W0.run (tn V2 V2)) Z221 = 0 := by decide +kernel
theorem q2210 : ip (OE.W1.run (tn V2 V2)) Z220 = 0 := by decide +kernel
theorem q2211 : ip (OE.W1.run (tn V2 V2)) Z221 = 162240117102167101702686749388516619476071184348445928825513359366996137227197667427202400 := by decide +kernel
theorem r240 : small (rs0 (eN2+eN4) Z240 V2 V4) 16 (2^220) = true := by decide +kernel
theorem z240 : (small Z240 16 (2^214) && pd Z240 al 6) = true := by decide +kernel
theorem r241 : small (rs1 (eN2+eN4) Z241 V2 V4) 16 (2^220) = true := by decide +kernel
theorem z241 : (small Z241 16 (2^214) && pd Z241 al 6) = true := by decide +kernel
theorem q2400 : ip (OE.W0.run (tn V2 V4)) Z240 = 167049526864940058422709009915421052525018564303867904019267562038826807543997409599117120 := by decide +kernel
theorem qJ00 : ip (OE.W0.run (tn V4 V2)) Z240 = 0 := by decide +kernel
theorem q2401 : ip (OE.W0.run (tn V2 V4)) Z241 = 0 := by decide +kernel
theorem qJ01 : ip (OE.W0.run (tn V4 V2)) Z241 = 0 := by decide +kernel
theorem q2410 : ip (OE.W1.run (tn V2 V4)) Z240 = 0 := by decide +kernel
theorem qJ10 : ip (OE.W1.run (tn V4 V2)) Z240 = 0 := by decide +kernel
theorem q2411 : ip (OE.W1.run (tn V2 V4)) Z241 = 409633083289269490708797796137831515266942503619086426307283470443363855534397522632654374800 := by decide +kernel
theorem qJ11 : ip (OE.W1.run (tn V4 V2)) Z241 = 409381856443473628341514253863424464204300409587681359392737937969474180207530661580760270688 := by decide +kernel
theorem r440 : small (rs0 (2*eN4) Z440 V4 V4) 16 (2^220) = true := by decide +kernel
theorem z440 : (small Z440 16 (2^214) && pd Z440 al 8) = true := by decide +kernel
theorem r441 : small (rs1 (2*eN4) Z441 V4 V4) 16 (2^220) = true := by decide +kernel
theorem z441 : (small Z441 16 (2^214) && pd Z441 al 8) = true := by decide +kernel
theorem q4400 : ip (OE.W0.run (tn V4 V4)) Z440 = 192773355918373720776892276366170692751643793384830125320185659677829398808574885467848640 := by decide +kernel
theorem q4401 : ip (OE.W0.run (tn V4 V4)) Z441 = 0 := by decide +kernel
theorem q4410 : ip (OE.W1.run (tn V4 V4)) Z440 = 0 := by decide +kernel
theorem q4411 : ip (OE.W1.run (tn V4 V4)) Z441 = 12538872915397748667425514569491238949418782163170820693914218659565575390266007712354716320 := by decide +kernel
theorem w22 : (wf (OE.W0.run (tn V2 V2)) 16 && wf (OE.W1.run (tn V2 V2)) 16) = true := by decide +kernel
theorem w24 : (wf (OE.W0.run (tn V2 V4)) 16 && wf (OE.W1.run (tn V2 V4)) 16) = true := by decide +kernel
theorem w42 : (wf (OE.W0.run (tn V4 V2)) 16 && wf (OE.W1.run (tn V4 V2)) 16) = true := by decide +kernel
theorem w44 : (wf (OE.W0.run (tn V4 V4)) 16 && wf (OE.W1.run (tn V4 V4)) 16) = true := by decide +kernel
end A1
end FH.HX
#print axioms FH.HX.A1.r241
