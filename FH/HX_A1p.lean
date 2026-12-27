/-
FH.HX_A1p: the kernel checks for one plaquette (positivity of the shifted Hamiltonian, residuals, norms, sectors, `d_*`).
-/
import FH.HX_A1c
import FH.HX_A1l
set_option maxRecDepth 100000
noncomputable section
namespace FH.HX
open T
namespace OE
def nn (a : ℕ) : OE := ml (cr a) (an a)
def N8 : OE := ad (ad4 (nn 0) (nn 1) (nn 2) (nn 3)) (ad4 (nn 4) (nn 5) (nn 6) (nn 7))
end OE
namespace A1
/-- `0.01805` -/
def gN : ℤ := 1805 * SS / 100000
def Mt : T := ad (ad (sm (2*SS*SS) ((OE.hO 0).run ID)) (sm (-(2*SS*(eN2+gN)) + 2*SS*(eN4-eN2)) ID))
  (ad (sm (-(SS*(eN4-eN2))) (OE.N8.run ID)) (sm 2 (ad (tn V2 V2) (tn V4 V4))))
def gr (L : List T) : T := List.rec o (fun v _ r => ad (tn v v) r) L
def LT : T := ad (ad (ad (ad (gr LL0) (gr LL1)) (ad (gr LL2) (gr LL3))) (ad (ad (gr LL4) (gr LL5)) (ad (gr LL6) (gr LL7))))
  (ad (ad (ad (gr LL8) (gr LL9)) (ad (gr LL10) (gr LL11))) (ad (ad (gr LL12) (gr LL13)) (ad (gr LL14) (gr LL15))))
def wL (L : List T) : Bool := List.rec true (fun v _ r => wf v 8 && r) L
theorem ckP : small (ad Mt (sm (-2^121) LT)) 16 (2^350) = true := by decide +kernel
theorem ckL : (((wL LL0 && wL LL1) && (wL LL2 && wL LL3)) && ((wL LL4 && wL LL5) && (wL LL6 && wL LL7)) &&
  (((wL LL8 && wL LL9) && (wL LL10 && wL LL11)) && ((wL LL12 && wL LL13) && (wL LL14 && wL LL15)))) = true := by decide +kernel
def ue : ℕ → Bool := fun i => i % 2 == 0
def uo : ℕ → Bool := fun i => i % 2 == 1
theorem ckV2 : (wf V2 8 && pd V2 ue 1 && pd V2 uo 1) = true := by decide +kernel
theorem ckV4 : (wf V4 8 && pd V4 ue 2 && pd V4 uo 2) = true := by decide +kernel
def rV (e : ℤ) (V : T) : T := ad (sm SS ((OE.hO 0).run V)) (sm (-e) V)
theorem ckR2 : small (rV eN2 V2) 8 (2^210) = true := by decide +kernel
theorem ckR4 : small (rV eN4 V4) 8 (2^210) = true := by decide +kernel
theorem ckN2 : SS*SS - 2^104 ≤ ip V2 V2 ∧ ip V2 V2 ≤ SS*SS + 2^104 := by decide +kernel
theorem ckN4 : SS*SS - 2^104 ≤ ip V4 V4 ∧ ip V4 V4 ≤ SS*SS + 2^104 := by decide +kernel
theorem ckD : 272 * (SS*SS) ≤ 100 * ip V2 (OE.Dp.run V4) ∧ wf (OE.Dp.run V4) 8 = true := by decide +kernel
end A1
end FH.HX
#print axioms FH.HX.A1.ckP
