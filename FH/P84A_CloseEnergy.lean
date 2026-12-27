/-
Comparison between the actual periodic potential and the matching diagonal open term.
-/
import FH.P84A_Agree
import FH.P84A_ClosingCost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

open FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {x : Site}

theorem contained_kap (p : contained d 0 u X) (r : 4*cdiam X < u) :
    R4.kap d u (tcells d u) X = share d X := by
  have e : X ∩ tcells d u = X.filter (fun z => z.1 ∈ sites d) := by
    ext z
    rw [Finset.mem_inter,Finset.mem_filter]
    exact and_congr_right fun hz => by
      rw [tcells,Finset.mem_product,Finset.mem_Ico]
      exact and_iff_left (p.2.2 z hz)
  rw [R4.kap,if_pos ⟨p.1,lt_min p.2.1 r⟩,e]
  rfl

theorem close_term (hd : 2 ≤ d) (D : Dt d u (perW i) ts ev)
    (hΦ : FHG.PotOkM ε Φ) (X : Finset Cell) :
    let K := liftH d u (perW i) (b0 ts ev)
    let H : History := ⟨canonicalWord i,bT d ts ev⟩
    R4.kap d u (tcells d u) X * Φ X K [] =
      wrapped Φ d u K X + (contribution Φ d 0 u H X - truncated Φ d u H X) := by
  dsimp only
  unfold wrapped truncated contribution
  by_cases c : contained d 0 u X
  · rw [if_pos c,if_pos c,zero_add]
    by_cases r : 4*cdiam X < u
    · rw [if_pos r,sub_zero,contained_kap c r]
      by_cases m : share d X = 0
      · rw [m,zero_mul,zero_mul]
      rw [lift_potential hd D hΦ c m]
    · rw [if_neg r,sub_self,R4.kap,if_neg (fun h => r (h.2.trans_le (min_le_right _ _))),zero_mul]
  · simp [c]

theorem closing_energy (hd : 2 ≤ d) (hu : 1 ≤ u) (D : Dt d u (perW i) ts ev)
    (hΦ : FHGR.U.PotOkM ε Φ) :
    |PhiT Φ d u (perW i) (b0 ts ev) [] -
      energy Φ d 0 u ⟨canonicalWord i,bT d ts ev⟩| ≤ 22 * (d:ℝ)^2 := by
  let K := liftH d u (perW i) (b0 ts ev)
  let H : History := ⟨canonicalWord i,bT d ts ev⟩
  obtain ⟨ws,wc⟩ := wrapped_bound hΦ d u K
  obtain ⟨tsm,tc⟩ := truncated_bound hΦ.toPotOkM hu d H
  have cs := (energy_bound hΦ.toPotOkM d 0 u H).1
  have e : PhiT Φ d u (perW i) (b0 ts ev) [] =
      (∑' X, wrapped Φ d u K X) + (energy Φ d 0 u H - ∑' X, truncated Φ d u H X) := by
    rw [PhiT_TT]
    unfold energy R4.TT
    rw [← cs.tsum_sub tsm,← ws.tsum_add (cs.sub tsm)]
    exact tsum_congr (close_term hd D hΦ.toPotOkM)
  rw [e]
  have h := abs_le.mp wc
  have k := abs_le.mp tc
  change |(∑' X, wrapped Φ d u K X) + (energy Φ d 0 u H - ∑' X, truncated Φ d u H X) -
      energy Φ d 0 u H| ≤ _
  exact abs_le.mpr ⟨by linarith only [h.1,k.2],by linarith only [h.2,k.1]⟩

def torusPrice (P : Params) (Φ : MPot) (d u : ℕ) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :=
  P.τ * P.μ * (FH.P.TH d u (perW i) ts ev).occ + PhiT Φ d u (perW i) (b0 ts ev) []

theorem closing_price (hd : 2 ≤ d) (hu : 1 ≤ u) (D : Dt d u (perW i) ts ev)
    (hΦ : FHGR.U.PotOkM ε Φ) (P : Params) :
    |torusPrice P Φ d u i ts ev - price P Φ d 0 u (canonicalWord i) (acts d (lst ts ev))| ≤
      22 * (d:ℝ)^2 := by
  rw [torusPrice,price,periodic_occ hd D,acts_lst,add_sub_add_left_eq_sub]
  exact closing_energy hd hu D hΦ

#print axioms contained_kap
#print axioms close_term
#print axioms closing_energy
#print axioms closing_price
end FH.P84A
