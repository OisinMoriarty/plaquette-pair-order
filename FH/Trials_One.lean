/-
Exact equality for the contribution of one free atom, at all times.
No event on an open temporal boundary is retained.
-/
import FH.Trials_Emit
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}
variable {A : ℝ × Ac d} {u : Pl d × Letter × Letter} {x₀ y₀ : Site}

def ordinary (Q : Box) (t : ℝ) : FreeEvent → List Action
  | .pin .. => []
  | .move x h a b a' b' =>
    if Q.t0 < t ∧ t < Q.t1 then
      if x ∈ Q.sites ∧ nbr x h ∉ Q.sites then
        [half t x a a' (if h then .x1hi else .x2hi)]
      else if x ∉ Q.sites ∧ nbr x h ∈ Q.sites then
        [half t (nbr x h) b b' (if h then .x1lo else .x2lo)]
      else []
    else []

variable {t : ℝ}

theorem slip_free (hn : Nest V.1 Q) (hp : Periodic d J z j) (ev : Ev0 V.1)
    (ht : t ∈ Set.Ioo 0 (J:ℝ)) :
    slip (shift z j Q) J (t,Sum.inl (redE0 d ev)) =
      (ordinary Q (liftClock V.1 J t) ev.1).map (move z j) := by
  by_cases ha : inT (shift z j Q) J t
  · have ht' := (hn.arc hp ht).mp ha
    have htime := hn.time hp ht ha
    simp only [slip,inA,outsidePart,ha,true_and,isMk,if_true,red_units,htime]
    obtain ⟨ev,hev⟩ := ev
    cases ev with
    | pin x a a' =>
      have hx : x ∈ V.1.sites := hev.1
      simp [ordinary,FreeEvent.units,hn.spatial hp hx,which_eq hn hp hx]
      exact fun h h' => (h h').elim
    | move x h a b a' b' =>
      have hx : x ∈ V.1.sites := hev.1
      have hy : nbr x h ∈ V.1.sites := hev.2.1
      let L := [(tp d x,a,a'),(tp d (nbr x h),b,b')]
      have hl : Pair L x (nbr x h) := by simp [Pair,L]
      have hr : Pair L (nbr x h) x := by simp [Pair,L]
      by_cases hi : x ∈ Q.sites <;> by_cases hj : nbr x h ∈ Q.sites
      · simp [ordinary,ht',FreeEvent.units,hn.spatial hp hx,hn.spatial hp hy,hi,hj]
      · have hout := out_emit hn hp hi hj hy hl (liftClock V.1 J t) (tp d x,a,a')
        simp [ordinary,ht',FreeEvent.units,hn.spatial hp hx,hn.spatial hp hy,hi,hj,
          which_eq hn hp hx,which_eq hn hp hy]
        exact hout
      · have hin := in_emit hn hp hj hi hx hr (liftClock V.1 J t) (tp d (nbr x h),b,b')
        simp [ordinary,ht',FreeEvent.units,hn.spatial hp hx,hn.spatial hp hy,hi,hj,
          which_eq hn hp hx,which_eq hn hp hy]
        exact hin
      · simp [ordinary,ht',FreeEvent.units,hn.spatial hp hx,hn.spatial hp hy,hi,hj,
          which_eq hn hp hx,which_eq hn hp hy]
  · have he := mt (hn.arc hp ht).mpr ha
    obtain ⟨ev,hev⟩ := ev
    cases ev <;> simp [slip,inA,outsidePart,ha,ordinary,he]
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.slip_free

