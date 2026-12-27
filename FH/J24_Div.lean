/- The six signed boundary fluxes of a clean prism sum to zero. -/
import FH.J24_Jump
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


lemma total (h : 0 < E.dt) (nt : J22.Starts (box E V h) ℓ) (ok : Moves Q ℓ)
    (P : Params) (lam : Record) :
    let F := face P V lam ℓ
    (sumDn (hv (box E V h) ℓ):ℝ) = F (xl E) - F (xr E) + (F (yl E) - F (yr E)) := by
  have h1 : (xl E).dir ≠ 2 := by simp [xl]
  have h2 : (xr E).dir ≠ 2 := by simp [xr]
  have h3 : (yl E).dir ≠ 2 := by simp [yl]
  have h4 : (yr E).dir ≠ 2 := by simp [yr]
  simp only [face,Patch.flux,if_neg h1,if_neg h2,if_neg h3,if_neg h4,hv]
  induction ℓ with
  | nil => simp [sumDn]
  | cons e L ih =>
    have a := ih (fun y m => nt y (List.mem_cons_of_mem e m))
      (fun y m => ok y (List.mem_cons_of_mem e m))
    have b := jump h V (e:=e) (nt e List.mem_cons_self) (ok e List.mem_cons_self).1
    simp only [sumDn,List.map_append,List.sum_append,List.flatMap_cons,List.map_cons,
      List.sum_cons,Int.cast_add] at a b ⊢
    linarith only [a,b]

lemma div (h : 0 < E.dt) (cl : Clean (box E V h) lam)
    (nt : J22.Starts (box E V h) ℓ) (ok : Allowed Q (box E V h) lam ℓ)
    (P : Params) :
    let F := face P V lam ℓ
    F (xl E) - F (xr E) + (F (yl E) - F (yr E)) + (F (tl E) - F (tr E)) = 0 := by
  have a := congrArg (Int.cast (R:=ℝ)) (balanced cl ok)
  rw [netCount,Int.cast_sub,Int.cast_sub,Int.cast_zero] at a
  dsimp only
  rw [← total h nt ok.2.1 P lam,lower h,upper h]
  rw [show (J10.read (box E V h) lam ℓ).acts = hv (box E V h) ℓ from rfl] at a
  linarith

end FH.J24
#print axioms FH.J24.div
