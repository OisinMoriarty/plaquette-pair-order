/-
FH.Ts17_Candidate. Derive all count inputs from the actual subbox record. Temporal tiles have precisely the caps of the shorter record.
-/
import FH.Ts17_Data
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {lam : Record} {rk : RankRule}
  {θ η H D U : ℝ} {b : Bool} {h : MHist} {j m : ℕ} {c : Case} {w : Wit}
variable {rec : Record} {S : Finset Site}

theorem time_eq (hf : ∀ i, (h.fl.2.2 i).ok S) (g : T.f.temporal = true) :
    KP R (candRec rk h R) T = KP R (Sv17.scarce D rk h R) T := by
  have e : Sv17.strip R T = ∅ := by
    cases a : T.f <;> simp [a,Face.temporal,Sv17.strip] at g ⊢
  have z (i : Fin h.fl.1) : Sv17.cold D R T h.fl i ≤ 0 := by
    simpa [e] using (Sv17.cover_i (D:=D) (R:=R) (T:=T) hf i)
  have b := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => z i)
  have a : 0 ≤ ∑ i, Sv17.cold D R T h.fl i := Finset.sum_nonneg fun i _ => by
    unfold Sv17.cold;split <;> positivity
  have k := Sv17.split_KP D R T rk h
  rw [le_antisymm b a,zero_add] at k
  exact_mod_cast k

theorem data (hp : 0 < P.h₀) (gr : 256 ≤ (P.B:ℝ)) (big : (P.B:ℝ) ≤ R.s)
    (hc : R.IsCube) (hf : ∀ i, (h.fl.2.2 i).ok S) (wf : WellFormed R (candRec rk h R))
    (hd : 0 ≤ D) :
    Data P R (candRec rk h R) (Sv17.scarce D rk h R) D := by
  obtain ⟨a,b⟩ := Sv17.ok_scarce (D:=D) h wf (candRec_added ..)
  refine ⟨hp,gr,big,hc,wf,candRec_added ..,a,b,hd,?_,fun T g => time_eq hf g⟩
  intro T ht
  have hn : 0 < P.B := by exact_mod_cast (by linarith : (0:ℝ) < P.B)
  have q := gr.trans (width_ge hn big ht)
  rw [Sv17.split_KP D]
  exact add_le_add (Sv17.cold_le hf hd q (mem_tilesAt.mp (mem_allTiles ht).2).2.1 hc) le_rfl

#print axioms data
end FH.Ts17
