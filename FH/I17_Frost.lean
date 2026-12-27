/- Temporal failures are precisely failures of mobility at the registered face word. -/
import FH.I17_Pointer
import FH.Ts17_Temporal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}
variable {A₀ : R12.Panel} {ρ : Cnd} {ph : Phase}

theorem frost (h : R12.Fits A₀ V T)
    (k : Ts17.frozen V (candRec rk (W.h fl) V) T) :
    A₀.dir = 2 ∧ ¬Mobile (T.sites V)
      (wordAt W.wall.wlo (path (presG W.Q W.wall W.G) fl) (V.t0+A₀.t)) := by
  have d : T.f = .tlo ∨ T.f = .thi := by
    have t := k.1
    cases e : T.f <;> simp [e,Face.temporal] at t ⊢
  have z : A₀.dir = 2 := by rw [h.dir];rcases d with a|a <;> rw [a] <;> rfl
  refine ⟨z,?_⟩
  change ¬Mobile (T.sites V) ((W.h fl).word (V.t0+A₀.t))
  rw [← R12.time_plane h z]
  have t := k.2
  rcases d with a|a <;> rw [a] at t ⊢ <;> simp only [if_true,reduceCtorEq,if_false] at t <;>
    exact t

theorem anchor_at {x : Ev} : project (point x) = anchor x.2 := by
  unfold project point
  dsimp only
  rw [Int.floor_intCast_add,Int.floor_intCast_add]
  norm_num

#print axioms frost
#print axioms anchor_at
end Grid
end FH.I17
