/- Clearance of the selected absolute patch from the parent boundary. -/
import FH.J22_Size
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


variable {E : Rect}

lemma rebase_x (E : Rect) (V : Box) : V.x1+(E.rel V).x = E.x := by
  simp [Rect.rel]
lemma rebase_y (E : Rect) (V : Box) : V.x2+(E.rel V).y = E.y := by
  simp [Rect.rel]
lemma rebase_t (E : Rect) (V : Box) : V.t0+(E.rel V).t = E.t := by
  simp [Rect.rel]
lemma rebase_X (h : E.x ≤ E.X) (V : Box) :
    E.x + (E.rel V).w = E.X := by
  simp [Rect.rel,Int.toNat_of_nonneg (sub_nonneg.mpr h)]
lemma rebase_Y (h : E.y ≤ E.Y) (V : Box) :
    E.y + (E.rel V).h = E.Y := by
  simp [Rect.rel,Int.toNat_of_nonneg (sub_nonneg.mpr h)]
lemma rebase_T (E : Rect) (V : Box) : E.t+(E.rel V).dt = E.T := by
  simp [Rect.rel]

lemma inside (h : Within E W) (V : Box) (sq : Exact Q) (p : FHGR.InB Q W d) :
    (E.rel V).Inside V Q.s d := by
  obtain ⟨a,b,u,v,w,g,i,j⟩ := h
  obtain ⟨_,x,X,y,Y,t,T',_⟩ := p
  rw [sq.x] at x X
  rw [sq.y] at y Y
  rw [sq.s1] at X
  rw [sq.s2] at Y
  rw [sq.t] at t
  rw [Box.t1,sq.t,sq.s3] at T'
  simp only [Patch.Inside,Rect.rel,Int.cast_sub,← Int.cast_natCast (R:=ℝ) (Int.toNat _),
    Int.toNat_of_nonneg (sub_nonneg.mpr i),Int.toNat_of_nonneg (sub_nonneg.mpr j)]
  have ea := (Int.cast_le (R:=ℝ)).mpr a
  have eb := (Int.cast_le (R:=ℝ)).mpr b
  have ev := (Int.cast_le (R:=ℝ)).mpr v
  have ew := (Int.cast_le (R:=ℝ)).mpr w
  norm_num at ev ew x X y Y t T' ⊢
  constructor
  · linarith
  repeat' apply And.intro
  all_goals linarith

end FH.J22
#print axioms FH.J22.inside
