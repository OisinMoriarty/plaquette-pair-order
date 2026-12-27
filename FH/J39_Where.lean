import FH.J39_Draw
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J39
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J14 (Sample)
open FH.J23 (Frame)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}
open FHG (RankRule)
variable {rk : RankRule} {X₀ : Fixd} {Cp ν₀ : ℝ}
  {g : ℕ → V3_D → ℝ} {Y : V3_D → ℝ}

open FH.QG.SH.Avg (Patch)
open FH.HX.Sh (ind_t ind_f ind_meas)

variable {E : Patch} {Φ : MPot} {ι : Type} [Fintype ι]
variable {M H X σ τ cμ cP Cb Ca : ℝ}


def readTime (E : Patch) (θ : ℝ) (n : ℕ) := θ+n+E.t

lemma spaced (E : Patch) (θ : ℝ) :
    DT.Inspect.Spaced (readTime E θ) := by
  intro n m _
  unfold readTime
  linarith

lemma found (s : DT.Free.Origin m Q) (p : Q.s = m) (h : Unrestricted 16 Q lam)
    (a : E.dir = 2) (b : E.dt = 0) (u : E.Sized r) (z : r ≤ Q.s)
    (x : DT.Free.ratio k * (2:ℝ)^j ≤ r) (hi : 8 ≤ j)
    (i : Draw Q.s k cp)
    (w : E.Inside (plot Q k cp o i θ) Q.s (floorSize Q.s k)) :
    ∃ l ∈ DT.Free.mesh m j, DT.Free.Interior lam (site Q k cp o E j i)
      (E.sites (plot Q k cp o i θ)) (readTime E θ i.2.2.val) l := by
  have d := DT.Free.step_four x
  have px : 2 * 2^j ≤ E.w := by
    exact_mod_cast (show 2*(2:ℝ)^j ≤ E.w by linarith [(u.2.1 (by simp [a])).1])
  have py : 2 * 2^j ≤ E.h := by
    exact_mod_cast (show 2*(2:ℝ)^j ≤ E.h by linarith [(u.2.2.1 (by simp [a])).1])
  let V := plot Q k cp o i θ
  obtain ⟨hx,hx',hy,hy',ht,ht'⟩ := w
  refine DT.Free.located (x:=V.x1+E.x) (y:=V.x2+E.y) (t:=V.t0+E.t)
    (g:=floorSize Q.s k) s h px py ?_ ?_ ?_ ?_ ht ?_ ?_
  · rw [Int.cast_add]; exact hx
  · rw [Int.cast_add,← p]; exact hx'
  · rw [Int.cast_add]; exact hy
  · rw [Int.cast_add,← p]; exact hy'
  · rw [b,add_zero] at ht'; rw [← p]; exact ht'
  · have le := div_le_div_of_nonneg_right z (by positivity : 0 ≤ (2:ℝ)^(k+1))
    unfold floorSize
    linarith [DT.Free.step_room x hi,show 0 < (2:ℝ)^j by positivity]

end FH.J39
#print axioms FH.J39.found
