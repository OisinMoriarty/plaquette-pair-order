/- The half-open time convention differs from the half-action
   convention only at the lower time boundary of the core. -/
import FH.J22_Gate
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


variable {x : Site} {hor : Bool} {a₁ a₂ a₃ a₄ : Letter} {t : ℝ}



lemma hit_t (h : Contact W B T) (nt : t ≠ W.t0) :
    J21.hit W (B,T) (t,.move x hor a₁ a₂ a₃ a₄) ↔
      t ∈ ivlt B T.j T.k2 ∧ Gate (rect B T) x hor := by
  by_cases v : t ∈ ivlt B T.j T.k2
  · obtain ⟨a,b,_⟩ := time h.panel
    have s : W.t0 < t := lt_of_le_of_ne (h.t.trans (a.trans v.1)) nt.symm
    have u : t < W.t1 := v.2.trans_le (b.trans h.top)
    rw [hit_outer ⟨s,u⟩,gate h v,and_iff_right v]
  · exact iff_of_false (fun j => v (J21.hit_cell j).2.2) (fun p => v p.1)

lemma dt (u : T.f.temporal = false) :
    (rect B T).t = tplane B T.j T.k2 ∧ (rect B T).T = tplane B T.j (T.k2+1) := by
  cases f : T.f <;> simp [Face.temporal,f] at u <;> simp [rect,f]

lemma transfer (h : Contact W B T) (u : T.f.temporal = false)
    (nt : t ≠ W.t0) (V : Box) :
    ((rect B T).rel V).move V (t,.move x hor a₁ a₂ a₃ a₄) =
      if J21.hit W (B,T) (t,.move x hor a₁ a₂ a₃ a₄) then
        ((a₁.n-a₃.n:ℤ):ℝ) else 0 := by
  have z := within h
  simp only [Patch.move,rebase_t,rebase_T,rebase_x,rebase_y,rebase_X z.ex,rebase_Y z.ey]
  rw [hit_t h nt,(dt (B:=B) u).1,(dt (B:=B) u).2]
  simp only [ivlt,Set.mem_Ico,and_assoc,Gate]
  rfl

end FH.J22
#print axioms FH.J22.transfer
