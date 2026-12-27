/-
Choosing local coordinates on every trial box, including across both spatial seams.
-/
import FH.CY_TMatrix
import FH.Proof_Labels
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.RiskH.Bridge (nbr_base tp_red width)

def representative (Q : Box) (x : Pl d) : Site :=
  if h : inS Q x then ((inS_iff Q _).mp h).choose else (0,0)

theorem rep_eq (hx : inS Q x) :
    representative Q x ∈ Q.sites ∧ tp d (representative Q x) = x := by
  unfold representative
  rw [dif_pos hx]
  exact ((inS_iff Q _).mp hx).choose_spec

omit [NeZero J] in
theorem rep_mem (hy : y ∈ V.1.sites) : representative V.1 (tp d y) = y := by
  have h := rep_eq ((inS_iff V.1 (tp d y)).mpr ⟨y,hy,rfl⟩)
  exact tp_injOn _ (width V).1.le (width V).2.1.le h.1 hy h.2

omit [NeZero J] in
theorem rep_nbr (h : inS V.1 (tp d y)) (k : inS V.1 (tp d (nbr y o))) :
    representative V.1 (tp d (nbr y o)) = nbr (representative V.1 (tp d y)) o := by
  have h0 := rep_eq h
  have p : tp d (nbr (representative V.1 (tp d y)) o) = tp d (nbr y o) :=
    tp_red.mpr (FH.R4.red_nbr (tp_red.mp h0.2) o)
  rw [←p]
  exact rep_mem (nbr_base h0.1 (by rw [p];exact k))

def lifted (Q : Box) (v : Fin 3 → ℝ) (x : Pl d) : ℝ :=
  v 0 * (representative Q x).1 + v 1 * (representative Q x).2

omit [NeZero J] in
theorem lift_step (h : inS V.1 (tp d y)) (k : inS V.1 (tp d (nbr y o))) :
    lifted V.1 v (tp d (nbr y o)) - lifted V.1 v (tp d y) = axis v o := by
  unfold lifted
  rw [rep_nbr h k]
  cases o <;> simp [nbr,axis] <;> ring

theorem next (l : Bd (tor d)) : bsn l = tp d (nbr (FH.PA.pt (bfs l)) l.1.2) := by
  have t : (tor d).nb (bfs l) l.1.2 = some (bsn l) := (Option.some_get _).symm
  rw [←tp_val (d:=d) (bsn l)]
  apply tp_eq.mpr
  have z := (bfs l).1.2
  have w := (bfs l).2.2
  change _ < d at z w
  unfold FHG.Shape.nb at t
  simp only [tor] at t
  cases c : l.1.2 <;> rw [c] at t <;> simp only [Bool.false_eq_true,if_true,if_false] at t
  all_goals
    split at t
    · have a := Option.some.inj t
      rw [←a]
      simp [nbr,FH.PA.pt]
    · have a := Option.some.inj t
      rw [←a]
      simp [nbr,FH.PA.pt]
      exact ⟨-1,by simp;omega⟩

omit [NeZero J] in
theorem on_base (V : CbB d J) (v : Fin 3 → ℝ) :
    Gate (tor d) (lifted (d:=d) V.1 v) v (bs V.1 d) := by
  intro e p q
  rw [next] at q ⊢
  have h := mem_bs (d:=d) |>.mp p
  have k : tp d (FH.PA.pt (bfs e)) = bfs e := tp_val _
  rw [←k] at h
  simpa only [k] using lift_step (V:=V) (v:=v) h (mem_bs.mp q)

#print axioms on_base
end FH.CY
