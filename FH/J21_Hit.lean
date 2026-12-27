/- For a fixed core face, its normal coordinate is fixed and the
   tangential coordinate is the first site's along-coordinate. -/
import FH.J21_Bins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT FH.J20
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)

variable {T : Tile} {e : Ev}

open FH.J14 (Sample)


def hit (Q : Box) (p : Box × Tile) (e : Ev) :=
  ∃ y ∈ hv1 Q e, J15.touches y p

def normalAt (Q : Box) : Face → ℤ
  | .x1hi => Q.x1+Q.L1-1
  | .x2hi => Q.x2+Q.L2-1
  | .x1lo => Q.x1-1
  | .x2lo => Q.x2-1
  | _ => 0

lemma hit_cell (h : hit Q (B,T) e) :
    normal T.f (src e) = normalAt Q T.f ∧
    along T.f (src e) ∈ xy B T ∧ e.1 ∈ ivlt B T.j T.k2 := by
  obtain ⟨y,hy,hf,hr⟩ := h
  rcases e with ⟨t,w⟩
  cases w with
  | pin => simp [hv1] at hy
  | move x hor a b a' b' =>
    have ss : src (t,FreeEvent.move x hor a b a' b') = x := rfl
    rw [ss]
    cases hor <;> simp only [hv1,Bool.false_eq_true,if_false,if_true] at hy <;>
      split_ifs at hy <;> try simp only [List.not_mem_nil] at hy
    all_goals
      rw [List.mem_singleton] at hy
      subst y
      simp only at hf
      unfold xy
      rw [← hf]
      simp only [← hf,Tile.region,Set.mem_prod,FH.nbr,Bool.false_eq_true,if_false,
        if_true,faceFoot] at hr
      refine ⟨?_,int_Ico hr.1,hr.2⟩
      simp only [Box.sites,Finset.mem_product,Finset.mem_Ico,normal,normalAt,firstAxis,
        Bool.false_eq_true,if_false,if_true,FH.nbr] at *
      omega

end FH.J21
#print axioms FH.J21.hit_cell
