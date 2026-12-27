/-
Unsigned counts and mobile witnesses lift from the finest grid without any loss in the area coefficient.
-/
import FH.C8_Mob
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}
variable {Cm U₀ w₁ : ℝ}
variable {y₁ : ℝ}
variable {z : ℝ} {p : ℕ × ℕ}


def mk (f : Face) (j : ℕ) (p : ℕ × ℕ) : Tile := ⟨f,j,p.1,p.2⟩
def Valid (j : ℕ) (p : ℕ × ℕ) := p.1 < 2^j ∧ p.2 < 2^j
theorem Valid.child (h : Valid j p) (i : Fin 4) : Valid (j+1) (kid p i) := by
  have := i.isLt
  unfold Valid at *
  simp only [kid,pow_succ]; constructor <;> omega

theorem count_up (hw : W.OnLattice)
    (h : ∀ p, Valid J p → (KP W w (mk f J p) : ℝ) ≤ A*(W.s/2^J)^2)
    (hj : T.j ≤ J) (ht : T ∈ tilesAt T.j) (he : T.f = f) :
    (KP W w T : ℝ) ≤ A*T.width W^2 := by
  suffices B : ∀ m j : ℕ, j+m = J → ∀ p, Valid j p →
      (KP W w (mk f j p) : ℝ) ≤ A*(W.s/2^j)^2 by
    subst f
    rcases T with ⟨t,j,x,y⟩
    have hj' : j ≤ J := hj
    exact B (J-j) j (by omega) (x,y) (mem_tilesAt_D.mp ht).2
  intro m
  induction m with
  | zero => intro j e; rw [Nat.add_zero] at e;subst j;exact h
  | succ m ih =>
    intro j e p hp
    unfold mk
    rw [KP_kids hw, Nat.cast_sum]
    refine (sum_le_sum (s:=univ) (fun i _ => ih (j+1) (by omega) (kid p i) (hp.child i))).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ]
    norm_num;ring_nf;exact le_rfl

theorem mobile_up {W₀' : Word} (hw : W.OnLattice)
    (h : ∀ p, Valid J p → Mobile ((mk f J p).sites W) W₀')
    (hj : T.j ≤ J) (ht : T ∈ tilesAt T.j) (he : T.f = f) :
    Mobile (T.sites W) W₀' := by
  suffices B : ∀ m j : ℕ, j+m = J → ∀ p, Valid j p → Mobile ((mk f j p).sites W) W₀' by
    subst f
    rcases T with ⟨t,j,x,y⟩
    have hj' : j ≤ J := hj
    exact B (J-j) j (by omega) (x,y) (mem_tilesAt_D.mp ht).2
  intro m
  induction m with
  | zero => intro j e; rw [Nat.add_zero] at e;subst j;exact h
  | succ m ih =>
    intro j e p hp
    refine mob_mono ?_ (ih (j+1) (by omega) (kid p 0) (hp.child 0))
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    apply mem_filter.mpr
    refine ⟨h₁,?_⟩
    unfold mk
    rw [(kids_partition hw f j p).1]
    exact Set.mem_iUnion.mpr ⟨0,h₂⟩

end FH.C8
#print axioms FH.C8.count_up


