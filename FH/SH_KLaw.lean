/-
  The marked witness as an actual normalized law with the observer over the uncapped wall.
-/
import FH.SH_IReady
import FH.SH_UNormalize
import FH.SH_HConserve
import FH.FM8_First
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.MF FH.QG.SH.MF.Tr
variable {α ε A M R r σ : ℝ} {ι : Type} {S : Finset Pos}

def density (rk : RankRule) (c : Case) (w : Wit) (fl : FreeList) :=
  fee w * (value c w c.g fl * (votes rk c w c.H fl * w.ev fl))

def watch (c : Case) (w : Wit) : Observer := ⟨c.P,w.Q,w.G,strip w.wall⟩

abbrev Sample (rk : RankRule) (c : Case) (w : Wit) :=
  Law w.Q (density rk c w) (w.mass rk c (fun _ => 1))

theorem density_meas (hm : U.MeasOk rk) (hp : U.PotOkM c.P.ε₀ c.Φ)
    (he : FM w.ev) : FM (density rk c w) := by
  intro k ev
  have hf : Measurable fun ts : Fin k → ℝ =>
      (w.Fl.map fun F => F.prob rk c.P c.H (w.h ⟨k,ts,ev⟩)).prod := by
    induction w.Fl with
    | nil => simp
    | cons F L ih =>
      simp only [List.map_cons,List.prod_cons]
      exact (U.prob_meas hm _ _ F _ _ _ k ev).mul ih
  exact measurable_const.mul ((measurable_const.mul (hm.wt c w hp k ev)).mul (hf.mul (he k ev)))

theorem density_eq (rk : RankRule) (c : Case) (w : Wit) (f : FreeList → ℝ≥0∞) :
    weigh w.Q (density rk c w) f = w.mass rk c f := by
  rw [Gauge.mass_eq,weigh,←bill_mul _ _ (show fee w ≠ ⊤ from ENNReal.ofReal_ne_top)]
  simp only [density,mul_assoc]

theorem sample (hm : U.MeasOk rk) (hp : U.PotOkM c.P.ε₀ c.Φ) (he : FM w.ev)
    (h : FM8.Controlled rk c w M) : Sample rk c w :=
  ⟨density_meas hm hp he,density_eq _ _ _ _,h.pos,h.fin⟩

theorem Sample.eq (h : Sample rk c w) (f : FreeList → ℝ≥0∞) : h.mean.E f = w.E rk c f :=
  congrArg (· / _) (density_eq _ _ _ _)

theorem Sample.honest (h : Sample rk c w) (hw : U.WitOk rk w c Cb) :
    Honest h.mean (watch c w) := by
  have ok (fl : FreeList) (hl : h.mean.live fl) : piece c w c.g fl ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul hl.2))
  refine ⟨hw.graph.toGraphOk,fun a ha => (strip_wall hw a ha).2,?_,?_⟩
  · exact fun fl hl => (FH.Fin.weight_ne (ok fl hl)).1
  · intro fl hl
    obtain ⟨v,hv,-⟩ := (FH.Fin.weight_ne (ok fl hl)).2.1
    refine ⟨v,?_⟩
    change run (allActs (presG w.Q (strip w.wall) w.G) fl.2.1 fl.2.2) w.wall.wlo = some v
    rwa [strip_pres]

#print axioms sample
#print axioms Sample.eq
#print axioms Sample.honest
end FH.QG.SH.Gauge
