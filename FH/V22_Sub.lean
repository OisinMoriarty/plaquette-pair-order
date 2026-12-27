/- Along subsequences, preserve the density, mode, witness losses and all price-conditional lower laws. -/
import FH.V22_Tests
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd}  {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ}
   {L : FluxSys} {s : ℕ → ℕ} {y N : ℝ}

theorem sub_mode (h : md.Ok q₀ ℓ cs ws gg) (s : ℕ → ℕ) :
    md.Ok q₀ ℓ (cs ∘ s) (ws ∘ s) (gg ∘ s) := by
  cases md
  · exact fun n => h (s n)
  · exact ⟨h.1,fun n => h.2 (s n)⟩
  · exact ⟨h.1,fun n => h.2 (s n)⟩
  · exact fun n => h (s n)

theorem Run.sub (a : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (hs : StrictMono s) :
    Run rk Y Df0 kmax cq Cq (cs ∘ s) (ws ∘ s) (es ∘ s) q q₀ ℓ md (gg ∘ s) := by
  have r := a.normal
  refine ⟨⟨FH.U.Y.sqvSub r.sq hs,fun n => r.rng _,fun n => r.ok _,fun n => r.capb _,
    fun n => r.evm _,r.lim.comp hs.tendsto_atTop,sub_mode r.gauge s,fun n => r.small _⟩,
    a.positive,a.nonzero,?_,fun n => a.lower _,a.density,sub_sharp a.sharp hs,
    sub_tasks a.tasks hs,fun n => a.fails _⟩
  exact a.cases.imp (fun t n => t _) (fun t n => t _)

structure Regular (cs : ℕ → Case) : Prop where
  large : ∀ n, 1 < (cs n).D
  broad : ∀ n, Broad (cs n)
  openSide : ∀ n, ¬Screened (cs n).P (cs n).H (cs n).D

theorem Regular.sub (v : Regular cs) (s : ℕ → ℕ) : Regular (cs ∘ s) :=
  ⟨fun _ => v.large _,fun _ => v.broad _,fun _ => v.openSide _⟩

theorem Run.regular (hf : X.Ok)
    (a : Run rk (XF X Cs ps) Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) :
    ∃ s, StrictMono s ∧ Regular (cs ∘ s) := by
  have t := a.normal.sq.old
  obtain ⟨m,u⟩ := eventually_atTop.mp ((t.top.eventually_gt_atTop 1).and
    (broad hf t a.normal.lim a.nonzero))
  refine ⟨fun n => n+m,fun _ _ h => Nat.add_lt_add_right h _,
    fun n => (u _ (Nat.le_add_left _ _)).1,fun n => (u _ (Nat.le_add_left _ _)).2,?_⟩
  intro n
  dsimp only [Function.comp_apply]
  have p := u (n+m) (Nat.le_add_left _ _)
  by_cases r : (cs (n+m)).H = ⊤
  · rw [r];exact not_le_of_gt ENNReal.ofReal_lt_top
  exact (QG.SH.Gauge.high hf (t.pri _).same p.1 r (p.2.trans (t.rate _).2)).test _
    (one_pos.trans p.1) le_rfl

#print axioms Run.sub
#print axioms Run.regular
end FH.V22
