/- The boundary total equals the normalized net charge, with its sign. -/
import FH.V22_Trace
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

theorem Trace.total (h : Trace cs ws L N)
    (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg) :
    Tendsto (fun n => ((ws n).m:ℝ) / ((cs n).a * (cs n).D^2)) atTop (𝓝 L.tot) := by
  have m : Tendsto (fun n => ∑ T ∈ tilesAt 0, wallTrace (cs n) (ws n) T) atTop (𝓝 L.tot) := by
    refine tendsto_finset_sum _ fun T hT => ?_
    obtain ⟨e,k,v⟩ := mem_tilesAt.mp hT
    exact h.lim T.f T.j T.k1 T.k2 (by rw [e];exact k) (by rw [e];exact v)
  refine m.congr fun n => ?_
  have a := (r.fails n).adm.2.1
  rw [Wit.m,netCount_eq_flux _ a.1 a.2.1,Finset.sum_div]
  rfl

theorem Run.full_top (r : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (v : Regular cs) (hy : FixOk Y) (a : ∀ n, (cs n).H = ⊤) :
    (∀ n, (cs n).Hact = ⊤) ∧ (∀ n, (ws n).m = 0) ∧ ℓ = ⊤ := by
  have u : ∀ n, (cs n).Hact = ⊤ := by
    intro n
    have d : 0 < (cs n).P.δ := by
      unfold Params.δ;rw [(r.normal.sq.old.pri n).same.2.2.1];linarith [hy.g11.1]
    exact hact_top (r.normal.sq.old.rate n) (v.large n) d (a n)
  refine ⟨u,fun n => (r.fails n).adm.2.1.2.2.1.2.2.2 (a n),?_⟩
  refine tendsto_nhds_unique r.normal.lim ((tendsto_const_nhds (x:=(⊤:ℝ≥0∞))).congr fun n => ?_)
  rw [Case.lam,u n,ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]

#print axioms Trace.total
#print axioms Run.full_top
end FH.V22
