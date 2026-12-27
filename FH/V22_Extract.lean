/- Actual E.13 and E.15(1), at the same boundary traces used by Parts D and F. -/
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

theorem extract (s : 0 < σ) (t : σ < 1) : ∃ N > 0, Extract σ N := by
  obtain ⟨C,p,e⟩ := FHE.F_E_13 FHE.Sob_proof
    (FHE.E13fun_of FHE.Sob_proof FHE.E_12_proof) s t
  refine ⟨C * Real.sqrt 1,by positivity,?_⟩
  intro rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg r y h v
  subst σ
  have a := r.normal.sq.old
  have b : ∀ᶠ n in atTop, 0 < (cs n).a :=
    Eventually.of_forall fun n => amp_pos _ _ (one_pos.trans (v.large n))
  obtain ⟨u,hU,L,l,m,x,d⟩ := e 1 (fun n => (cs n).a)
    (fun n => lastLevel (cs n).P.B (cs n).D) (fun n => wallTrace (cs n) (ws n)) zero_le_one
    b (FH.U.hyp_a a y) (FH.U.lastLevel_top a y)
    (Eventually.of_forall (wall_level r v)) (wall_add r)
  exact ⟨u,hU,L,fun f j k1 k2 p q => l ⟨f,j,k1,k2⟩ p q,m,by
    rw [Function.comp_apply,(a.pri (u 0)).same.2.2.1];exact x,d⟩

theorem Trace.cost (h : Trace cs ws L N) (p : 0 < N) (a : QOk q cq Cq) (ℓ : ℝ≥0∞) :
    Cost q ℓ L ≠ ⊤ := by
  obtain ⟨_,_,b⟩ := FHE.F_E_15_1 FHE.Sob_proof
    (FHE.E_15_1_of FHE.Sob_proof FHE.E_11_proof FHE.E_15_3_proof)
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b q cq Cq a L N p.le h.add h.dual ℓ)

#print axioms extract
#print axioms Trace.cost
end FH.V22
