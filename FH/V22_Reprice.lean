/- Changing the bookkeeping value B has no effect on the kernel or extra-flag probability. -/
import FH.V22_Normal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

theorem with_price (h : FH.U.Fails rk Y c w f) (A : ℝ) :
    FH.U.Fails rk Y c (w.withB A) f :=
  ⟨h.cube,h.fld,h.adm,h.ext,h.graph,h.ch,h.flags,h.extra,h.ev,h.big⟩

theorem reindex (B : ℕ → ℝ) (N : ℕ)
    (h : Finishes rk (fun n => cs (n+N))
      (fun n => (ws (n+N)).withB (B n)) (fun n => es (n+N))) :
    Finishes rk cs ws es := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  refine eventually_atTop.mpr ⟨m+N,?_⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show m+N+j = m+j+N by omega]
  exact hm (m+j) (Nat.le_add_right ..)

#print axioms with_price
#print axioms reindex
end FH.V22
