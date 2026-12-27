import FH.R22_CatalogHit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
structure Complete (c : Case) (w : Wit) (fl : FreeList) (J : Vec → Vec) (ε : ℝ) : Prop where
  thick : H22.Thick w.Q
  eq : w.Q.s = c.D
  bound : ∀ (o : Fin 3) (p : Pos) (m a b : ℕ) (hb : 0 < b),
    Nested w.Q (brick p m a b hb) → Controlled c w fl J ε o (brick p m a b hb)

theorem complete (h : Series rk cs ws es n U Z) (v : Represents cs ws U J) (e : 0 < ε) :
    ∀ᶠ w in (U : Filter Trial), Complete (cs w.1) (ws w.1) w.2 J ε := by
  have p := (eventually_all_finset (Finset.univ : Finset (Fin 3))).mpr
    (fun o _ => control h v (shelves h) (fun _ => boxOf) e o)
  filter_upwards [p,h.selected.top.eventually (h.data.top.eventually_ge_atTop 256)]
    with w y d
  obtain ⟨r,b⟩ := h.cube w.1
  have q : H22.Thick (ws w.1).Q := ⟨r,by rw [b];exact d⟩
  refine ⟨q,b,?_⟩
  intro o x m a l hl t
  have f := y o (Finset.mem_univ _) (x,m,a,l) (contains hl q b t)
  simpa only [boxOf,max_eq_right (show 1 ≤ l by omega),t,forall_const] using f

#print axioms complete
end FH.R22
