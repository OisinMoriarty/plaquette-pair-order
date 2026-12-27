import FH.S22_Prism
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
def patch (Q : Box) (o) (hd : 0 < d) (a) (hb : 0 < b) (p : Pos) :=
  R22.inner Q (prism o p hd a hb)

structure Over (Q : Box) (S : Finset Pos) (o : Fin 3) (hd : 0 < d)
    (a : ℕ) (hb : 0 < b) (x : Vec) (s : ℝ) : Prop where
  nested : ∀ p ∈ S, Nested Q (prism o p hd a hb)
  sub : ∀ p ∈ S, patch Q o hd a hb p ⊆ FHE.Qs s x

theorem overlap (Q : Box) (h : H22.Thick Q) (S : Finset Pos) (o : Fin 3)
    (hd : 0 < d) (a : ℕ) (hb : 0 < b) (y : Vec) :
    (S.filter fun p => y ∈ patch Q o hd a hb p).card ≤ d*a*b := by
  rw [←grid_card (0:Pos)]
  refine Finset.card_le_card_of_injOn
    (fun p => rot o (slot (atHome Q y) - shiftZ o)-p) ?_ ?_
  · intro p m
    have e := (Finset.mem_filter.mp m).2
    exact (prism_mem hd hb).mp (home_mem h e)
  · exact fun i _ j _ eq => sub_right_inj.mp eq

theorem patch_meas (Q : Box) (o) (hd : 0 < d) (a) (hb : 0 < b) (p) :
    MeasurableSet (patch Q o hd a hb p) := measure_inner _ _

#print axioms overlap
end FH.S22
