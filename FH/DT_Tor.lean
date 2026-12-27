/-
FH.DT_Tor. The total potential of a closed history in the format of Part D,
computed with the prefix and the lift of Part G. A wrapping move is unwrapped
before lifting. On valid lists this gives the exact integrand of Part G.
-/
import FH.DT_Box
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal

/-- Recover the original neighbour of a move crossing a seam. -/
def unwrap (m : ℕ) : List Unit1 → List Unit1
  | [u,v] => [u, ⟨if FHG.redT m (nbr u.x true) = v.x then nbr u.x true else nbr u.x false, v.a, v.a'⟩]
  | L => L

def decode (m : ℕ) (l : List Timed) : List Timed :=
  l.map fun b => ⟨b.t, unwrap m b.us, b.pin⟩

theorem unwrap_units {m : ℕ} (hm : 2 ≤ m) {e : FreeEvent} (h : Mv m e) :
    unwrap m (FHG.tunits m e) = e.units := by
  obtain ⟨x, o, a, b, a', b', rfl, hx, -⟩ := h
  have hn : FHG.redT m (nbr x true) ≠ FHG.redT m (nbr x false) := by
    intro h
    apply nbr_red hm x true
    refine Prod.ext ?_ ?_
    · have h1 := congrArg Prod.fst h.symm; exact h1
    · rfl
  have hr : FHG.redT m x = x := bx_red hx
  cases o <;> simp only [FHG.tunits, FreeEvent.units, List.map_cons, List.map_nil, unwrap, hr, if_neg hn, if_true]

theorem decode_bT {m n : ℕ} (hm : 2 ≤ m) (ts : Fin n → ℝ) {ev : Fin n → FreeEvent} (h : ∀ i, Mv m (ev i)) :
    decode m (bT m ts ev) = b0 ts ev := by
  unfold decode bT b0
  rw [List.map_ofFn]
  exact congrArg _ (funext fun i => by simp only [Function.comp_apply, unwrap_units hm (h i)])

theorem decode_timed {m n : ℕ} (hm : 2 ≤ m) (w : Word) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (mo : StrictMono ts) (h : ∀ i, Mv m (ev i)) : decode m ((tH w ts ev).timed m) = b0 ts ev := by
  rw [timed_bT mo h, decode_bT hm ts h]

/-- A torus potential for the kernels of Part D obtained from the prefix of Part G. -/
def tor (Φp : State → ℕ → FHG.MPot) (S : State) (m : ℕ) (h : History) : ℝ :=
  FHG.PhiT (Φp S m) m m (wp m h.w) (decode m h.acts) []

theorem tor_eq (Φp : State → ℕ → FHG.MPot) (S : State) {m n : ℕ} (hm : 2 ≤ m) (w : Word)
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (mo : StrictMono ts) (h : ∀ i, Mv m (ev i)) :
    tor Φp S m ⟨w, (tH w ts ev).timed m⟩ = FHG.PhiT (Φp S m) m m (wp m w) (b0 ts ev) [] := by
  simp only [tor, decode_timed hm w mo h]
end FH.DT
#print axioms FH.DT.tor_eq
