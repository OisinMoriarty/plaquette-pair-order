/-
Only the tests kept by the partition have to agree with the local
history in the receiving slot. The two kinds of tests can overlap.
-/
import FH.P84R_Bundle
import FH.P84R_Close
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J ℓ j : ℕ} {ρ δ : ℝ} {w : World}
    {e : FHG.Flag} {R Fl : List FHG.Flag}

namespace Pick
variable (p : Pick P L J ℓ ρ R)

theorem receive {g : FHG.Flag → ℝ≥0∞} {f : ℕ → FHG.Flag → ℝ≥0∞}
    {shift : FHG.Flag → FHG.Flag} (d : 0 < δ) (u : δ < 1)
    (bound : ∀ e, g e ≤ 1)
    (z : ∀ e ∈ Fl.map shift, p.slot δ e ∈ p.marks δ)
    (extra : ∀ j ∈ p.marks δ, ∀ e, p.event j = some e → g e ≤ f j e)
    (row : ∀ j ∈ p.marks δ, ∀ e ∈ Fl, shift e ∈ p.row δ (Fl.map shift) j →
      g e ≤ f j (shift e)) :
    ((Fl++R).map g).prod ≤
      ∏ j ∈ p.marks δ, ((p.bundle δ (Fl.map shift) j).map (f j)).prod := by
  have a : ∀ j ∈ p.marks δ, ((p.event j).toList.map g).prod ≤
      ((p.event j).toList.map (f j)).prod := by
    intro j h
    cases r : p.event j with
    | none => exact le_rfl
    | some e => simpa using extra j h e r
  let keep := Fl.filter (p.included δ ∘ shift)
  have b : ∀ j ∈ p.marks δ, ((bin (p.slot δ ∘ shift) keep j).map g).prod ≤
      ((p.row δ (Fl.map shift) j).map (f j)).prod := by
    intro j h
    let lane := bin (p.slot δ ∘ shift) keep j
    have q : p.row δ (Fl.map shift) j = lane.map shift := by
      simp only [Pick.row,Pick.keep,bin,List.filter_map]
      rfl
    rw [q,List.map_map]
    have t : ∀ xs : List FHG.Flag, (∀ e ∈ xs, g e ≤ f j (shift e)) →
        (xs.map g).prod ≤ (xs.map (f j ∘ shift)).prod := by
      intro xs k
      induction xs with
      | nil => exact le_rfl
      | cons x xs ih =>
        exact mul_le_mul' (k _ List.mem_cons_self) (ih fun _ m => k _ (List.mem_cons_of_mem _ m))
    refine t lane (fun e m => row _ h e
      (List.mem_filter.mp (bin_mem.mp m).1).1 ?_)
    rw [q]
    exact List.mem_map_of_mem m
  simp only [((p.bundle_perm δ (Fl.map shift) _).map _).prod_eq,List.map_append,List.prod_append]
  rw [Finset.prod_mul_distrib,mul_comm]
  refine mul_le_mul' ((pick_loss g R bound p.group).trans ?_) ?_
  · rw [← p.event_prod d u g]
    exact Finset.prod_le_prod' a
  refine (filter_loss g Fl bound (p.included δ ∘ shift)).trans ?_
  change (keep.map g).prod ≤ _
  rw [← bin_prod (p.slot δ ∘ shift) keep (p.marks δ) (fun e m =>
    z _ (List.mem_map_of_mem (List.mem_filter.mp m).1)) g]
  exact Finset.prod_le_prod' b
end Pick

namespace Stage
variable (a : Stage w) (p : Pick w.P w.L w.J ℓ w.ρ a.R)

def packet (δ : ℝ) (j : ℕ) := p.bundle δ (a.state.batch p δ) j

theorem price_identity (t : a.state.Terminal) (δ : ℝ) :
    w.price a.G.E a.Fl = -(w.Λ*a.G.E) +
      premium (p.lost δ (a.state.batch p δ)) +
      ∑ j ∈ p.marks δ, dispensed (a.packet p δ j) := by
  have c := (a.state.situated p t.1 δ).cost_eq
  rw [a.state.batch_premium p δ] at c
  unfold World.price
  rw [show premium a.Fl = _ from c]
  unfold packet
  ring

theorem packet_le (t : a.state.Terminal) (d : 0 < δ) (u : δ < 1)
    (h : FHG.THist) (f : ℕ → FHG.Flag → ℝ≥0∞)
    (extra : ∀ j ∈ p.marks δ, ∀ e, p.event j = some e →
      P84T.probe a.A a.N w.P ⊤ e h ≤ f j e)
    (row : ∀ j ∈ p.marks δ, ∀ e ∈ a.Fl,
      routed w.L w.J p.A δ e ∈ p.row δ (a.state.batch p δ) j →
      P84T.probe a.A a.N w.P ⊤ e h ≤ f j (routed w.L w.J p.A δ e)) :
    P84T.probes a.A a.N w.P ⊤ (a.Fl++a.R) h ≤
      ∏ j ∈ p.marks δ, ((a.packet p δ j).map (f j)).prod :=
  p.receive (Fl:=a.Fl) (shift:=routed w.L w.J p.A δ) d u (fun _ => P84T.probe_le)
    (a.state.situated p t.1 δ).mark extra row

#print axioms Pick.receive
#print axioms price_identity
#print axioms packet_le
end Stage
end FH.P84R
