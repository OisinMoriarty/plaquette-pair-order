/-
The horizontal piece of each letter and the two-coordinate discrepancy
carried by its failed labels.
-/
import FH.Wire_Horizontal
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

open Matrix FH.P
variable {l : Lt (FHG.tor d)} {β α : Sl d → b.Λ} {j : Fin J}

def trueChange (b : SBas D) (α β : b.Λ) (s : ℤ) : Qty :=
  (b.nu' β - b.nu' α - s,swapBit b β - swapBit b α)

def proxy (a b : Letter) (s : ℤ) : Qty :=
  (b.n-a.n-s,b.par-a.par)

def excess (b : SBas D) (o : Option b.Λ) : Qty :=
  (Dfl b o,o.elim 0 (swapBit b))

theorem split_change (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
    (α β : b.Λ) (s : ℤ) :
    trueChange b α β s = proxy (b.prox α) (b.prox β) s +
      (excess b (mask (Y:=Ysy b ε hor d) β) - excess b (mask (Y:=Ysy b ε hor d) α)) := by
  have hp (i : b.Λ) : swapBit b i = (b.prox i).par +
      (mask (Y:=Ysy b ε hor d) i : Option b.Λ).elim 0 (swapBit b) := by
    change _ = _ + (if b.succ i then none else some i).elim 0 (swapBit b)
    by_cases hs : b.succ i = true
    · have he : ∃ a, b.lab a = i := of_decide_eq_true hs
      have hk : b.lab (b.prox i) = i := by unfold SBas.prox;rw [dif_pos he];exact he.choose_spec
      rw [if_pos hs,Option.elim_none,add_zero,← successful b,hk]
    · have hk : b.prox i = .e := dif_neg fun h => hs (decide_eq_true h)
      rw [if_neg hs,hk,Option.elim_some]
      exact (zero_add _).symm
  apply Prod.ext
  · simp only [trueChange,proxy,excess,Prod.fst_add,Prod.fst_sub]
    rw [nu_prox hD b ε hor (d:=d) β,nu_prox hD b ε hor (d:=d) α]
    abel
  · simp only [trueChange,proxy,excess,Prod.snd_add,Prod.snd_sub]
    rw [hp β,hp α];abel

theorem conn (hn : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0) :
    FH.PE.CnX (nbS d) (l.X D) := by
  rcases FH.PE.let_conn (D:=D) ε hor l with h|h
  · exact (hn (by rw [h];simp [sit])).elim
  · exact h

theorem horizontal (hD : D.Good)
    (off : ∀ x, x ∉ l.X D → α x = b.lab .e ∧ β x = b.lab .e)
    (hn : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0)
    (hG : ∀ x ∈ l.X D, MkB.ps x j ∈ G) :
    Route G ∅ (∑ x ∈ l.X D, atV (.ps x j : MkB d J) (trueChange b (α x) (β x) l.src))
      (flw d (l.X D) (changeN b l β α) + (l.X D).card - 1) := by
  have hcon := conn hn
  have hp : (∑ x ∈ l.X D, (swapBit b (β x) - swapBit b (α x))) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => by
      obtain ⟨h₁,h₂⟩ := off x hx;rw [h₁,h₂,sub_self]),Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (nonzero_swap hD b ε hor l hn)
  have hbit := parity_tree (d:=d) hcon hG (fun x => swapBit b (β x) - swapBit b (α x)) hp
  obtain ⟨φ,hi,hk,hf⟩ := flow hD off hn
  have hz := particle (d:=d) hi hG
  rw [hk] at hz
  refine (hz.add hbit).convert (Finset.empty_subset _) ?_ ?_
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hf x hx]
    simp only [atN,atS,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← map_add]
    congr 1
    exact Prod.ext (add_zero _) (zero_add _)
  · have hc := Finset.card_pos.mpr hcon.1
    omega
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.split_change
#print axioms FH.RiskH.Wire.horizontal

