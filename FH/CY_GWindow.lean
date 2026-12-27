/-
Every actual lifted incidence on a trial box is the translated endpoint in the cover.
-/
import FH.CY_GLocated
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ b₀ : V3} {v : Cv8} {u r : ℝ}

open FHG (Node pt shNode anchorG liftWindow)
open FHG.Anchor (Inner Copy Index keys ix label)
variable {Q : Box}

attribute [local irreducible] FHG.cps

omit [NeZero d] [NeZero J] in
theorem at_copy (h : FHG.GraphOkT d J Γ) (hu : Inner d J Q) (c : Copy) (i : Fin Γ.N) :
    ((liftWindow d J Γ).node (ix Γ c i)).In Q ↔ (shNode d J c (Γ.node i)).In Q := by
  rw [FHG.Anchor.at_index]
  split
  · rfl
  rename_i hn
  constructor
  · intro hd
    have h' : (100:ℤ)*d < 2*d := (hu _ hd).1.2
    omega
  exact fun hs => (hn (FHG.Anchor.in_two (FHG.Anchor.inside h hu hs))).elim

omit [NeZero d] [NeZero J] in
theorem copy_space (d : ℕ) (x m : ℤ) :
    ((x%d : ℤ):ℝ) + ((m+x/(d:ℤ):ℤ):ℝ)*d = (x:ℝ) + m*d := by
  have h : x % (d:ℤ) + (m + x/(d:ℤ))*(d:ℤ) = x + m*(d:ℤ) := by
    have := Int.emod_add_mul_ediv x d
    linarith
  exact_mod_cast h

omit [NeZero d] in
theorem copy_time (m : ℤ) {u y : ℝ} (hy : 0 ≤ y ∧ y < J)
    (ht : ∃ k : ℤ, u = y + k*J) :
    y + ((m+⌊u / (J:ℝ)⌋:ℤ):ℝ)*J = u + m*J := by
  obtain ⟨k,rfl⟩ := ht
  have hp : (0:ℝ) < J := Nat.cast_pos.mpr (NeZero.pos J)
  have h : ⌊(y + k*J) / (J:ℝ)⌋ = k := Int.floor_eq_iff.mpr
    ⟨(le_div_iff₀ hp).mpr (by linarith),(div_lt_iff₀ hp).mpr (by linarith)⟩
  rw [h,Int.cast_add]
  ring

omit [NeZero d] in
theorem at_point (c : Copy) (p : Site × ℝ) {v : FHG.Node}
    (hy : 0 ≤ v.time ∧ v.time < J)
    (hx : redT d p.1 = v.site) (ht : ∃ k : ℤ, p.2 = v.time + k*J) :
    FHG.pt (shNode d J (c + FHG.Anchor.offset d J p) v) =
    translateV d J (p.1.1,p.1.2,p.2) c := by
  rw [copy_point]
  simp only [translateV,FHG.pt,← hx,redT,Prod.fst_add,Prod.snd_add,FHG.Anchor.offset]
  exact Prod.ext (copy_space _ _ _) (Prod.ext (copy_space _ _ _) (copy_time _ hy ht))

omit [NeZero d] in
theorem close_step (h : FHG.GraphOkT d J Γ) (i : Fin Γ.E) (c : Copy) :
    let e := Γ.edge i
    let a := shNode d J (c + FHG.Anchor.offset d J e.tl₀) (Γ.node e.tl)
    let b := shNode d J (c + FHG.Anchor.offset d J e.hd₀) (Γ.node e.hd)
    FHG.pt a ∈ FHG.Q3 (FHG.pt b) 4 := by
  obtain ⟨hx,hy,ht,hu⟩ := h.ends i
  obtain ⟨ha,hb,hc⟩ := incident (h.kind i)
  dsimp only
  rw [at_point c _ (h.dom _).2 hx ht,at_point c _ (h.dom _).2 hy hu]
  simp only [FHG.Q3,Set.mem_setOf_eq,translateV,add_sub_add_right_eq_sub]
  exact ⟨ha.trans (by norm_num),hb.trans (by norm_num),hc.trans (by norm_num)⟩

#print axioms close_step
end FH.CY.GT
