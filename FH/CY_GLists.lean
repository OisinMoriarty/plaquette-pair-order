/-
The actual torus history and its shifted exterior have matching wall action lists.
-/
import FH.CY_GTranspose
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
variable {a₀ : V3} {v : Cv8} {u r : ℝ}

open FHG (Node pt shNode anchorG liftWindow)
open FHG.Anchor (Inner Copy Index keys ix label)
variable {Q : Box}

open FH.HX.Sh
variable {V : CbB d J} {δ : ℤ} {c c' : Copy} {q₀ : Site} {b : Bool}
  {α β α' β' : Letter} {e : FreeEvent}

attribute [local irreducible] FHG.cps

theorem projected (G : Finset (MkB d J)) (Γ : FHG.Graph) (w : PA.KT d)
    (ht : ts ∈ Simp n J) (ev : Fin n → EvT d) (hn : Nest V.1 Q)
    (hp : Periodic d J z δ) (hw : Inner d J Q) :
    let A := shift z δ Q
    (rcB A (extC A (hc (unB G) w ev ts) G)).acts.Perm
      ((FHG.halves Q (trial d J w Γ ts ev).liftFl).map (move z δ)) := by
  dsimp only
  rw [slips,expand]
  unfold hc
  rw [acs_mkH']
  refine ((skt_pm _).flatMap_right _).trans ?_
  have hm : (unB G).flatMap (slip (shift z δ Q) J) = [] :=
    List.flatMap_eq_nil_iff.mpr fun _ h => slip_mark _ h
  rw [List.flatMap_append,hm,List.append_nil,List.ofFn_eq_map,List.flatMap_map]
  refine List.Perm.trans (List.Perm.of_eq ?_)
    ((transpose (List.finRange n) keys (fun i => visible Q d J (ts i) (ev i).1)).map (move z δ))
  rw [List.map_flatMap]
  exact List.flatMap_congr fun i _ => all_halves (ev i) hn hp (ht.1 i) hw

theorem walls_actions (hD : Diagram G) (h : Fine G l) (hs : Separated G a₀ r)
    (hr : 3000 ≤ r) (hp : 200*r ≤ min (d:ℝ) J)
    (hu : u ∈ Set.Icc r (2*r)) {y : V3} (hy : y ∈ FHG.cubeS (1/8) u) (ph : Phase)
    (rk : FHG.RankRule) (ht : ts ∈ Simp n J) (w : PA.KT d) (ev : Fin n → EvT d)
    (hz : Periodic d J z δ) :
    let Q := FHG.cand ph (inside d J a₀) u y
    let A := shift z δ Q
    (rcB A (extC A (hc (unB G) w ev ts) G)).acts.Perm
      (((trial d J w (tour l) ts ev).rec' rk Q).acts.map (move z δ)) := by
  dsimp only
  have hn := tb_cand ph (inside d J a₀) (show 0 < r by linarith) hu.1 hu.2 hy
  obtain ⟨V,hV⟩ := room_around hr hp hn
  have he := caps_empty hD h hs hr hp hu hy ph rk
  have hl : FHG.capsOf rk (FHG.cand ph (inside d J a₀) u y)
      (FHG.liftG (trial d J w (tour l) ts ev).d (trial d J w (tour l) ts ev).J
        (trial d J w (tour l) ts ev).G) = [] := he
  simp only [FHG.THist.rec',hl,List.append_nil]
  exact projected G (tour l) w ht ev hV hz (inner_flag _ hr hp hu hy ph)

#print axioms walls_actions
end FH.CY.GT
