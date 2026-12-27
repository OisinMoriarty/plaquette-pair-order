/-
No prescribed edge crosses a trial wall, including any lifted copy and winding edge.
-/
import FH.CY_GWindow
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

theorem neighbor (h : Supported G Γ) (hs : Separated G a₀ r)
    (hr : 3000 ≤ r) (hc : dP d J b₀ a₀ ≤ 0) (ht : Tb b₀ r Q)
    (hp : 200*r ≤ min (d:ℝ) J) {i : Fin Γ.N} {v : FHG.Node}
    (he : FHG.pt (Γ.node i) ∈ FHG.Q3 (FHG.pt v) 4)
    (hi : (Γ.node i).In Q) : v.In Q := by
  obtain ⟨hd,hJ⟩ := le_min_iff.mp hp
  obtain ⟨hx,hy,ht'⟩ := outer_node hr ht hi
  obtain ⟨u',v',w'⟩ := he
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (supported_in h hs hr hc ht hi)
  obtain ⟨h₃,h₄⟩ := max_le_iff.mp h₂
  exact inner_node hr ht ⟨step_axis hr hd hx u' h₁,
    step_axis hr hd hy v' h₃,step_axis hr hJ ht' w' h₄⟩

theorem free_step (hg : FHG.GraphOkT d J Γ) (h : Supported G Γ) (hs : Separated G a₀ r)
    (hr : 3000 ≤ r) (hc : dP d J b₀ a₀ ≤ 0) (ht : Tb b₀ r Q)
    (hp : 200*r ≤ min (d:ℝ) J) (hu : Inner d J Q) (i : Fin Γ.E) (j : Index) :
    ¬ FHG.Crossing Q (liftWindow d J Γ) (label Γ j i) := by
  obtain ⟨h₁,h₂,_⟩ := FHG.Anchor.step_pair d J Γ j i
  intro he
  apply he
  rw [h₁,h₂,at_copy hg hu,at_copy hg hu]
  have short := close_step hg i (keys.get j)
  exact ⟨neighbor (copied_support h _) hs hr hc ht hp (i:=(Γ.edge i).tl) short,
    neighbor (copied_support h _) hs hr hc ht hp (i:=(Γ.edge i).hd) (swap4 short)⟩

theorem inner_flag (a : V3) (hr : 3000 ≤ r) (hp : 200*r ≤ min (d:ℝ) J)
    (hu : u ∈ Set.Icc r (2*r)) {z : V3} (hz : z ∈ FHG.cubeS (1/8) u) (ph : Phase) :
    Inner d J (FHG.cand ph (inside d J a) u z) := by
  have h : Ready d J r r (fun _ : Fin 1 => a) (fun _ => r) :=
    ⟨fun _ => ⟨le_rfl,le_rfl⟩,fun _ => hr,fun _ => hp,
      fun i j hij => (hij (Subsingleton.elim _ _)).elim⟩
  let v : Fin 1 → Cv8 := fun _ => Classical.arbitrary _
  have hm : unitFlag (inside d J a) r (moved d a (v 0)) ∈
      probes d J (fun _ : Fin 1 => a) (fun _ => r) v :=
    List.mem_ofFn.mpr ⟨0,rfl⟩
  exact FHG.Anchor.placed (h.flags v) hm (by change 256 ≤ r;linarith) hu hz ph

theorem caps_empty (hD : Diagram G) (h : Fine G l) (hs : Separated G a₀ r)
    (hr : 3000 ≤ r) (hp : 200*r ≤ min (d:ℝ) J)
    (hu : u ∈ Set.Icc r (2*r)) {z : V3} (hz : z ∈ FHG.cubeS (1/8) u) (ph : Phase)
    (rk : FHG.RankRule) :
    FHG.capsOf rk (FHG.cand ph (inside d J a₀) u z) (FHG.liftG d J (tour l)) = [] := by
  have hc : dP d J (inside d J a₀) a₀ ≤ 0 := by
    simpa [translateV] using (over_zero (d:=d) (J:=J) a₀ 0)
  have ht := tb_cand ph (inside d J a₀) (show 0 < r by linarith) hu.1 hu.2 hz
  have he : ∀ i, ¬ FHG.Crossing (FHG.cand ph (inside d J a₀) u z) (FHG.liftG d J (tour l)) i := by
    intro i
    obtain ⟨⟨j,k⟩,rfl⟩ := (@finProdFinEquiv keys.length (tour l).E).surjective i
    exact free_step (FHG.Anchor.ok_raw (tour_ok hD h).1) (tor_support h) hs hr hc ht hp
      (inner_flag _ hr hp hu hz _) k j
  simp [FHG.capsOf,he]

#print axioms caps_empty
end FH.CY.GT
