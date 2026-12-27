/-
The torus trial tests transfer to the genuine exterior at every phase and almost every placement.
-/
import FH.CY_GReadWord
import FH.CY_GMaj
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

open FHG (winS shU liftH)
open FH.R4 (En UV Nice shE)
variable {A₀ A₁ : Timed} {p₀ p₁ : Unit1}

variable {rk : FHG.RankRule}

theorem wall_words (hD : Diagram G) (h : Fine G l)
    (k : Can J (hc (unB G) w ev ts)) (hC : cls J (hc (unB G) w ev ts))
    (hn : Nest V.1 Q) (hp : Periodic d J z δ) (hw : Inner d J Q)
    (hy : Typical Q J (hc (unB G) w ev ts)) (rk : FHG.RankRule) :
    let l₀ := (trial d J w (tour l) ts ev).rec' rk Q
    let B := shift z δ Q
    let m := rcB B (extC B (hc (unB G) w ev ts) G)
    same Q z l₀.wlo m.wlo ∧ same Q z l₀.whi m.whi := by
  dsimp only
  have hx (x : Site) (hx : x ∈ Q.sites) := (hn.spatial hp (hn.sub hx)).mpr hx
  have hq : Q.t0 ≤ Q.t1 := hn.ends.2.1.le
  constructor
  · intro x h₁
    rw [lo _ ((FH.RiskH.Translate.site _).mpr h₁),hp.spatial]
    simp only [extC,if_pos (hx x h₁)]
    change vl _ _ (md J (Q.t0 + δ)) = _
    rw [hp.reduce]
    exact (trial_word (tour_ok hD h).1 (prescribed_perm h) (width V).2.2 k hC
      (window_site hw h₁) (frame_time hw h₁ ⟨le_rfl,hq⟩)).symm
  intro x h₁
  rw [hi _ ((FH.RiskH.Translate.site _).mpr h₁),hp.spatial]
  simp only [extC,if_pos (hx x h₁)]
  rw [t1_add,mdR_eq (by rw [hp.reduce];exact hy.2.1),hp.reduce]
  refine Eq.trans ?_ (trial_word (tour_ok hD h).1 (prescribed_perm h) (width V).2.2 k hC
    (window_site hw h₁) (frame_time hw h₁ ⟨hq,le_rfl⟩)).symm
  exact (vl_pre le_rfl (fun i h₁ h₂ => (hy.2.2 i (le_antisymm h₁ h₂)).elim)).symm

theorem wall_law (rk : FHG.RankRule) (P : Params) (g : ℝ) : WallLaw rk P g d J := by
  intro G l hD h w n ev ts ht k hC a r hr hp hs v
  let b := inside d J a
  let p := moved d a v
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hpos : 0 < u := by linarith [hu.1]
  filter_upwards [ae_restrict_mem (cube_meas u),
    typical J (hc (unB G) w ev ts) p b u hpos] with y hy hm
  intro had
  have hb := tb_cand p b (by linarith : 0 < r) hu.1 hu.2 hy
  obtain ⟨V,hV⟩ := room_around hr hp hb
  have hw := inner_flag a hr hp hu hy p
  have hz := offset_per (d:=d) (J:=J) a
  obtain ⟨h₁,h₂⟩ := wall_words hD h k hC hV hz hw hm rk
  have h₃ := walls_actions hD h hs hr hp hu hy p rk ht w ev hz
  let Q := FHG.cand p b u y
  let B := shift (offset d a) (drops J a.2.2) Q
  have H : Related Q (offset d a) (drops J a.2.2)
      ((trial d J w (tour l) ts ev).rec' rk Q)
      (rcB B (extC B (hc (unB G) w ev ts) G)) := ⟨h₁,h₂,h₃⟩
  dsimp only
  rw [← shifted d J a v u y]
  exact H.admitted had

#print axioms wall_law
end FH.CY.GT
