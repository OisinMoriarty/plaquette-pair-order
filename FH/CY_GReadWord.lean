/-
The lifted spatial-temporal word agrees with the torus trajectory pointwise throughout the window.
-/
import FH.CY_GPartial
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

theorem Reads.lifted_word (h : Reads ω (reduced d L)) (hd : 2 ≤ d) (k : Can J ω)
    (hc : cls J ω) (hb : Bounded d L) (hz : winS d z) (ht : -(J:ℝ) ≤ t ∧ t ≤ 2*J) :
    let H := liftH d J (FHG.perW ω.1.2.1) L
    wordAt H.w H.acts t z = vl ω (tp d z) (md J t) := by
  have hd' : 0 < d := by omega
  have g := h.good hd k hb
  have n := g.nice hd' (h.all_chains hd k hc)
  have hn : ∀ x, ∃ out, chain (TV (FH.chron (liftH d J (FHG.perW ω.1.2.1) L).acts) x)
      ((liftH d J (FHG.perW ω.1.2.1) L).w x) = some out := by
    intro x
    rw [FH.R4.TV_chron (n.one _) (n.dst _) (n.srt _)]
    exact n.rn _
  dsimp only
  apply Option.some.inj
  rw [FH.R4.wordAt_site n.one n.dst hn,FH.R4.TV_chron (n.one _) (n.dst _) (n.srt _)]
  change chain (untilE t (TV (FH.chron (spread d J L)) z)) (FHG.perW ω.1.2.1 z) = _
  rw [g.exact_track hd' hz,← periodic_word hd' _ z,
    (g.range _).cover (h.all_chains hd k hc (redT d z)) ht]
  have hm := md_pos (J:=J) t
  rw [← h.word hd k hc _ hm.1 hm.2,FH.R4.wordAt_site (h.one hd k) (h.dst k)
    (fun x => ⟨_,h.all_chains hd k hc x⟩),base_tp]
  rfl

theorem trial_word (hg : FHG.GraphOkT d J Γ) (hp : (prescribed Γ).Perm ((unB G).map toTimed))
    (hd : 2 ≤ d) (k : Can J (hc (unB G) w ev ts)) (c : cls J (hc (unB G) w ev ts))
    (hz : winS d z) (ht : -(J:ℝ) ≤ t ∧ t ≤ 2*J) :
    let H := (trial d J w Γ ts ev).lift
    wordAt H.w H.acts t z = vl (hc (unB G) w ev ts) (tp d z) (md J t) := by
  have h : Reads (hc (unB G) w ev ts) (reduced d (trial d J w Γ ts ev).base) :=
    (trial_reduced hg).symm ▸ read_hc hp
  exact h.lifted_word (J:=J) hd k c (trial_bounds hg) hz ht

omit [NeZero d] [NeZero J] in
theorem window_site (hw : Inner d J Q) (hz : z ∈ Q.sites) : winS d z := by
  have ht : Q.t0 < Q.t0 + Q.len/2 ∧ Q.t0 + Q.len/2 < Q.t1 := by
    unfold Box.t1;constructor <;> linarith [Q.hlen]
  obtain ⟨hx,hy,_⟩ := hw (.phys z (Q.t0+Q.len/2) .e .e 0 none) ⟨hz,ht⟩
  simp only [FHG.Node.site] at hx hy
  exact ⟨by omega,by omega,by omega,by omega⟩

omit [NeZero d] [NeZero J] in
theorem frame_time (hw : Inner d J Q) (hz : z ∈ Q.sites)
    (ht : Q.t0 ≤ t ∧ t ≤ Q.t1) : -(J:ℝ) ≤ t ∧ t ≤ 2*J := by
  have h (u : ℝ) (hu : Q.t0 < u ∧ u < Q.t1) : -(J:ℝ) ≤ u ∧ u < 2*J :=
    (hw (.phys z u .e .e 0 none) ⟨hz,hu⟩).2.2
  have hl : Q.t0 < Q.t1 := by unfold Box.t1;linarith [Q.hlen]
  constructor
  · by_contra! hn
    have hs := h ((Q.t0 + min Q.t1 (-(J:ℝ)))/2) (by
      rw [min_def]; split <;> constructor <;> linarith [ht.1])
    rw [min_def] at hs;split at hs <;> linarith [ht.1]
  by_contra! hn
  have hs := h ((max Q.t0 (2*J:ℝ)+Q.t1)/2) (by
    rw [max_def];split <;> constructor <;> linarith [ht.2])
  rw [max_def] at hs;split at hs <;> linarith [ht.2]

#print axioms trial_word
end FH.CY.GT
