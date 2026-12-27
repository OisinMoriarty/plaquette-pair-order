/-
A one-layer collar around a trial box preserves room in space and time.
-/
import FH.CY_GFree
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

def collar (Q : Box) : Box :=
  ⟨Q.x1 - b₀,Q.x2 - b₀,Q.L1 + 2*b₀,Q.L2 + 2*b₀,Q.t0-b₀,Q.len+2*b₀,
    Q.s+2*b₀,Q.ph,by have := Q.hlen;positivity⟩

theorem collar_nest (Q : Box) : Nest (collar Q) Q := by
  constructor
  · norm_num [collar,Box.t1,b₀]
    have := Q.hlen
    constructor <;> linarith
  · intro x hx y h₁ h₂
    rw [abs_le] at h₁ h₂
    simp only [collar,b₀,Box.sites,Finset.mem_product,Finset.mem_Ico] at hx ⊢
    exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩

omit [NeZero d] [NeZero J] in
theorem room_around (hr : 3000 ≤ r) (hp : 200*r ≤ min (d:ℝ) J) (ht : Tb a₀ r Q) :
    ∃ V : CbB d J, Nest V.1 Q := by
  refine ⟨⟨collar Q,?_⟩,collar_nest Q⟩
  obtain ⟨hx,hy,hL,hL'⟩ := ht.lat
  obtain ⟨hd,hJ⟩ := le_min_iff.mp hp
  obtain ⟨hs₁,hs₂⟩ := ht.s1
  obtain ⟨h₁,h₂⟩ := ht.L
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · dsimp only [Box.OnLattice,collar]
    rw [sub_right_comm,sub_right_comm Q.x2]
    exact ⟨dvd_sub hx dvd_rfl,dvd_sub hy dvd_rfl,
      dvd_add hL (dvd_mul_left _ _),dvd_add hL' (dvd_mul_left _ _)⟩
  · simp only [collar,h₁]
  · norm_num [collar,b₀]
    simpa only [add_sub_add_right_eq_sub] using h₂
  · simp only [collar,ht.len]
  · norm_num [collar,b₀];linarith
  · norm_num [collar,b₀];linarith
  · norm_num [collar,b₀];linarith
  · have h : (2:ℝ)*(Q.L1+2*(b₀:ℝ)) ≤ d := by
      norm_num [b₀];linarith [abs_le.mp h₂]
    exact_mod_cast h

theorem own_clock (hn : Nest V.1 Q) (ht : t ∈ Set.Ioo 0 (J:ℝ)) {i : ℤ}
    (hi : t+i*J ∈ Set.Ioo Q.t0 Q.t1) : t+i*J = liftClock V.1 J t := by
  obtain ⟨a,_,b⟩ := hn.ends
  obtain ⟨j,hj⟩ := clock_mod (J:=J) V.1 t
  obtain ⟨l,u⟩ := clock_bounds V.1 ht
  have hs : V.1.t1 < V.1.t0 + J := add_lt_add_left (cb_len V) _
  exact period_unique (J:=J) (i:=i) (by ring) hj
    (by linarith [hi.2]) (by linarith [hi.1])

#print axioms room_around
end FH.CY.GT
