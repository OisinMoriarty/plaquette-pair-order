/-
A canonical torus word and a list of fundamental-period units carry the same site data.
-/
import FH.CY_GActs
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

variable [NeZero d] [NeZero J] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

def Reads (ω : Hs d) (L : List Timed) := L.Perm ((acs ω).map toTimed)

def free (ts : Fin n → ℝ) (ev : Fin n → EvT d) :=
  List.ofFn fun i => (ts i,(Sum.inl (ev i) : Ac d))

def raw (Γ : FHG.Graph) (ts : Fin n → ℝ) (ev : Fin n → EvT d) :=
  prescribed Γ ++ List.ofFn fun i => (⟨ts i,FHG.tunits d (ev i).1,(ev i).1.isPin⟩ : Timed)

omit [NeZero J] in
theorem read_hc (h : (prescribed Γ).Perm ((unB G).map toTimed)) :
    Reads (hc (unB G) w ev ts) (raw Γ ts ev) := by
  unfold Reads hc raw
  rw [acs_mkH']
  refine List.Perm.trans ?_ ((skt_pm _).map toTimed).symm
  rw [List.map_append,List.map_ofFn]
  simp only [Function.comp_def,toTimed_free]
  exact (h.append_right _).trans List.perm_append_comm

omit [NeZero J] in
theorem timed_one (hd : 2 ≤ d) (ha : gd a.2) (z : Site) :
    ((toTimed a).us.filter fun u => decide (u.x = z)).length ≤ 1 := by
  rcases a with ⟨t,e|e⟩
  · rw [toTimed_free]
    exact FH.R4.unit_one hd e.1 (fun u => ⟨redT d u.x,u.a,u.a'⟩) (fun _ _ h => h) z
  · obtain ⟨x,b,b',s,rfl⟩ := ha
    exact (List.length_filter_le _ _).trans (by simp [toTimed,uo])

omit [NeZero J] in
theorem Reads.one (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω) (z : Site) : One L z := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff h |>.mp ht)
  obtain ⟨i,rfl⟩ := mem_acs'.mp ha
  exact timed_one hd (k.gd i) z

omit [NeZero J] in
theorem base_unit {u : Unit1} (h : u ∈ (toTimed a).us) :
    ∃ x, (x,u.a,u.a') ∈ uo a.2 ∧ base x = u.x := by
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  exact ⟨p.1,hp,rfl⟩

omit [NeZero J] in
theorem Reads.dst (h : Reads ω L) (k : Can J ω) (z : Site) : Dst L z := by
  change L.Pairwise (separate z)
  rw [List.Perm.pairwise_iff (sep_symm z) h,List.pairwise_map]
  rw [acs,List.pairwise_ofFn]
  rintro i j hij ⟨u,hu,hx⟩ ⟨v,hv,hy⟩ he
  obtain ⟨a,ha,ha'⟩ := base_unit hu
  obtain ⟨b,hb,hb'⟩ := base_unit hv
  exact k.dj i j hij.ne he _ ha _ hb
    (base_inj ((ha'.trans hx).trans (hb'.trans hy).symm))

#print axioms Reads.dst
end FH.CY.GT
