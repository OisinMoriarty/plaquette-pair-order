/-
Closed torus histories are exactly the consistent periodic words. Recover the letter at every intermediate clock.
-/
import FH.CY_GSite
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

def Closes (d : ℕ) (w : PA.KT d) (L : List Timed) : Prop :=
  ∃ v, run (chron L) (FHG.perW w) = some v ∧ ∀ z ∈ (tbox d 1).sites, v z = FHG.perW w z

omit [NeZero J] in
theorem checked (hc : cls J ω) (x : Pl d) : SegOk ω x 0 J := by
  intro i _ hi
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hi
  rw [inL,hp]
  exact hc.1 i x p hp trivial

theorem Reads.criterion (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω)
    (x : Pl d) :
    chain (TV (chron L) (base x)) (FHG.perW ω.1.2.1 (base x)) =
      some (FHG.perW ω.1.2.1 (base x)) ↔
    SegOk ω x 0 J ∧ vl ω x J = ω.1.2.1 x := by
  have hr := seg_run k (Nat.cast_pos.mpr (NeZero.pos J)) (h.track hd k x) (ω.1.2.1 x)
  rw [vl_start k,vm_end k] at hr
  rw [show FHG.perW ω.1.2.1 (base x) = _ from perW_at _ x]
  exact hr

theorem Reads.all_chains (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω)
    (c : cls J ω) (z : Site) :
    chain (TV (chron L) z) (FHG.perW ω.1.2.1 z) = some (FHG.perW ω.1.2.1 z) := by
  by_cases hz : z ∈ (tbox d 1).sites
  · obtain ⟨x,rfl⟩ := dom_eq hz
    exact (h.criterion hd k x).mpr ⟨checked c _,c.2 _⟩
  rw [h.off hz];rfl

theorem Reads.closes (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω) :
    Closes d ω.1.2.1 L ↔ cls J ω := by
  constructor
  · rintro ⟨v,hv,hz⟩
    have c : ∀ x, SegOk ω x 0 J ∧ vl ω x J = ω.1.2.1 x := by
      intro x
      apply (h.criterion hd k x).mp
      have r := (FH.R4.run_iff _ _ _).mp hv (base x)
      rw [hz _ (show base x ∈ (tbox d 1).sites from dom_mem x)] at r
      exact r
    refine ⟨?_,fun x => (c x).2⟩
    intro i x p hp _
    have he := (c x).1 i (k.tm i) (by simp [FH.R6.At,hp])
    simpa [inL,hp] using he
  · intro c
    exact ⟨_,(FH.R4.run_iff _ _ _).mpr (h.all_chains hd k c),fun _ _ => rfl⟩

omit [NeZero J] in
theorem Reads.chron (h : Reads ω L) : Reads ω (chron L) :=
  (FH.R4.chron_perm _).trans h

theorem Reads.word (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω)
    (c : cls J ω) (x : Pl d) (ht : 0 ≤ t) (hj : t < J) :
    wordAt (FHG.perW ω.1.2.1) L t (base x) = vl ω x t := by
  apply Option.some.inj
  rw [FH.R4.wordAt_site (h.one hd k) (h.dst k) (fun z => ⟨_,h.all_chains hd k c z⟩),
    show FHG.perW ω.1.2.1 (base x) = _ from perW_at _ x]
  have hs := seg_prefix k (h.track hd k x) (checked c x) ht hj
  simpa [vl_start k] using hs

#print axioms Reads.word
#print axioms Reads.closes
end FH.CY.GT
