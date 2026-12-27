/-
A clean history, read through any chosen torus representative, satisfies the regularity required for a coupled stage.
-/
import FH.CY_Reading
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

variable {d J : ℕ} [NeZero d] [NeZero J]
  {S : Finset (RC d J)} {h : HB d J} {p : Pl d} {j : ℤ}

theorem view (c : Chart S Y) (sh : Shw Y H h) (r : Clean Y H A) (off : avoids S Y A) :
    Regular S h (FH.R6.mrX d J Y A) := by
  refine ⟨?_,fun p z => (c.seam p z).elim,?_,?_⟩
  · intro i x v q z
    have k : (h.1.2 i,h.1.1.2.2 i) ∈ acs h.1 := mem_acs'.mpr ⟨i,rfl⟩
    exact (seen_regular c sh r off (v:=(x,v)) z (occurrence c sh k (tu_mem q) z).2).1
  · rintro ⟨t,a⟩ ha v hv z
    obtain ⟨o,b⟩ := occurrence c sh ha hv z
    obtain ⟨_,e⟩ := seen_regular c sh r off z b
    cases a with
    | inr p => exact (o.1 e).elim
    | inl g =>
      exact ⟨fun q => no_seenP r.1 _ (o.2.mp q),fun q => Bool.noConfusion q⟩
  simp [mr_empty]

theorem regular_view (r : Clean Y H A) (k : fits d J Y) (b : hul S = img d J Y)
    (hd : 16 ≤ d) (hJ : 16 ≤ J)
    (sh : Shw (shiftCells (sA d Y) (sT J Y) Y) (H.shift (sA d Y) (sT J Y)) h)
    (off : avoids S (shiftCells (sA d Y) (sT J Y) Y) (FH.R6.mkS (sA d Y) (sT J Y) A)) :
    Regular S h (FH.R6.mrX d J (shiftCells (sA d Y) (sT J Y) Y) (FH.R6.mkS (sA d Y) (sT J Y) A)) :=
  view (chart k b hd hJ) sh (clean_shift r _ _) off

#print axioms regular_view
end FH.CY
