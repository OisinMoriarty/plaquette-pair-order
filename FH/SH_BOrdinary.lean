/-
  Assemble the ordinary ports from the three sources. Inherited
  faces retain their given anchors. On every free face the anchor
  is the oriented mean of the assigned integer.
-/
import FH.SH_BLateral
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q : Box} {m b k : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A a ω : ℝ} {u : N3}
    {d : Frame Q m b r} {s : All (Entry b P m F Fp) b r → ℝ}
    {lam : Record} {L : List Ev} {w : ℝ → Word} {f : Face} {v : V3_D}

def setAnchor (d : Frame Q m b r) (hp : PortsB Pal P a ω k v Q lam)
    (F : Fin 3 → N3 → ℤ) (u : N3) (f : Face) :=
  if Rim b u f then outerAnchor hp u f
  else anchor P (cell Q m d.hm r.y u) f (F (axis f) (plane u f))

namespace Reads
variable (h : Reads d Pal A lam s L)
local notation "V" => (cell Q m d.hm r.y u)
local notation "l" => (layer V lam (d.words Pal P lam F Fp) L)
include h

theorem feet (hu : u ∈ skin (b+2)) : FeetOn V l ∧ ∀ x ∈ (l).acts, x.f.temporal = false := by
  have ok : ∀ i : All (Entry b P m F Fp) b r,
      (event (Sum.elim (stdE d Pal) (rawE Q m) i)).ok Q.sites := by
    rintro (i | j)
    · exact h.law.std_ok i
    · exact ((d.through_raw j h.raw).ok d.D).1
  obtain ⟨hw, hh⟩ := h.play.halves ok (fun _ hx => (d.shell_old h.old hu hx).1) (d.words Pal P lam F Fp)
  refine ⟨feetOn_of_wf _ hw ?_, fun x hx => ((hw x hx).2.2.2.1 (hh x hx)).1⟩
  intro x hx
  obtain ⟨hg, ha⟩ := List.mem_filter.1 hx
  have ha' : x.kind = .added := by simpa using ha
  rw [hh _ hg] at ha'
  contradiction

theorem off_rim (hu : u ∈ skin (b+2)) (hr : Rim b u f) : ∀ x ∈ hv V L, x.f ≠ f := by
  intro x hx he
  subst f
  obtain ⟨i | j, hi⟩ := h.play.fresh.1 hx
  · exact hr.not_free ((h.law.clock _ h.std hu).free i x hi)
  · exact (d.front_hit hu h.raw j hi).no_rim hr

theorem free_port (hu : u ∈ skin (b+2)) (hf : Free b u f) :
    Port Pal P V l u f (anchor P V f (F (axis f) (plane u f))) F Fp := by
  have leaves : ∀ T ∈ tilesAt (dep P m), T.f = f →
      Leaf Pal P V l (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) T := by
    intro T hT ef
    obtain ⟨i,j,rfl⟩ := dot_cases hT ef
    cases ht : f.temporal
    · exact h.lateral hf ht i j _
    · exact h.law.temporal hf ht i j
  obtain ⟨he, hl⟩ := h.feet hu
  have hs : 0 < (V).s := by change (0 : ℝ) < m; exact_mod_cast d.hm
  obtain ⟨h1,h2,h3⟩ := for_all (d.lattice u) hs hl rfl rfl he leaves
  exact ⟨h1,h2,h3⟩

theorem ordinary (ho : Outer P Q k m) (en : 2^k = b+2) (hp : PortsB Pal P a ω k v Q lam)
    (hF : Matches (b+2) (Bd Letter.n (coarse Q (b+2) m) lam) (charge Letter.n m d.hm r) F)
    (hP : Matches (b+2) (Bd Letter.par (coarse Q (b+2) m) lam) (charge Letter.par m d.hm r) Fp)
    (hu : u ∈ skin (b+2)) (hn : ¬ Front b u f) :
    Port Pal P V l u f (setAnchor d hp F u f) F Fp := by
  rw [setAnchor]
  split
  next hr =>
    have hro := ho.ro h.law.fit hp.std
    rw [en] at hro
    have hh : ReadRim d P k lam (d.words Pal P lam F Fp) L u f :=
      ⟨ho, en, hro, hu, hr, h.off_rim hu hr, fun x _ => d.words_first x, fun x _ => d.words_last x⟩
    exact hh.port hp hF hP (h.feet hu).1
  next hr => exact h.free_port hu (((which_face hu f).resolve_left hr).resolve_left hn)

end Reads
#print axioms Reads.ordinary
end FH.QG.SH.B
