/-
  Local requirements on ordinary crossings and seam words. All volume,
  gluing, copied-face tests and net-balance conclusions are downstream.
-/
import FH.SH_BNet
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {Q W : Box} {m b : ℕ} {r : CellRec} {P : Params} {v : V3_D} {S : State}
    {Pal : Palette} {lam : Record} {L : List Ev} {u : N3} {f : Face} {C A : ℝ}
    {d : Frame Q m b r} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}

structure Kit where
  U : Type
  fin : Fintype U
  E : U → CutEv
  lo : U → ℝ
  words : ℝ → Word
  anchor : N3 → Face → ℝ
attribute [instance] Kit.fin

def InSlot (Pal : Palette) (x t : ℝ) := x ≤ t ∧ t ≤ x + Pal.len

def Kit.moves (K : Kit) (Q : Box) (m b : ℕ) (r : CellRec) : All K.U b r → CutEv :=
  Sum.elim K.E (rawE Q m)
def Kit.windows (K : Kit) (Q : Box) (m b : ℕ) (r : CellRec) : All K.U b r → ℝ :=
  Sum.elim K.lo (rawLo Q m)
def Kit.chosen (K : Kit) (Q : Box) (m : ℕ) (Pal : Palette) (s : All K.U b r → ℝ) :=
  Pick (K.windows Q m b r) (wlen Pal) (width Pal m) ∅ s

variable {K : Kit} {s : All K.U b r → ℝ}
theorem Kit.chosen.std (h : K.chosen Q m Pal s) (i : K.U) : InSlot Pal (K.lo i) (s (.inl i)) :=
  h.slot (.inl i)
theorem Kit.chosen.raw (h : K.chosen Q m Pal s) : FitsRaw Q m (fun j => s (.inr j)) := fits_pick h

/-- The contribution of one non-raw face. -/
structure Port (Pal : Palette) (P : Params) (W : Box) (l : Record) (u : N3) (f : Face)
    (anchor : ℝ) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : Prop where
  reg : RegFace Pal P W l f anchor
  n : amount Letter.n W l f = F (axis f) (plane u f)
  p : amount Letter.par W l f = Fp (axis f) (plane u f)

structure Plan (d : Frame Q m b r) (Pal : Palette) (P : Params) (lam : Record)
    (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (C A : ℝ) (K : Kit) : Prop where
  count : (Fintype.card K.U : ℝ) ≤ C * (m : ℝ)^2
  first : ∀ x ∈ Q.sites, K.words Q.t0 x = lam.wlo x
  last : ∀ x ∈ Q.sites, K.words Q.t1 x = lam.whi x
  low : ∀ x ∈ (d.V none).sites, K.words (d.V none).t0 x = repeatWord Q m r x
  high : ∀ x ∈ (d.V none).sites, K.words (d.V none).t1 x = repeatWord Q m r x
  copy : ∀ u ∈ skin (b+2), ∀ f, Front b u f → f.temporal = true →
    ∀ x ∈ (cell Q m d.hm r.y u).sites,
      faceWord (cell Q m d.hm r.y u) K.words f x = repeatWord Q m r x
  lim : ∀ u ∈ skin (b+2), ∀ f, ¬ Front b u f → |K.anchor u f| ≤ A
  ok : ∀ i, (event (K.E i)).ok Q.sites
  cross : ∀ i t, InSlot Pal (K.lo i) t →
    Q.t0 < t ∧ t < Q.t1 ∧ t ∉ Sm3 (coarse Q (b+2) m) ∧ Cr univ d.V t (event (K.E i))
  miss : ∀ i t, InSlot Pal (K.lo i) t → hv1 (d.V none) (t, event (K.E i)) = []
  localClock : ∀ t, (∀ i, InSlot Pal (K.lo i) (t i)) → ∀ u ∈ skin (b+2),
    StdClock Pal P Q (cell Q m d.hm r.y u) b u K.E t
  ordinary : ∀ (s : All K.U b r → ℝ), K.chosen Q m Pal s → ∀ L, Play (K.moves Q m b r) s L →
    ∀ u ∈ skin (b+2), ∀ f, ¬ Front b u f → let W := cell Q m d.hm r.y u
    Port Pal P W (layer W lam K.words L) u f (K.anchor u f) F Fp

namespace Plan
variable (h : Plan d Pal P lam F Fp C A K)
include h
theorem legal (j : All K.U b r) : (event (K.moves Q m b r j)).ok Q.sites ∧
    (event (K.moves Q m b r j)).isPin = false := by
  cases j with
  | inl i => exact ⟨h.ok i, rfl⟩
  | inr j =>
    let S := fun i : Rid b r => center r i.2 + delta Q m i
    have hs : FitsRaw Q m S := by
      intro i; simp only [localTime, S, add_sub_cancel_right]; exact center_mem d.geo i.2
    exact (d.through_raw j hs).ok d.D

variable (hs : K.chosen Q m Pal s)
include hs
theorem timed (j : All K.U b r) : Q.t0 < s j ∧ s j < Q.t1 ∧
    s j ∉ Sm3 (coarse Q (b+2) m) ∧ Cr univ d.V (s j) (event (K.moves Q m b r j)) := by
  cases j with
  | inl i => exact h.cross i _ (hs.std i)
  | inr j =>
    have p := d.through_raw j hs.raw
    have ht := p.inside d.D
    exact ⟨ht.1, ht.2, off_mesh (d.its_time j hs.raw), p.cr d.D⟩

theorem std (hu : u ∈ skin (b+2)) : StdClock Pal P Q (cell Q m d.hm r.y u)
    b u K.E (fun i => s (.inl i)) := h.localClock _ hs.std u hu

variable (hp : Play (K.moves Q m b r) s L) (hl : StdPorts Pal P Q lam)
include hp hl
theorem same : SameOn (d.V none) (layer (d.V none) lam K.words L)
    (d.repeated (fun j => s (.inr j))) :=
  d.same hl hp hs.raw (fun i => h.miss i _ (hs.std i)) h.low h.high

omit hs in
theorem halves (hu : u ∈ skin (b+2)) :
    let W := cell Q m d.hm r.y u
    WellFormed W (layer W lam K.words L) ∧ ∀ a ∈ (layer W lam K.words L).acts, a.kind = .half :=
  hp.halves (fun i => (h.legal i).1) (fun _ ha => (d.shell_old hl hu ha).1) K.words

theorem wall (hu : u ∈ skin (b+2)) (hf : Front b u f) :
    Wall (cutBox m d.hm r.y) (wallData Q m d.hb (fun j => s (.inr j)) u)
      (cell Q m d.hm r.y u) (layer (cell Q m d.hm r.y u) lam K.words L) f (offset Q m r.y u) :=
  d.wall hl hp hs.raw hu hf (h.std hs hu).free (h.copy u hu f hf)

theorem balance (hu : u ∈ skin (b+2))
    (hF : Matches (b+2) (Bd Letter.n (coarse Q (b+2) m) lam) (charge Letter.n m d.hm r) F)
    (hP : Matches (b+2) (Bd Letter.par (coarse Q (b+2) m) lam) (charge Letter.par m d.hm r) Fp) :
    let W := cell Q m d.hm r.y u
    netCount W (layer W lam K.words L) = 0 ∧ netParity W (layer W lam K.words L) = 0 := by
  let W := cell Q m d.hm r.y u
  let l := layer W lam K.words L
  have ha := h.halves hp hl hu
  have ht : ∀ a ∈ l.acts, a.f.temporal = false := fun a h0 => ((ha.1 a h0).2.2.2.1 (ha.2 a h0)).1
  have hw : ∀ f, Front b u f → ∃ t ∈ r.times, ∃ t' ∈ r.times, ∃ z,
      Wall (cutBox m d.hm r.y) (r.data t t') W l f z :=
    fun _ hf => ⟨_, wall_times hs.raw d.hb u true, _, wall_times hs.raw d.hb u false, _, h.wall hs hp hl hu hf⟩
  exact ⟨amount_all hu d.hb d.geo conserves_Z hF ht hw fun f hf => (h.ordinary s hs L hp u hu f hf).n,
    amount_all hu d.hb d.geo conserves_par hP ht hw fun f hf => (h.ordinary s hs L hp u hu f hf).p⟩
end Plan
#print axioms Plan.same
#print axioms Plan.balance
end FH.QG.SH.B
