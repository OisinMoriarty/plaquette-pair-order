/-
  Standardity and exact flux of the restriction of an outer face.
  The palette slot times and every (R1) inequality are inherited.
-/
import FH.SH_BInherited
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin FH.HX.Sh FH.HX.Cu Finset Classical
variable {Q W : Box} {m b k : ℕ} {r : CellRec} {P : Params} {u : N3} {f : Face}
    {T : Tile} {Pal : Palette} {lam : Record} {w : ℝ → Word} {L : List Ev}
    {d : Frame Q m b r} {a ω : ℝ} {v : V3_D}

structure ReadRim (d : Frame Q m b r) (P : Params) (k : ℕ) (lam : Record) (w : ℝ → Word)
    (L : List Ev) (u : N3) (f : Face) : Prop where
  out : Outer P Q k m
  en : 2^k = b+2
  ho : Ro Q lam (Sm3 (coarse Q (b+2) m))
  hu : u ∈ skin (b+2)
  rim : Rim b u f
  no : ∀ a ∈ hv (cell Q m d.hm r.y u) L, a.f ≠ f
  lo : ∀ x ∈ Q.sites, w Q.t0 x = lam.wlo x
  hi : ∀ x ∈ Q.sites, w Q.t1 x = lam.whi x

def outerAnchor (hp : PortsB Pal P a ω k v Q lam) (u : N3) (f : Face) :=
  Classical.choose hp.anc (root k u f)

theorem outer_lim (hp : PortsB Pal P a ω k v Q lam) (ha : 0 ≤ a) (hw : ω ≤ 1)
    {Mv : ℝ} (hv : ∀ f : Face, |f.dot v| ≤ Mv) (hu : ∀ i, u i < 2^k) (f : Face) :
    |outerAnchor hp u f| ≤ (|Mv| + 2) * a := by
  have ht : |outerAnchor hp u f - a * f.dot v| ≤ ω * a :=
    (Classical.choose_spec hp.anc).1 _ (root_mem hu f)
  refine (abs_le.2 ?_)
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  obtain ⟨hl, hh⟩ := abs_le.1 (hv f)
  constructor <;> nlinarith [le_abs_self Mv]

namespace ReadRim
variable (h : ReadRim d P k lam w L u f)
local notation "V" => (cell Q m d.hm r.y u)
local notation "l" => (layer V lam w L)
include h
theorem range : ∀ i, u i < 2^k := Frame.in_range h.hu h.en

theorem on (hf : T.f = f) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    onTile V l T = onTile Q lam (embed k u T) :=
  d.rim_tile h.hu h.out h.en h.ho (hf.symm ▸ h.rim) h1 h2 (fun a ha e => h.no a ha (e.trans hf))

theorem np (hf : T.f = f) (ht : f.temporal = true) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    NP V (faceWord V w f) T = NP Q (if f = .tlo then lam.wlo else lam.whi) (embed k u T) := by
  rw [NP, NP, count, count, d.rim_sites h.hu h.out h.en (hf.symm ▸ ht) h1 h2]
  exact sum_congr rfl fun x hx => congrArg Letter.n (d.rim_word h.hu h.rim ht h.lo h.hi x (mem_filter.1 hx).1)

theorem flux_eq (hf : T.f = f) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    flux P V l T = flux P Q lam (embed k u T) := by
  have e := h.on hf h1 h2
  by_cases ht : f.temporal = true
  · have hs := d.rim_sites h.hu h.out h.en (hf.symm ▸ ht) h1 h2
    have hn := h.np hf ht h1 h2
    rw [flux, flux, e, hs, show (embed k u T).f = f from hf, hf]
    cases f <;> simp [Face.temporal] at ht
    · change NP V (w (V).t0) T = NP Q lam.wlo (embed k u T) at hn
      simp only [layer, recP, hn]
    · change NP V (w (V).t1) T = NP Q lam.whi (embed k u T) at hn
      simp only [layer, recP, hn]
  · have hp : T.f.temporal = false := by rw [hf]; exact Bool.eq_false_iff.2 ht
    rw [flux_lat _ _ _ hp, flux_lat _ _ _ (show (embed k u T).f.temporal = false from hp), e]

theorem last (ht : T ∈ tilesAt (lastLevel P.B (V).s)) :
    embed k u T ∈ tilesAt (lastLevel P.B Q.s) := by
  rw [h.out.last]
  exact emb_mem_at h.range ht

theorem lat (hs : StdPorts Pal P Q lam) (hf : T.f = f) (ht : f.temporal = false)
    (hT : T ∈ tilesAt (lastLevel P.B (V).s)) : StdLateral Pal V l T := by
  have ht' : T.f.temporal = false := hf.symm ▸ ht
  obtain ⟨e, h1, h2⟩ := mem_tilesAt_D.1 hT
  rw [← e] at h1 h2
  have ea : a2 T.f = 2 := by cases hh : T.f <;> simp [hh, Face.temporal] at ht' <;> rfl
  have hh := hs.lat _ (h.last hT) ht'
  rw [StdLateral, h.on hf h1 h2]
  refine ⟨hh.1, fun a ha => ?_⟩
  have he : tplane V T.j T.k2 = tplane Q (embed k u T).j (embed k u T).k2 := by
    rw [d.tp_eq h.out]; simp only [embed, ea]
  rw [he]; exact hh.2 a ha

theorem tem (hs : StdPorts Pal P Q lam) (hf : T.f = f) (ht : f.temporal = true)
    (hT : T ∈ tilesAt (lastLevel P.B (V).s)) :
    StdTemporal Pal V (if f = .tlo then (l).wlo else (l).whi) T := by
  have ht' : T.f.temporal = true := hf.symm ▸ ht
  obtain ⟨e, h1, h2⟩ := mem_tilesAt_D.1 hT
  rw [← e] at h1 h2
  have hh := hs.tem _ (h.last hT) ht'
  rw [show (embed k u T).f = f from hf] at hh
  obtain ⟨p, hh⟩ := hh
  have e' := d.rim_sites h.hu h.out h.en ht' h1 h2
  change StdTemporal Pal V (faceWord V w f) T
  refine ⟨p, fun x hx => ?_⟩
  rw [h.np hf ht h1 h2, d.rim_word h.hu h.rim ht h.lo h.hi x (mem_filter.1 hx).1,
    hh x (by rw [e']; exact hx), e']

theorem reg (hp : PortsB Pal P a ω k v Q lam) : RegFace Pal P V l f (outerAnchor hp u f) := by
  refine ⟨fun ht _ hT hf => h.lat hp.std hf ht hT, fun ht _ hT hf => h.tem hp.std hf ht hT,
    fun T hT hf => ?_⟩
  obtain ⟨-, h1, h2⟩ := mem_tilesAt_D.1 (mem_allTiles hT).2
  rw [h.flux_eq hf h1 h2, ← d.width_eq h.out u T]
  exact (Classical.choose_spec hp.anc).2 _ (root_mem h.range f) _ (d.emb_all h.out h.range hT) hf
    (Nat.le_add_right _ _) (by rw [← hf]; exact d.sub h.out h.range h1 h2)
end ReadRim
#print axioms ReadRim.reg
end FH.QG.SH.B
