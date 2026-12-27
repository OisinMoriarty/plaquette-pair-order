/-
  Separation of the new and inherited clocks. On a cell with one raw
  face the opposite face is the only one that can be inherited. The
  polynomial bound is required only for the new crossings. Ordinary
  crossings use interior transverse sites to avoid the old actions.
-/
import FH.SH_BWall
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {Q W : Box} {m b : ℕ} {r : CellRec} {S : Rid b r → ℝ} {a : Action}
    {Pal : Palette} {P : Params} {lam : Record} {L : List Ev} {w : ℝ → Word}
    {U : Type} {E : U → CutEv} {s : All U b r → ℝ} {u : N3} {f : Face} {lo : U → ℝ}

def fronts (b : ℕ) (u : N3) := univ.filter fun f => Front b u f
@[simp] theorem mem_front : f ∈ fronts b u ↔ Front b u f := by simp [fronts]
theorem Front.single (h : Front b u f) : fronts b u = {f} := by
  ext g; rw [mem_front, mem_singleton]; exact ⟨h.unique, fun e => e.symm ▸ h⟩

theorem old_site (hl : StdPorts Pal P Q lam) (ha : a ∈ old W lam) : Q.bsite a.u.x := by
  have ha := (mem_old.1 ha).1
  have h := (good_half hl.wf ha (hl.half a ha)).2.2.2.2.2
  generalize a.f = f at h
  cases f <;> simp only [Box.bsite] at h ⊢ <;> tauto

theorem pow_gap (h : 1 / Pal.gap ≤ (m : ℝ)) (hm : 0 < m) :
    (m : ℝ)^(-(7 : ℝ)) ≤ Pal.gap := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  refine (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : -(7 : ℝ) ≤ -1)).trans ?_
  rw [Real.rpow_neg (by positivity), Real.rpow_one, ← one_div, div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ Pal.hgap).1 h

/-- These are local properties of the ordinary ports, independent of all
the raw moves. -/
structure StdClock (Pal : Palette) (P : Params) (Q W : Box) (b : ℕ) (u : N3)
    (E : U → CutEv) (t : U → ℝ) : Prop where
  free : ∀ i, ∀ a ∈ hv1 W (t i, event (E i)), Free b u a.f
  edge : ∀ i, ∀ a ∈ hv1 W (t i, event (E i)), ¬ Q.bsite a.u.x
  plane : ∀ i, ∀ a ∈ hv1 W (t i, event (E i)), ∀ k ≤ 2 ^ lastLevel P.B W.s,
    Pal.gap ≤ |a.t - tplane W (lastLevel P.B W.s) k|
  pair : ∀ i j, i ≠ j → ∀ a ∈ hv1 W (t i, event (E i)), ∀ z ∈ hv1 W (t j, event (E j)),
    a.u.x = z.u.x → Pal.gap ≤ |a.t - z.t|

namespace Frame
variable (d : Frame Q m b r) (hl : StdPorts Pal P Q lam)
    (hp : Play (Sum.elim E (rawE Q m)) s L)
    (hs : FitsRaw Q m (fun j => s (.inr j))) (hu : u ∈ skin (b + 2))
    (hc : StdClock Pal P Q (cell Q m d.hm r.y u) b u E (fun i => s (.inl i)))
include hu
theorem front_hit (hS : FitsRaw Q m S) (j : Rid b r)
    (ha : a ∈ hv1 (cell Q m d.hm r.y u) (S j, event (rawE Q m j))) : Front b u a.f := by
  obtain ⟨rfl, rfl⟩ := (d.raw_in_cell hS hu j).1 ha
  rw [shell_f]; exact shell_front j

include hl hp hs hc
theorem site_gap (w : ℝ → Word) :
    X.SiteGap Pal (layer (cell Q m d.hm r.y u) lam w L) (fronts b u) := by
  refine hp.each _ ?_ ?_ ?_ w
  · exact (hl.site.filter _).imp fun h _ _ => h
  · rintro (i | j) a ha y hy _ haf he
    · exact (hc.edge i a ha (he ▸ old_site hl hy)).elim
    · exact (haf (mem_front.2 (d.front_hit hu hs j ha))).elim
  · rintro (i | j) (k | l) hne a ha y hy haf hyf he
    · exact hc.pair i k (fun h => hne (congrArg Sum.inl h)) a ha y hy he
    · exact (hyf (mem_front.2 (d.front_hit hu hs l hy))).elim
    · exact (haf (mem_front.2 (d.front_hit hu hs j ha))).elim
    · exact (haf (mem_front.2 (d.front_hit hu hs j ha))).elim

omit hp hs hc in
theorem inherited (hf : Front b u f) (ha : a ∈ old (cell Q m d.hm r.y u) lam) :
    ¬ X.NewF {f} a.f := by
  have h := hf.only (d.shell_old hl hu ha).2
  intro hn
  apply hn.2
  rw [h]; cases f <;> rfl

omit hc in
theorem new_hit (hf : Front b u f) (ha : a ∈ (layer (cell Q m d.hm r.y u) lam w L).acts)
    (hn : X.NewF {f} a.f) :
    ∃ i, a ∈ hv1 (cell Q m d.hm r.y u) (s (.inl i), event (E i)) := by
  rw [mem_layer, hp.fresh] at ha
  rcases ha with h | ⟨i | j, h⟩
  · exact (d.inherited hl hu hf h hn).elim
  · exact ⟨i, h⟩
  · exact (hn.1 (mem_singleton.2 (hf.unique (d.front_hit hu hs j h)))).elim

omit hs in
theorem front_time (hf : Front b u f)
    {z : ℝ} (hz : z ∈ (raw (layer (cell Q m d.hm r.y u) lam w L) f).clock) :
    ∃ j, z = s (.inr j) := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
  obtain ⟨hx, he⟩ := mem_side.1 (List.mem_filter.1 hx).1
  rw [mem_layer, hp.fresh] at hx
  rcases hx with h | ⟨i | j, h⟩
  · exact (hf.no_rim (he ▸ (d.shell_old hl hu h).2)).elim
  · exact (hf.not_free d.hb (he ▸ hc.free i x h)).elim
  · exact ⟨j, hv_time h⟩

theorem sep_new (hf : Front b u f)
    (h1 : 1 / Pal.len ≤ (m : ℝ)) (h2 : 1 / Pal.gap ≤ (m : ℝ))
    (hpick : Pick (Sum.elim lo (rawLo Q m)) (wlen Pal) (width Pal m) ∅ s)
    (w : ℝ → Word) :
    X.SepNew P 7 (cell Q m d.hm r.y u) (raw (layer (cell Q m d.hm r.y u) lam w L) f)
      (cell Q m d.hm r.y u) (layer (cell Q m d.hm r.y u) lam w L) {f} := by
  constructor
  · intro x hx hn
    obtain ⟨i, hi⟩ := d.new_hit hl hp hs hu hf hx hn
    constructor
    · intro z hz
      obtain ⟨j, rfl⟩ := d.front_time hl hp hu hc hf hz
      rw [hv_time hi]
      exact (width_std h1 d.hm i).trans (hpick.sep _ (.inr j) (by simp))
    · exact fun k hk => (pow_gap h2 d.hm).trans (hc.plane i x hi k hk)
  · refine hp.each _ ?_ ?_ ?_ w
    · refine (hl.site.filter _).imp_of_mem fun {x y} hx _ _ hn _ => ?_
      exact (d.inherited hl hu hf hx hn).elim
    · exact fun _ _ _ _ hy hn _ => (d.inherited hl hu hf hy hn).elim
    · rintro (i | j) k hne x hx y hy hn _
      · rw [hv_time hx, hv_time hy]
        exact (width_std h1 d.hm i).trans (hpick.sep _ _ hne)
      · exact (hn.1 (mem_singleton.2 (hf.unique (d.front_hit hu hs j hx)))).elim
end Frame

#print axioms Frame.site_gap
#print axioms Frame.sep_new
end FH.QG.SH.B
