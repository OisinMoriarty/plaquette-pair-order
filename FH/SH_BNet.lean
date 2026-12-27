/-
  The exact integer and parity charges read from a completed shell
  record. All faces are oriented positively in the mesh table. The
  balance equations then give netCount and netParity without rounding.
-/
import FH.SH_BSep
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b : ℕ} {hm : 0 < m} {r : CellRec} {t t' : Fin r.n → ℝ}
    {l w : Record} {u : N3} {f : Face} {z : Site} {G : Type} [AddCommGroup G]
    {e : Letter → G} {A F : Fin 3 → N3 → G} {J : Fin 3 → G}

def amount (e : Letter → G) (W : Box) (l : Record) (f : Face) : G :=
  if f.temporal then
    ∑ x ∈ W.sites, e ((if f = .tlo then l.wlo else l.whi) x)
  else if pos f then -((side l f).map (diff e)).sum else ((side l f).map (diff e)).sum

theorem root_side {f : Face} (h : FeetOn Q l) :
    onTile Q l ⟨f, 0, 0, 0⟩ = side l f := by
  rw [tile_side]
  refine List.filter_eq_self.2 ?_
  intro a ha
  obtain ⟨ha1, he⟩ := mem_side.1 ha
  change a.f = f at he
  subst f
  exact decide_eq_true (h a ha1)

theorem amount_cut (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times) (he : Conserves e)
    (f : Face) :
    amount e (cutBox m hm r.y) (r.data t t') f = charge e m hm r (axis f) := by
  have h := data_feet g ht ht'
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [axis_fh]
    by_cases hd : d = 2
    · subst d; rfl
    have hf : (fh d).temporal = false := by fin_cases d <;> first | rfl | contradiction
    rw [amount, hf, if_neg (by decide), pos_fh, if_pos rfl, ← root_side h, ← onSum,
      charge_hi g ht ht' e hd, neg_neg]
  · rw [axis_fl]
    by_cases hd : d = 2
    · subst d; rfl
    have hf : (fl d).temporal = false := by fin_cases d <;> first | rfl | contradiction
    rw [amount, hf, if_neg (by decide), pos_fl, if_neg (by decide), ← root_side h, ← onSum,
      charge_lo g ht ht' he hd]

theorem Wall.amount_eq (h : Wall Q l W w f z) (e : Letter → G) :
    amount e W w f = amount e Q l f := by
  unfold amount
  by_cases hf : f.temporal = true
  · have es : W.sites = Q.sites.map (R3.eAdd z).toEmbedding := by
      ext x
      obtain ⟨y, rfl⟩ := (R3.eAdd z).surjective x
      rw [mem_map_equiv, Equiv.symm_apply_apply, h.shift.mem]
    rw [if_pos hf, if_pos hf, es, sum_map]
    refine sum_congr rfl fun x hx => congrArg e ?_
    by_cases hh : f = .tlo
    · rw [if_pos hh, if_pos hh]; exact h.lo hh x hx
    · rw [if_neg hh, if_neg hh]; exact h.hi (by cases f <;> simp_all [Face.temporal]) x hx
  · rw [if_neg hf, if_neg hf, (h.acts.map (diff e)).sum_eq, List.map_map]
    rfl

theorem Front.pinned (hf : Front b u f) (hb : 0 < b) (h : Matches (b + 2) A J F) :
    F (axis f) (plane u f) = J (axis f) := by
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [axis_fh, plane_fh]; exact (h.2.1 _ _ (hf.adj_hi hb)).1
  · obtain ⟨h1, h2⟩ := hf.adj_lo hb
    rw [axis_fl, plane_fl]
    exact (nx_pv h1) ▸ (h.2.1 d _ h2).2

theorem Rim.pinned (hf : Rim b u f) (h : Matches (b + 2) A J F) :
    F (axis f) (plane u f) = A (axis f) (plane u f) := by
  apply h.1
  obtain ⟨d, rfl | rfl⟩ := repr f
  · rw [axis_fh, plane_fh, nx_s, (rim_fh d).1 hf]; exact Or.inr rfl
  · rw [axis_fl, plane_fl]; exact Or.inl ((rim_fl d).1 hf)

theorem amount_net (hu : u ∈ skin (b + 2)) (h : Matches (b + 2) A J F)
    (hl : ∀ a ∈ w.acts, a.f.temporal = false)
    (ha : ∀ f, amount e W w f = F (axis f) (plane u f)) :
    (∑ x ∈ W.sites, e (w.whi x)) - (∑ x ∈ W.sites, e (w.wlo x)) -
      (w.acts.map (diff e)).sum = 0 := by
  have hh (d : Fin 3) : F d (QF.nx d u) = amount e W w (fh d) := by simp [ha]
  have hl' (d : Fin 3) : F d u = amount e W w (fl d) := by simp [ha]
  rw [← h.2.2 u hu, ofl, Fin.sum_univ_three, hh, hh, hh, hl', hl', hl', split4 (A := G) _ hl]
  simp [Fin.sum_univ_two, amount, fh, fl, Face.temporal, pos, side, QG.Fc]
  abel

theorem amount_all (hu : u ∈ skin (b + 2)) (hb : 0 < b)
    (g : Geo m hm r) (he : Conserves e)
    (h : Matches (b + 2) A (charge e m hm r) F)
    (hl : ∀ a ∈ w.acts, a.f.temporal = false)
    (hw : ∀ f, Front b u f → ∃ t ∈ r.times, ∃ t' ∈ r.times, ∃ z,
      Wall (cutBox m hm r.y) (r.data t t') W w f z)
    (ha : ∀ f, ¬ Front b u f → amount e W w f = F (axis f) (plane u f)) :
    (∑ x ∈ W.sites, e (w.whi x)) - (∑ x ∈ W.sites, e (w.wlo x)) -
      (w.acts.map (diff e)).sum = 0 := by
  refine amount_net hu h hl fun f => ?_
  by_cases hf : Front b u f
  · obtain ⟨t, ht, t', ht', z, hc⟩ := hw f hf
    rw [hc.amount_eq, amount_cut g ht ht' he, hf.pinned hb h]
  · exact ha f hf

#print axioms amount_all
end FH.QG.SH.B
