/-
FH.W_WF: Lemma B.3(1)-(3) for the graphs of Part F, PROVED: the fields `wf` and `caps` of `FH.T.U.OnD` follow from `FH.RankOk`.
No axioms, no `sorry`.
-/
import FH.U_F22
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.W
open FH FH.U

theorem eta_val : (η : ℝ) = 1 / 200 := rfl
theorem kind_near {p q : Site × ℝ} (h : EdgeKind p q) : |p.1.1 - q.1.1| ≤ 1 ∧ |p.1.2 - q.1.2| ≤ 1 ∧ |p.2 - q.2| ≤ 1 := by
  rcases h with ⟨h, ht, -⟩ | ⟨h, j, ht⟩ | ⟨h, ht⟩
  · unfold adjacent at h
    refine ⟨by rw [abs_le]; omega, by rw [abs_le]; omega, by rw [ht]; simp⟩
  · refine ⟨by rw [h]; simp, by rw [h]; simp, ?_⟩
    rw [abs_le]; rcases ht with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> constructor <;> linarith
  · refine ⟨by rw [h]; simp, by rw [h]; simp, ?_⟩
    have f1 := Int.floor_le q.2; have f2 := Int.lt_floor_add_one q.2; have f3 := Int.le_ceil q.2; have f4 := Int.ceil_lt_add_one q.2
    have g1 := Int.floor_le p.2; have g2 := Int.lt_floor_add_one p.2; have g3 := Int.le_ceil p.2; have g4 := Int.ceil_lt_add_one p.2
    rw [abs_le]; rcases ht with (a | a) | (a | a) <;> constructor <;> linarith

/-- the base of an inner end: at most `1` away, and more than `η` inside -/
theorem base_in {Q : Box} {v : Node} (hx : ∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) (hl : 1 < Q.len) (hin : v.In Q)
    (hb : ∀ x u a a' s j, v = .phys x u a a' s (some j) → |u - (j : ℝ)| ≤ η / 2) :
    |(baseOf Q v : ℝ) - v.time| ≤ 1 ∧ Q.t0 + η < baseOf Q v ∧ (baseOf Q v : ℝ) + η < Q.t1 := by
  obtain ⟨-, i0, i1⟩ := hin
  have e := eta_val
  have key : ∀ j : ℤ, Q.t0 < j + η → (j : ℝ) - η < Q.t1 → Q.t0 + η < j ∧ (j : ℝ) + η < Q.t1 := by
    intro j h0 h1
    obtain ⟨a, b⟩ := hx j
    rw [lt_abs] at a b
    constructor
    · rcases a with a | a <;> linarith
    · rcases b with b | b <;> linarith
  have ht : Q.t1 = Q.t0 + Q.len := rfl
  suffices h : |(baseOf Q v : ℝ) - v.time| ≤ 1 ∧ Q.t0 < baseOf Q v + η ∧ (baseOf Q v : ℝ) - η < Q.t1 from ⟨h.1, key _ h.2.1 h.2.2⟩
  have gen : v.base? = none → |(baseOf Q v : ℝ) - v.time| ≤ 1 ∧ Q.t0 < baseOf Q v + η ∧ (baseOf Q v : ℝ) - η < Q.t1 := by
    intro hn
    have f1 := Int.floor_le v.time; have f2 := Int.lt_floor_add_one v.time
    have f3 := Int.le_ceil v.time; have f4 := Int.ceil_lt_add_one v.time
    have f5 : (⌈v.time⌉ : ℝ) ≤ ⌊v.time⌋ + 1 := by exact_mod_cast Int.ceil_le_floor_add_one v.time
    unfold baseOf; rw [hn]; dsimp only
    split_ifs with h1 h2 h2
    · exact ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
    · have : Q.t1 ≤ ⌈v.time⌉ := by by_contra h; exact h2 ⟨by linarith, not_le.1 h⟩
      exact ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
    · exact ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
    · have : (⌊v.time⌋ : ℝ) ≤ Q.t0 := by by_contra h; exact h2 ⟨not_le.1 h, by linarith⟩
      exact ⟨by rw [abs_le]; constructor <;> linarith, by linarith, by linarith⟩
  cases v with
  | station x j =>
    have : baseOf Q (.station x j) = j := rfl
    rw [this]; simp only [Node.time] at i0 i1 ⊢
    exact ⟨by simp, by linarith, by linarith⟩
  | phys x u a a' s b =>
    cases b with
    | none => exact gen rfl
    | some j =>
      have h := hb x u a a' s j rfl
      have : baseOf Q (.phys x u a a' s (some j)) = j := rfl
      rw [this]; simp only [Node.time] at i0 i1 ⊢
      rw [abs_le] at h
      exact ⟨by rw [abs_le]; constructor <;> linarith [h.1, h.2], by linarith [h.1, h.2], by linarith [h.1, h.2]⟩

/-- the base is at most `1` away, for every box -/
theorem base_near (Q : Box) {v : Node} (hb : ∀ x u a a' s j, v = .phys x u a a' s (some j) → |u - (j : ℝ)| ≤ η / 2) :
    |(baseOf Q v : ℝ) - v.time| ≤ 1 := by
  have e := eta_val
  have gen : v.base? = none → |(baseOf Q v : ℝ) - v.time| ≤ 1 := by
    intro hn
    have f1 := Int.floor_le v.time; have f2 := Int.lt_floor_add_one v.time
    have f3 := Int.le_ceil v.time; have f4 := Int.ceil_lt_add_one v.time
    unfold baseOf; rw [hn]; dsimp only
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  cases v with
  | station x j => show |(j : ℝ) - j| ≤ 1; simp
  | phys x u a a' s b =>
    cases b with
    | none => exact gen rfl
    | some j =>
      have h := hb x u a a' s j rfl
      show |(j : ℝ) - u| ≤ 1
      rw [abs_sub_comm]; linarith

theorem capTime_near (Q : Box) (j : ℤ) {l : ℕ} (h : l ≤ Ms Q.s) : |capTime Q j l - j| ≤ η / 2 := by
  have e := eta_val
  have hM : (0 : ℝ) < 2 * (Ms Q.s + 1) := by positivity
  have h2 : (l : ℝ) ≤ Ms Q.s := by exact_mod_cast h
  have a0 : 0 ≤ η * l / (2 * (Ms Q.s + 1)) := by rw [e]; positivity
  have a1 : η * l / (2 * (Ms Q.s + 1)) ≤ η / 2 := by
    rw [div_le_iff₀ hM, e]; linarith
  unfold capTime
  rw [abs_le]; split_ifs <;> constructor <;> linarith

/-- one cap of a crossing edge: site inside, foot on its face, depth at most `8`; time inside when `Q` is not excluded -/
theorem cap_ok {rk : RankRule} {Q Q₀ : Box} {G : Graph} (hG : GraphOk Q₀ G) (hb : CapBase G)
    {e : Fin G.E} (hc : Crossing Q G e) (hr : rk Q G e ≤ Ms Q.s) :
    let a := capOf rk Q G e
    a.kind = .cap ∧ a.u.x ∈ Q.sites ∧ a.foot = faceFoot a.f a.u.x a.t ∧ faceDepth Q a.f a.u.x a.t ≤ 8 ∧
      ((∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) → 1 < Q.len → Q.t0 < a.t ∧ a.t < Q.t1) := by
  have en := hG.ends e
  have kd := kind_near (hG.kind e)
  have ev := eta_val
  have main : ∀ vin vout : Fin G.N, (G.node vin).In Q → ¬ (G.node vout).In Q →
      |(G.node vin).site.1 - (G.node vout).site.1| ≤ 1 → |(G.node vin).site.2 - (G.node vout).site.2| ≤ 1 →
      |(G.node vin).time - (G.node vout).time| ≤ 4 →
      faceDepth Q (faceOut Q (G.node vout)) (G.node vin).site (capTime Q (baseOf Q (G.node vin)) (rk Q G e)) ≤ 8 ∧
      ((∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) → 1 < Q.len →
        Q.t0 < capTime Q (baseOf Q (G.node vin)) (rk Q G e) ∧ capTime Q (baseOf Q (G.node vin)) (rk Q G e) < Q.t1) := by
    intro vin vout hi ho s1 s2 s3
    have b1 := base_near Q (hb vin)
    have ht := capTime_near Q (baseOf Q (G.node vin)) hr
    set t := capTime Q (baseOf Q (G.node vin)) (rk Q G e)
    rw [abs_le] at ht b1 s3
    refine ⟨?_, fun hx hl => ?_⟩
    swap
    · obtain ⟨-, b2, b3⟩ := base_in hx hl hi (hb vin)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs := hi.1
    unfold Box.sites at hs
    simp only [Finset.mem_product, Finset.mem_Ico] at hs
    rw [abs_le] at s1 s2
    unfold faceOut
    split_ifs with c1 c2 c3 c4 c5 <;> unfold faceDepth <;> dsimp only
    · have : ((G.node vin).site.1 : ℝ) - Q.x1 ≤ 1 := by exact_mod_cast (by omega : (G.node vin).site.1 - Q.x1 ≤ 1)
      linarith
    · have : (Q.x1 : ℝ) + Q.L1 - 1 - (G.node vin).site.1 ≤ 1 := by exact_mod_cast (by omega : Q.x1 + (Q.L1 : ℤ) - 1 - (G.node vin).site.1 ≤ 1)
      linarith
    · have : ((G.node vin).site.2 : ℝ) - Q.x2 ≤ 1 := by exact_mod_cast (by omega : (G.node vin).site.2 - Q.x2 ≤ 1)
      linarith
    · have : (Q.x2 : ℝ) + Q.L2 - 1 - (G.node vin).site.2 ≤ 1 := by exact_mod_cast (by omega : Q.x2 + (Q.L2 : ℤ) - 1 - (G.node vin).site.2 ≤ 1)
      linarith
    · linarith [ht.2, b1.2, s3.2]
    · have : Q.t1 ≤ (G.node vout).time := by
        by_contra h
        refine ho ⟨?_, not_le.1 c5, not_le.1 h⟩
        unfold Box.sites; simp only [Finset.mem_product, Finset.mem_Ico]; omega
      linarith [ht.1, b1.1, s3.1]
  obtain ⟨e1, e2, e3, e4⟩ := en
  obtain ⟨k1, k2, k3⟩ := kd
  rw [← e1, ← e2] at k1 k2
  rw [abs_le] at e3 e4 k3
  have k4 : |(G.node (G.edge e).tl).time - (G.node (G.edge e).hd).time| ≤ 4 := by
    rw [abs_le]; constructor <;> linarith [e3.1, e3.2, e4.1, e4.2, k3.1, k3.2]
  intro a
  by_cases hin : (G.node (G.edge e).hd).In Q
  · have ho : ¬ (G.node (G.edge e).tl).In Q := fun h => hc ⟨fun _ => hin, fun _ => h⟩
    have m := main _ _ hin ho (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm])
    have q1 : a.t = capTime Q (baseOf Q (G.node (G.edge e).hd)) (rk Q G e) := by simp only [a, capOf, if_pos hin]
    have q2 : a.u.x = (G.node (G.edge e).hd).site := by simp only [a, capOf, if_pos hin]
    have q3 : a.f = faceOut Q (G.node (G.edge e).tl) := by simp only [a, capOf, if_pos hin]
    rw [q1, q2, q3]
    refine ⟨rfl, hin.1, ?_, m.1, m.2⟩
    simp only [a, capOf, if_pos hin]
  · have hi : (G.node (G.edge e).tl).In Q := by by_contra h; exact hc ⟨fun x => absurd x h, fun x => absurd x hin⟩
    have m := main _ _ hi hin k1 k2 k4
    have q1 : a.t = capTime Q (baseOf Q (G.node (G.edge e).tl)) (rk Q G e) := by simp only [a, capOf, if_neg hin]
    have q2 : a.u.x = (G.node (G.edge e).tl).site := by simp only [a, capOf, if_neg hin]
    have q3 : a.f = faceOut Q (G.node (G.edge e).hd) := by simp only [a, capOf, if_neg hin]
    rw [q1, q2, q3]
    refine ⟨rfl, hi.1, ?_, m.1, m.2⟩
    simp only [a, capOf, if_neg hin]

open Classical in
theorem capsOf_len (rk : RankRule) (Q : Box) (G : Graph) : (capsOf rk Q G).length = (Finset.univ.filter (Crossing Q G)).card := by
  unfold capsOf
  rw [List.length_map]
  have h : (Finset.univ.filter (Crossing Q G)) = ((List.finRange G.E).filter fun e => decide (Crossing Q G e)).toFinset := by
    ext e; simp
  rw [h, List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
theorem mem_capsOf {rk : RankRule} {Q : Box} {G : Graph} {a : Action} (h : a ∈ capsOf rk Q G) : ∃ e, Crossing Q G e ∧ a = capOf rk Q G e := by
  unfold capsOf at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact ⟨e, by simpa using (List.mem_filter.1 he).2, rfl⟩

theorem ordMove_dn {a b a' b' : Letter} (h : ordMove a b a' b' = true) : |a'.n - a.n| = 1 ∧ |b'.n - b.n| = 1 := by
  cases a <;> cases b <;> cases a' <;> cases b' <;> first | (exact absurd h (by decide)) | decide

/-- the half-actions of a free history with allowed labels -/
theorem half_ok {R : Finset Site} {Q : Box} {fl : FreeList} (hf : ∀ i, (fl.2.2 i).ok R) {a : Action} (ha : a ∈ halves Q fl) :
    a.kind = .half ∧ a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.f.temporal = false ∧ |a.u.dn| = 1 ∧ a.foot = faceFoot a.f a.u.x a.t ∧
    (match a.f with
      | .x1lo => a.u.x.1 = Q.x1 | .x1hi => a.u.x.1 = Q.x1 + Q.L1 - 1 | .x2lo => a.u.x.2 = Q.x2 | .x2hi => a.u.x.2 = Q.x2 + Q.L2 - 1
      | _ => True) := by
  unfold halves at ha
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ha
  have ok := hf i
  revert hi ok
  cases fl.2.2 i with
  | pin x a a' => intro hi; simp at hi
  | move x h l b l' b' =>
    intro hi ok
    obtain ⟨-, -, om⟩ := ok
    obtain ⟨d1, d2⟩ := ordMove_dn om
    have hs : ∀ y : Site, y ∈ Q.sites ↔ (Q.x1 ≤ y.1 ∧ y.1 < Q.x1 + Q.L1) ∧ Q.x2 ≤ y.2 ∧ y.2 < Q.x2 + Q.L2 := by
      intro y; unfold Box.sites; simp only [Finset.mem_product, Finset.mem_Ico]
    cases h
    all_goals
      simp only [Bool.false_eq_true, if_false, if_true] at hi
      by_cases ht : Q.t0 < fl.2.1 i ∧ fl.2.1 i < Q.t1
      swap
      · rw [if_neg ht] at hi; simp at hi
      rw [if_pos ht] at hi
      split_ifs at hi with h1 h2
      · rw [List.mem_singleton] at hi; subst hi
        obtain ⟨p, q⟩ := h1
        refine ⟨rfl, p, ht.1, ht.2, rfl, d1, rfl, ?_⟩
        rw [hs] at p q; dsimp only [nbr, reduceIte, Bool.false_eq_true, if_false, if_true] at q ⊢
        simp only [reduceIte, Bool.false_eq_true] at q
        omega
      · rw [List.mem_singleton] at hi; subst hi
        obtain ⟨p, q⟩ := h2
        refine ⟨rfl, q, ht.1, ht.2, rfl, d2, rfl, ?_⟩
        rw [hs] at p q; dsimp only [nbr] at q ⊢
        simp only [reduceIte, Bool.false_eq_true] at q ⊢
        omega
      · simp at hi

open Classical in
/-- **field `wf`, proved** -/
theorem need_WF {rk : RankRule} (hk : FH.RankOk rk) : FH.U.Need_WF rk := by
  intro c w Cb hw hb fl hfl ph x u v hu hp
  set Q := cand ph x u v
  have hl : 1 < Q.len := by
    show 1 < if 0 < u then u else 1
    rw [if_pos (by linarith)]; linarith
  have hT := hp.1
  have hx := hT.1.1
  have hcap : (candRec rk (w.h fl) Q).caps = capsOf rk Q w.G := by
    unfold Record.caps candRec
    dsimp only
    rw [List.filter_append]
    have h1 : (halves Q (w.h fl).fl).filter (fun a => decide (a.kind = .cap)) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha
      have := (half_ok (R := w.Q.sites) (fl := fl) hfl ha).1
      simp [this]
    have h2 : (capsOf rk Q (w.h fl).G).filter (fun a => decide (a.kind = .cap)) = capsOf rk Q w.G := by
      rw [List.filter_eq_self.2]; · rfl
      intro a ha
      obtain ⟨e, -, rfl⟩ := mem_capsOf ha
      simp [capOf]
    rw [h1, h2, List.nil_append]
  have hcard : (Finset.univ.filter (Crossing Q w.G)).card ≤ Ms Q.s := by
    have := hT.2.1; rw [hcap, capsOf_len] at this; convert this
  intro a ha
  rcases List.mem_append.1 (show a ∈ halves Q fl ++ capsOf rk Q w.G from ha) with ha | ha
  · obtain ⟨k, s, t0, t1, f, d, ft, r⟩ := half_ok (R := w.Q.sites) hfl ha
    refine ⟨s, t0, t1, fun _ => ⟨f, d⟩, fun _ => ?_⟩
    revert f r ft
    cases a.f <;> intro f ft r <;> simp only [faceFoot] at ft <;> first | exact ⟨ft, fun _ => r⟩ | exact ft
  · obtain ⟨e, hc, rfl⟩ := mem_capsOf ha
    obtain ⟨k, s, ft, -, tt⟩ := cap_ok hw.graph.toGraphOk hb hc ((hk Q w.G (by convert hcard)).1 e hc).2
    obtain ⟨t0, t1⟩ := tt hx hl
    refine ⟨s, t0, t1, fun h => (by rw [k] at h; exact absurd h (by decide)), fun _ => ?_⟩
    revert ft
    cases (capOf rk Q w.G e).f <;> intro ft <;> simp only [faceFoot] at ft <;>
      first | exact ⟨ft, fun h => (by rw [k] at h; exact absurd h (by decide))⟩ | exact ft

open Classical in
/-- a wall whose caps are those of a graph has them within `8` of their faces -/
theorem capsNear_of {rk : RankRule} (hk : FH.RankOk rk) {Q : Box} {G : Graph} {lam : Record} (hG : GraphOk Q G) (hb : CapBase G)
    (hm : lam.caps.length ≤ Ms Q.s) (hp : lam.caps.Perm (capsOf rk Q G)) : CapsNear Q lam := by
  intro a ha hc
  have h1 : a ∈ lam.caps := List.mem_filter.2 ⟨ha, by simpa using hc⟩
  obtain ⟨e, he, rfl⟩ := mem_capsOf (hp.mem_iff.1 h1)
  have hcard : (Finset.univ.filter (Crossing Q G)).card ≤ Ms Q.s := by
    rw [hp.length_eq, capsOf_len] at hm; convert hm
  exact (cap_ok hG hb he ((hk Q G (by convert hcard)).1 e he).2).2.2.2.1

/-- **field `caps`, proved** -/
theorem need_CapsNear {rk : RankRule} (hk : FH.RankOk rk) (X : Fixd) : FH.U.Need_CapsNear rk X := by
  intro c w e hf
  obtain ⟨-, ha, hp⟩ := hf.adm
  exact capsNear_of hk hf.graph.1.toGraphOk hf.graph.2 ha.2.2.1.2.1 hp
#print axioms need_WF
#print axioms need_CapsNear
end FH.W
