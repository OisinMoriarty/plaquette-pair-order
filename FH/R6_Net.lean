/-
FH.R6_Net: **the net pin count of the wall is the total change of charge of the interior actions** (`net_eq`; Lemma B.5, used in C.2: "every contributing list has M ≥ |m|, counting prescribed sources"), for a glued history of `pmC`. For every position of the cube, also with a time face at the seam. No axioms, no `sorry`.
-/
import FH.R6_Arc
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-! ## sites of the base -/
lemma tp_eq {x y : Site} : tp d x = tp d y ↔ (∃ k : ℤ, x.1 = y.1 + d * k) ∧ ∃ k : ℤ, x.2 = y.2 + d * k := by
  have hd : (0:ℤ) < d := by have := NeZero.pos d; omega
  have e : ∀ a b : ℤ, (a % d).toNat = (b % d).toNat ↔ ∃ k : ℤ, a = b + d * k := fun a b => by
    have h1 := Int.emod_nonneg a hd.ne'; have h2 := Int.emod_nonneg b hd.ne'
    constructor
    · intro h
      have : a % d = b % d := by omega
      obtain ⟨k, hk⟩ := Int.ModEq.dvd (show b ≡ a [ZMOD d] from this.symm)
      exact ⟨k, by linarith⟩
    · rintro ⟨k, rfl⟩; rw [Int.add_mul_emod_self_left]
  unfold tp; simp only [Prod.mk.injEq, Fin.mk.injEq]; rw [e, e]
lemma tp_val (x : Pl d) : tp d (((x.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ)) = x := by
  have e : ∀ n : Fin d, (((n : ℕ) : ℤ) % d).toNat = n := fun n => by rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast n.2)]; simp
  unfold tp; ext <;> simp only [e]
lemma cdf_ex {L : ℕ} (o u : ℤ) : |cdf d ((u:ℝ) - (o + ((L:ℝ) - 1) / 2))| < L / 2 ↔ ∃ k : ℤ, o ≤ u + d * k ∧ u + d * k < o + L := by
  have tr : ∀ k : ℤ, (|(u:ℝ) + d * k - (o + ((L:ℝ) - 1) / 2)| < L / 2) ↔ (o ≤ u + d * k ∧ u + d * k < o + L) := fun k => by
    rw [abs_lt]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : ((o - 1 : ℤ) : ℝ) < ((u + d * k : ℤ) : ℝ) := by push_cast; linarith
      have h2' : ((u + d * k : ℤ) : ℝ) < ((o + L : ℤ) : ℝ) := by push_cast; linarith
      have a : o - 1 < u + d * k := by exact_mod_cast h1'
      have b : u + d * k < o + L := by exact_mod_cast h2'
      exact ⟨by omega, b⟩
    · rintro ⟨h1, h2⟩
      have a : ((o : ℤ) : ℝ) ≤ ((u + d * k : ℤ) : ℝ) := by exact_mod_cast h1
      have b : ((u + d * k : ℤ) : ℝ) ≤ ((o + L - 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : u + d * k ≤ o + L - 1)
      push_cast at a b; constructor <;> linarith
  constructor
  · intro h
    refine ⟨-round (((u:ℝ) - (o + ((L:ℝ) - 1) / 2)) / d), (tr _).1 ?_⟩
    unfold cdf at h; refine lt_of_eq_of_lt (congrArg _ ?_) h; push_cast; ring
  · rintro ⟨k, h⟩
    refine (cdf_min (p := d) dpos _ (-k)).trans_lt (lt_of_eq_of_lt (congrArg _ ?_) ((tr k).2 h)); push_cast; ring
/-- the sites of the cube are the sites of the torus in the base -/
lemma inS_iff (Q : Box) (x : Pl d) : inS Q x ↔ ∃ z ∈ Q.sites, tp d z = x := by
  have e1 := cdf_ex (d := d) (L := Q.L1) Q.x1 ((x.1 : ℕ) : ℤ); have e2 := cdf_ex (d := d) (L := Q.L2) Q.x2 ((x.2 : ℕ) : ℤ)
  unfold inS
  rw [show ((x.1 : ℕ) : ℝ) = (((x.1 : ℕ) : ℤ) : ℝ) by push_cast; rfl, show ((x.2 : ℕ) : ℝ) = (((x.2 : ℕ) : ℤ) : ℝ) by push_cast; rfl, e1, e2]
  constructor
  · rintro ⟨⟨k, h⟩, k', h'⟩
    refine ⟨(((x.1 : ℕ) : ℤ) + d * k, ((x.2 : ℕ) : ℤ) + d * k'), ?_, ?_⟩
    · simp only [Box.sites, Finset.mem_product, Finset.mem_Ico]; exact ⟨h, h'⟩
    · conv_rhs => rw [← tp_val x]
      exact tp_eq.2 ⟨⟨k, rfl⟩, k', rfl⟩
  · rintro ⟨z, hz, h⟩
    rw [← tp_val x] at h
    obtain ⟨⟨k, h1⟩, k', h2⟩ := tp_eq.1 h
    simp only [Box.sites, Finset.mem_product, Finset.mem_Ico] at hz
    exact ⟨⟨k, by simp only at h1; omega⟩, k', by simp only at h2; omega⟩
lemma tp_injOn (Q : Box) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) : Set.InjOn (tp d) (Q.sites : Set Site) := by
  intro z hz z' hz' h
  obtain ⟨⟨k, e1⟩, k', e2⟩ := tp_eq.1 h
  simp only [Finset.mem_coe, Box.sites, Finset.mem_product, Finset.mem_Ico] at hz hz'
  have hd : (0:ℤ) < d := by have := NeZero.pos d; omega
  have z0 : ∀ {k a b o : ℤ} {L : ℕ}, L ≤ d → a = b + d * k → o ≤ a ∧ a < o + L → o ≤ b ∧ b < o + L → a = b := fun {k a b o L} hL e ha hb => by
    have : k = 0 := by
      by_contra hk
      rcases lt_or_gt_of_ne hk with q | q
      · have : (d:ℤ) * k ≤ d * (-1) := mul_le_mul_of_nonneg_left (by omega) hd.le
        have : (L:ℤ) ≤ d := by exact_mod_cast hL
        omega
      · have : (d:ℤ) * 1 ≤ d * k := mul_le_mul_of_nonneg_left (by omega) hd.le
        have : (L:ℤ) ≤ d := by exact_mod_cast hL
        omega
    rw [this] at e; simpa using e
  exact Prod.ext (z0 h1 e1 hz.1 hz'.1) (z0 h2 e2 hz.2 hz'.2)
open Classical in
/-- the base as a set of sites of the torus -/
def bs (Q : Box) (d : ℕ) [NeZero d] : Finset (Pl d) := Finset.univ.filter fun x => inS Q x
lemma mem_bs {Q : Box} {x : Pl d} : x ∈ bs Q d ↔ inS Q x := by classical exact ⟨fun h => (Finset.mem_filter.1 h).2, fun h => Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
lemma sum_sites (Q : Box) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (f : Pl d → ℤ) : ∑ z ∈ Q.sites, f (tp d z) = ∑ x ∈ bs Q d, f x :=
  Finset.sum_nbij (tp d) (fun z hz => mem_bs.2 ((inS_iff Q _).2 ⟨z, hz, rfl⟩)) (tp_injOn Q h1 h2) (fun x hx => by
    obtain ⟨z, hz, h⟩ := (inS_iff Q x).1 (mem_bs.1 hx); exact ⟨z, hz, h⟩) fun _ _ => rfl
lemma bs_card (Q : Box) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) : (bs Q d).card = Q.L1 * Q.L2 := by
  have : bs Q d = Q.sites.image (tp d) := by
    ext x; rw [mem_bs, inS_iff, Finset.mem_image]
  rw [this, Finset.card_image_of_injOn (tp_injOn Q h1 h2)]; simp [Box.sites]

/-! ## charge of one action in the base -/
def dA (a : Ac d) (x : Pl d) : ℤ := (tu a x).elim 0 fun p => p.2.n - p.1.n
/-- change of charge of an action -/
def dnA (a : Ac d) : ℤ := ((uo a).map fun u => u.2.2.n - u.2.1.n).sum
lemma dnx_eq (ω : Hs d) (x i) : dnx ω x i = dA (ω.1.2.2 i) x := by
  unfold dnx dA At outL inL
  rcases Option.eq_none_or_eq_some (tu (ω.1.2.2 i) x) with h | ⟨p, h⟩
  · rw [if_neg (by rw [h]; simp), h]; rfl
  · rw [if_pos (by rw [h]; rfl), h]; rfl
lemma dA_sum {a : Ac d} (nd : ((uo a).map (·.1)).Nodup) (S : Finset (Pl d)) : ∑ x ∈ S, dA a x = ((uo a).map fun u => if u.1 ∈ S then u.2.2.n - u.2.1.n else 0).sum := by
  unfold dA tu
  generalize uo a = L at nd ⊢
  induction L with
  | nil => simp
  | cons u L ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.map_cons, List.sum_cons, ← ih nd.2]
    have h : ∀ x, ((((u :: L).find? fun u => decide (u.1 = x)).map (·.2)).elim 0 fun p => p.2.n - p.1.n) = (if x = u.1 then u.2.2.n - u.2.1.n else 0) + (((L.find? fun u => decide (u.1 = x)).map (·.2)).elim 0 fun p : Letter × Letter => p.2.n - p.1.n) := fun x => by
      by_cases hx : u.1 = x
      · have : L.find? (fun u => decide (u.1 = x)) = none := List.find?_eq_none.2 fun v hv q => nd.1 (List.mem_map.2 ⟨v, hv, by have := of_decide_eq_true q; rw [this, hx]⟩)
        rw [List.find?_cons_of_pos (by simp [hx]), this, if_pos hx.symm]; simp
      · rw [List.find?_cons_of_neg (by simp [hx]), if_neg fun q => hx q.symm, zero_add]
    rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, Finset.sum_ite_eq']
lemma nbr_ne (h2 : 2 ≤ d) (x : Site) (h : Bool) : tp d x ≠ tp d (nbr x h) := fun he => by
  obtain ⟨⟨k, e1⟩, k', e2⟩ := tp_eq.1 he
  have hd : (2:ℤ) ≤ d := by exact_mod_cast h2
  have z : ∀ k : ℤ, (d:ℤ) * k ≠ -1 := fun k q => by
    have : (d:ℤ) ∣ 1 := ⟨-k, by linarith⟩
    have := Int.le_of_dvd one_pos this; omega
  cases h <;> simp only [nbr, if_true, if_false, Bool.false_eq_true] at e1 e2
  · exact z k' (by omega)
  · exact z k (by omega)
lemma uo_nd (h2 : 2 ≤ d) {a : Ac d} (hg : gd a) : ((uo a).map (·.1)).Nodup := by
  cases a with
  | inr p => obtain ⟨x, a, a', s, rfl⟩ := hg; simp [uo]
  | inl e =>
    obtain ⟨e, he⟩ := e
    cases e with
    | pin x a a' => simp [uo, FreeEvent.units]
    | move x h a b a' b' => simp only [uo, FreeEvent.units, List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]; exact nbr_ne h2 x h
lemma dA_all (h2 : 2 ≤ d) {a : Ac d} (hg : gd a) {Q : Box} (h : ∀ u ∈ uo a, inS Q u.1) : ∑ x ∈ bs Q d, dA a x = dnA a := by
  rw [dA_sum (uo_nd h2 hg)]; unfold dnA
  exact congrArg List.sum (List.map_congr_left fun u hu => if_pos (mem_bs.2 (h u hu)))

/-! ## the half-actions of the record -/
lemma sumDn_app (l l' : List Action) : sumDn (l ++ l') = sumDn l + sumDn l' := by unfold sumDn; simp
lemma sumDn_fm {α : Type*} (l : List α) (f : α → List Action) : sumDn (l.flatMap f) = (l.map fun a => sumDn (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, sumDn_app, ih]; simp
lemma filt_one (Q : Box) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) {z : Site} (hz : z ∈ Q.sites) : (Q.sites.toList.filter fun z' => decide (tp d z' = tp d z)) = [z] := by
  classical
  have nd : (Q.sites.toList.filter fun z' => decide (tp d z' = tp d z)).Nodup := (Finset.nodup_toList _).filter _
  refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup nd (List.nodup_singleton z)).2 fun z' => ?_)
  simp only [List.mem_filter, Finset.mem_toList, decide_eq_true_eq, List.mem_singleton]
  exact ⟨fun h => tp_injOn Q h1 h2 h.1 hz h.2, fun h => by rw [h]; exact ⟨hz, rfl⟩⟩
/-- the record is made action by action; the part of an exterior action in the time interval is its change of charge in the base -/
lemma hlf_ex (Q : Box) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (hd : 2 ≤ d) : ∃ f : ℝ × Ac d → List Action, (∀ e : ExB d J, (rcB Q e).acts = (acs e.2.2.1).flatMap f) ∧
    (∀ a, ¬ inT Q J a.1 → sumDn (f a) = 0) ∧ ∀ a, gd a.2 → inT Q J a.1 → ¬ inA Q J a → sumDn (f a) = ∑ x ∈ bs Q d, dA a.2 x := by
  classical
  refine ⟨_, fun e => rfl, fun a ht => by dsimp only; rw [if_neg fun h => ht h.1]; rfl, fun a hg ht ho => ?_⟩
  dsimp only
  have ho' : ∃ v ∈ uo a.2, ¬ inS Q v.1 := by by_contra h; push_neg at h; exact ho ⟨ht, h⟩
  rw [dA_sum (uo_nd hd hg)]
  obtain ⟨t, a⟩ := a
  cases a with
  | inr p =>
    obtain ⟨x, a, a', s, rfl⟩ := hg
    obtain ⟨v, hv, hv'⟩ := ho'
    simp only [uo, List.mem_singleton] at hv; subst hv
    rw [if_neg (by simp [isMk])]
    simp [uo, mem_bs, hv', sumDn]
  | inl e =>
    rw [if_pos ⟨ht, rfl⟩]
    rw [sumDn_fm]
    refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
    by_cases hS : inS Q u.1
    · rw [if_pos (mem_bs.2 hS)]
      obtain ⟨z, hz, hzu⟩ := (inS_iff Q u.1).1 hS
      rw [← hzu, filt_one Q h1 h2 hz]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      -- the other unit is at a neighbour outside
      let ot : Site → Prop := fun z' => z' ∉ Q.sites ∧ ∃ v ∈ uo (Sum.inl e : Ac d), v.1 = tp d z' ∧ ¬ inS Q v.1
      have key : ot (z.1 - 1, z.2) ∨ ot (z.1 + 1, z.2) ∨ ot (z.1, z.2 - 1) ∨ ot (z.1, z.2 + 1) := by
        obtain ⟨v, hv, hv'⟩ := ho'
        have mk : ∀ z' : Site, tp d z' = v.1 → ot z' := fun z' h => ⟨fun hm => hv' ((inS_iff Q _).2 ⟨z', hm, h⟩), v, hv, h.symm, hv'⟩
        obtain ⟨e, he⟩ := e
        cases e with
        | pin x a a' =>
          simp only [uo, FreeEvent.units, List.map_cons, List.map_nil, List.mem_singleton] at hu hv
          rw [hv, ← hu] at hv'; exact absurd hS hv'
        | move x h a b a' b' =>
          simp only [uo, FreeEvent.units, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hu hv
          rcases hu with hu | hu <;> rcases hv with hv | hv
          · rw [hv, ← hu] at hv'; exact absurd hS hv'
          · rw [hu] at hzu; obtain ⟨⟨k, e1⟩, k', e2⟩ := tp_eq.1 hzu
            cases h
            · right; right; right; refine mk _ ?_; rw [hv]; exact tp_eq.2 ⟨⟨k, e1⟩, k', by simp only [nbr, if_false, Bool.false_eq_true]; omega⟩
            · right; left; refine mk _ ?_; rw [hv]; exact tp_eq.2 ⟨⟨k, by simp only [nbr, if_true]; omega⟩, k', e2⟩
          · rw [hu] at hzu; obtain ⟨⟨k, e1⟩, k', e2⟩ := tp_eq.1 hzu
            cases h
            · right; right; left; refine mk _ ?_; rw [hv]
              simp only [nbr, if_false, Bool.false_eq_true] at e1 e2
              exact tp_eq.2 ⟨⟨k, e1⟩, k', by simp only; omega⟩
            · left; refine mk _ ?_; rw [hv]
              simp only [nbr, if_true] at e1 e2
              exact tp_eq.2 ⟨⟨k, by simp only; omega⟩, k', e2⟩
          · rw [hv, ← hu] at hv'; exact absurd hS hv'
      have key' := key
      simp only [ot] at key'
      split_ifs with c1 c2 c3 c4
      · simp [sumDn, Unit1.dn]
      · simp [sumDn, Unit1.dn]
      · simp [sumDn, Unit1.dn]
      · simp [sumDn, Unit1.dn]
      · exact absurd key (by rintro (h | h | h | h) <;> [exact c1 h; exact c2 h; exact c3 h; exact c4 h])
    · rw [if_neg fun h => hS (mem_bs.1 h)]
      have : (Q.sites.toList.filter fun z => decide (tp d z = u.1)) = [] := List.filter_eq_nil_iff.2 fun z hz h => hS ((inS_iff Q _).2 ⟨z, Finset.mem_toList.1 hz, of_decide_eq_true h⟩)
      rw [this]; rfl

/-! ## the net count -/
lemma sum_acs (ω : Hs d) (p : ℝ × Ac d → Bool) (f : ℝ × Ac d → ℤ) : (((acs ω).filter p).map f).sum = ∑ i, if p (ω.2 i, ω.1.2.2 i) = true then f (ω.2 i, ω.1.2.2 i) else 0 := by
  have h : ∀ l : List (ℝ × Ac d), ((l.filter p).map f).sum = (l.map fun a => if p a = true then f a else 0).sum := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => cases h : p a <;> simp [List.filter_cons, h, ih]
  rw [h]; unfold acs; rw [List.map_ofFn, List.sum_ofFn]; rfl
open Classical in
theorem net_eq {Q : Box} (hL : Q.len < J) (h1 : Q.L1 ≤ d) (h2 : Q.L2 ≤ d) (hd : 2 ≤ d) {e : ExB d J} {ω : Hs d} (hc : Can J ω) (hK : Kin Q J e.1 e.2.1 ω)
    (ha : acs e.2.2.1 = (acs ω).filter fun a => ¬ inA Q J a) : netCount Q (rcB Q e) = ∑ i, if inA Q J (ω.2 i, ω.1.2.2 i) then dnA (ω.1.2.2 i) else 0 := by
  obtain ⟨K1, K2, K3⟩ := hK
  obtain ⟨f, f1, f2, f3⟩ := hlf_ex (J := J) Q h1 h2 hd
  have a := md_pos (J := J) Q.t0; have b := mdR_pos (J := J) Q.t1
  -- one site
  have one : ∀ x ∈ bs Q d, ((e.2.1 x).n - (e.1 x).n : ℤ) = ∑ i, if inT Q J (ω.2 i) then dnx ω x i else 0 := fun x hx => by
    have hS := mem_bs.1 hx
    obtain ⟨w0, w1⟩ := K2 x hS
    have cons : ∀ i, inT Q J (ω.2 i) → At ω x i → vm ω x (ω.2 i) = inL ω x i := fun i hi hA => by
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hA
      rw [K1 i x p hp ⟨hS, hi⟩]; unfold inL; rw [hp]; rfl
    have iT : ∀ i, inT Q J (ω.2 i) ↔ _ := fun i => inT_iff Q hL (hc.tm i).1 (hc.tm i).2
    rcases arc (J := J) Q hL with ⟨h, h'⟩ | ⟨h, h'⟩
    · have iT' : ∀ i, inT Q J (ω.2 i) ↔ md J Q.t0 < ω.2 i ∧ ω.2 i < mdR J Q.t1 := fun i => by have := iT i; rwa [if_neg h'] at this
      have := tele hc (x := x) _ (show md J Q.t0 < mdR J Q.t1 by rw [h]; linarith [Q.hlen]) rfl fun i p q hA => cons i ((iT' i).2 ⟨p, q⟩) hA
      rw [w1, w0] at this; rw [this]; exact Finset.sum_congr rfl fun i _ => by simp only [iT' i]
    · have iT' : ∀ i, inT Q J (ω.2 i) ↔ md J Q.t0 < ω.2 i ∨ ω.2 i < mdR J Q.t1 := fun i => by have := iT i; rwa [if_pos h'] at this
      have t1 := tele hc (x := x) _ a.2 rfl fun i p q hA => cons i ((iT' i).2 (.inl p)) hA
      have t2 := tele hc (x := x) _ b.1 rfl fun i p q hA => cons i ((iT' i).2 (.inr q)) hA
      have e1 : vm ω x J = vl ω x J := by
        by_cases hs : ∃ i, ω.2 i < J ∧ At ω x i
        · obtain ⟨i, p1, p2, p3⟩ := last_ex (· < (J:ℝ)) hs
          rw [vm_last p1 p2 p3, vl_last p1.le p2 fun j _ hj => p3 j (hc.tm j).2 hj]
        · push_neg at hs
          rw [vm_none hs, vl_none fun j _ => hs j (hc.tm j).2]
      have e2 : vl ω x 0 = ω.1.2.1 x := vl_none fun j hj => absurd (hc.tm j).1 (not_lt.2 hj)
      rw [e1, K3 x ⟨hS, h'⟩, w0] at t1; rw [e2, w1] at t2
      have : ((e.2.1 x).n - (e.1 x).n : ℤ) = ((ω.1.2.1 x).n - (e.1 x).n) + ((e.2.1 x).n - (ω.1.2.1 x).n) := by ring
      rw [this, t1, t2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have dj : ¬ (md J Q.t0 < ω.2 i ∧ ω.2 i < mdR J Q.t1) := fun q => by rw [h] at q; linarith [q.1, q.2]
      simp only [iT' i, (hc.tm i).1, (hc.tm i).2, and_true, true_and]
      by_cases p : md J Q.t0 < ω.2 i
      · rw [if_pos p, if_neg fun q => dj ⟨p, q⟩, if_pos (.inl p), add_zero]
      · by_cases q : ω.2 i < mdR J Q.t1
        · rw [if_neg p, if_pos q, if_pos (.inr q), zero_add]
        · rw [if_neg p, if_neg q, if_neg (by rintro (h | h) <;> [exact p h; exact q h]), zero_add]
  have wh : count Q.sites (rcB Q e).whi = ∑ x ∈ bs Q d, (e.2.1 x).n := by
    rw [← sum_sites Q h1 h2 fun x => (e.2.1 x).n]
    exact Finset.sum_congr rfl fun z hz => by show Letter.n (if z ∈ Q.sites then e.2.1 (tp d z) else .e) = _; rw [if_pos hz]
  have wl : count Q.sites (rcB Q e).wlo = ∑ x ∈ bs Q d, (e.1 x).n := by
    rw [← sum_sites Q h1 h2 fun x => (e.1 x).n]
    exact Finset.sum_congr rfl fun z hz => by show Letter.n (if z ∈ Q.sites then e.1 (tp d z) else .e) = _; rw [if_pos hz]
  unfold netCount
  rw [wh, wl, ← Finset.sum_sub_distrib, Finset.sum_congr rfl one, Finset.sum_comm, f1, sumDn_fm, ha, sum_acs ω, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have sw : (∑ x ∈ bs Q d, if inT Q J (ω.2 i) then dnx ω x i else 0) = if inT Q J (ω.2 i) then ∑ x ∈ bs Q d, dA (ω.1.2.2 i) x else 0 := by
    split_ifs
    · exact Finset.sum_congr rfl fun x _ => dnx_eq ω x i
    · exact Finset.sum_const_zero
  rw [sw]; simp only [decide_eq_true_eq]
  by_cases hi : inA Q J (ω.2 i, ω.1.2.2 i)
  · rw [if_pos hi.1, if_neg (not_not.2 hi), if_pos hi, dA_all hd (hc.gd i) hi.2, sub_zero]
  · rw [if_pos hi, if_neg hi]
    by_cases ht : inT Q J (ω.2 i)
    · rw [if_pos ht, f3 _ (hc.gd i) ht hi, sub_self]
    · rw [if_neg ht, f2 _ ht, sub_self]
end FH.R6
#print axioms FH.R6.net_eq
