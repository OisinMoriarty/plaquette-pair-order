/-
FH.R4_Refl3: the lift `liftH` of a torus history, site by site (`mem_raw`), and its agreement with the lift of an image under a bijection of the sites (`agree_lift`).
No axioms, no `sorry`.
-/
import FH.R4_Refl2
import FH.G_Torus
noncomputable section
namespace FH.R4
open FH FHG
theorem mem_cps {m : ℤ} (hm : 0 ≤ m) {c : ℤ × ℤ × ℤ} : c ∈ cps m ↔ (-m ≤ c.1 ∧ c.1 ≤ m) ∧ (-m ≤ c.2.1 ∧ c.2.1 ≤ m) ∧ (-m ≤ c.2.2 ∧ c.2.2 ≤ m) := by
  have r : ∀ a : ℤ, a ∈ (List.range (2 * m.toNat + 1)).map (fun i => (i : ℤ) - m) ↔ -m ≤ a ∧ a ≤ m := fun a => by
    simp only [List.mem_map, List.bind_eq_flatMap, List.mem_flatMap, List.mem_range, List.pure_def, List.mem_singleton]
    constructor
    · rintro ⟨i, ⟨k, hk, rfl⟩, rfl⟩; omega
    · intro h; exact ⟨a + m, ⟨(a + m).toNat, by omega, by omega⟩, by omega⟩
  obtain ⟨a, b, c⟩ := c
  unfold cps; simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a', ha, b', hb, hc⟩
    rw [List.mem_map] at hc; obtain ⟨c', hc, h⟩ := hc
    obtain ⟨rfl, rfl, rfl⟩ : a' = a ∧ b' = b ∧ c' = c := by simpa using h
    exact ⟨(r _).1 ha, (r _).1 hb, (r _).1 hc⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨a, (r _).2 h1, b, (r _).2 h2, List.mem_map.2 ⟨c, (r _).2 h3, rfl⟩⟩
theorem cps_nodup : (cps 3).Nodup := by decide +kernel
section
variable {d J : ℕ} {n : ℕ}
theorem ok_rng {f : FreeEvent} (h : okT d f) {u : Unit1} (hu : u ∈ f.units) : (0 ≤ u.x.1 ∧ u.x.1 ≤ d) ∧ (0 ≤ u.x.2 ∧ u.x.2 ≤ d) := by
  cases f with
  | move x hr a b a' b' =>
    have := h.1
    simp only [tbox, Box.sites, Finset.mem_product, Finset.mem_Ico, zero_add] at this
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · dsimp only; omega
    · cases hr <;> simp only [nbr] <;> simp <;> omega
  | pin x a a' =>
    have := h.1
    simp only [tbox, Box.sites, Finset.mem_product, Finset.mem_Ico, zero_add] at this
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu
    subst hu; dsimp only; omega
theorem nbr_red (hd : 2 ≤ d) (x : Site) (hr : Bool) : redT d x ≠ redT d (nbr x hr) := by
  intro h
  have k : ∀ a : ℤ, a % d ≠ (a + 1) % d := fun a h => by
    have : ((a + 1) - a) % d = 0 := Int.emod_eq_zero_of_dvd (Int.ModEq.dvd h)
    rw [show a + 1 - a = 1 by ring, Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast (by omega : 1 < d))] at this
    exact one_ne_zero this
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  cases hr <;> simp only [redT, nbr] at h1 h2 <;> simp at h1 h2
  · exact k _ h2
  · exact k _ h1
theorem unit_inj (hd : 2 ≤ d) {f : FreeEvent} {u v : Unit1} (hu : u ∈ f.units) (hv : v ∈ f.units) (h : redT d u.x = redT d v.x) : u = v := by
  cases f with
  | move x hr a b a' b' =>
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · exact absurd h (nbr_red hd _ _)
    · exact absurd h.symm (nbr_red hd _ _)
    · rfl
  | pin x a a' =>
    simp only [FreeEvent.units, List.mem_cons, List.not_mem_nil, or_false] at hu hv
    rw [hu, hv]
theorem unit_one (hd : 2 ≤ d) (f : FreeEvent) (g : Unit1 → Unit1) (hg : ∀ u v, (g u).x = (g v).x → redT d u.x = redT d v.x) (x : Site) : ((f.units.map g).filter fun u => decide (u.x = x)).length ≤ 1 := by
  cases f with
  | move y hr a b a' b' =>
    simp only [FreeEvent.units, List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, decide_eq_true_eq]
    split_ifs with h1 h2
    · exact absurd (hg _ _ (h1.trans h2.symm)) (nbr_red hd _ _)
    all_goals simp
  | pin y a a' => exact (List.length_filter_le _ _).trans (by simp [FreeEvent.units])
/-- the actions on the torus -/
def bT (d : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed := List.ofFn fun i => ⟨ts i, tunits d (ev i), (ev i).isPin⟩
def b0 (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed := List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩
open Classical in
/-- the actions of the lift, before the ordering -/
def raw (d J : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed := (cps 3).flatMap fun c => if c.2.2 < -2 ∨ 2 < c.2.2 then [] else
    (b0 ts ev).map fun a => ⟨a.t + c.2.2 * J, (a.us.map (shU d c)).filter (fun u => decide (winS d u.x)), a.pin⟩
theorem liftH_eq (w : Word) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : liftH d J w (b0 ts ev) = ⟨w, chron (raw d J ts ev)⟩ := rfl
open Classical in
def rawE (d J : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (c : ℤ × ℤ × ℤ) (i : Fin n) : Timed := ⟨ts i + c.2.2 * J, ((ev i).units.map (shU d c)).filter (fun u => decide (winS d u.x)), (ev i).isPin⟩
theorem mem_raw (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (a : Timed) : a ∈ raw d J ts ev ↔ ∃ c ∈ cps 3, (-2 ≤ c.2.2 ∧ c.2.2 ≤ 2) ∧ ∃ i, a = rawE d J ts ev c i := by
  unfold raw; rw [List.mem_flatMap]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  by_cases h : c.2.2 < -2 ∨ 2 < c.2.2
  · rw [if_pos h]; simp only [List.not_mem_nil, false_iff]; rintro ⟨h', -⟩; omega
  · rw [if_neg h]; unfold b0
    rw [List.map_ofFn, List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨by omega, i, rfl⟩
    · rintro ⟨-, i, rfl⟩; exact ⟨i, rfl⟩
/-- event `f` has at the class of `x` the unit `a → a'` -/
def Has (d : ℕ) (f : FreeEvent) (x : Site) (a a' : Letter) : Prop := ∃ u ∈ f.units, redT d u.x = redT d x ∧ u.a = a ∧ u.a' = a'
/-- the data of a torus history of nonzero weight -/
structure Dt (d J : ℕ) (w : Word) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : Prop where
  mono : StrictMono ts
  rng : ∀ i, 0 < ts i ∧ ts i < J
  ok : ∀ i, okT d (ev i)
  per : ∀ x, w (redT d x) = w x
  run : ∀ x, chain (TV (bT d ts ev) x) (w x) = some (w x)
theorem mem_TVraw {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hd : 0 < d) (hok : ∀ i, okT d (ev i)) (x : Site) (q : En) :
    q ∈ TV (raw d J ts ev) x ↔ winS d x ∧ ∃ k : ℤ, (-2 ≤ k ∧ k ≤ 2) ∧ ∃ i, Has d (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ts i + k * J ∧ q.2.2.2 = (ev i).isPin := by
  have hd' : (0:ℤ) < d := by exact_mod_cast hd
  rw [mem_TV]
  constructor
  · rintro ⟨a, ha, u, hu, hx, rfl⟩
    obtain ⟨c, -, hc, i, rfl⟩ := (mem_raw ts ev a).1 ha
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 h1
    refine ⟨by rw [← hx]; simpa using h2, c.2.2, hc, i, ⟨v, hv, ?_, rfl, rfl⟩, rfl, rfl⟩
    rw [← hx]; simp [redT, shU]
  · rintro ⟨hw, k, hk, i, ⟨u, hu, hr, h1, h2⟩, h3, h4⟩
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := ok_rng (hok i) hu
    have r1 : u.x.1 % d = x.1 % d := congrArg Prod.fst hr
    have r2 : u.x.2 % d = x.2 % d := congrArg Prod.snd hr
    obtain ⟨c1, e1⟩ : (d:ℤ) ∣ x.1 - u.x.1 := Int.ModEq.dvd r1
    obtain ⟨c2, e2⟩ : (d:ℤ) ∣ x.2 - u.x.2 := Int.ModEq.dvd r2
    obtain ⟨w1, w2, w3, w4⟩ := hw
    have b : ∀ c : ℤ, -3 * (d:ℤ) ≤ d * c → d * c < 3 * d → -3 ≤ c ∧ c ≤ 3 := fun c h h' => ⟨by nlinarith, by nlinarith⟩
    have xe : (shU d (c1, c2, k) u).x = x := Prod.ext (by simp only [shU]; linarith) (by simp only [shU]; linarith)
    refine ⟨rawE d J ts ev (c1, c2, k) i, (mem_raw ts ev _).2 ⟨_, (mem_cps (by norm_num)).2 ⟨b c1 (by linarith) (by linarith), b c2 (by linarith) (by linarith), by dsimp only; omega⟩, hk, i, rfl⟩, shU d (c1, c2, k) u, List.mem_filter.2 ⟨List.mem_map_of_mem hu, ?_⟩, xe, ?_⟩
    · rw [xe]; simp only [decide_eq_true_eq]; exact ⟨w1, w2, w3, w4⟩
    · obtain ⟨q1, q2, q3, q4⟩ := q; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
theorem mem_TVb {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (x : Site) (q : En) :
    q ∈ TV (bT d ts ev) (redT d x) ↔ ∃ i, Has d (ev i) x q.2.1 q.2.2.1 ∧ q.1 = ts i ∧ q.2.2.2 = (ev i).isPin := by
  rw [mem_TV]
  constructor
  · rintro ⟨a, ha, u, hu, hx, rfl⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hu
    exact ⟨i, ⟨v, hv, hx, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨i, ⟨u, hu, hr, h1, h2⟩, h3, h4⟩
    refine ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, _, List.mem_map_of_mem hu, hr, ?_⟩
    obtain ⟨q1, q2, q3, q4⟩ := q; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; rfl
theorem srt_lt {l : List Timed} {x : Site} (h1 : One l x) (h2 : l.Pairwise fun a b => a.t < b.t) : Srt (TV l x) := by
  unfold Srt TV
  rw [List.pairwise_flatMap]
  refine ⟨fun a ha => ?_, h2.imp fun {a b} h q hq q' hq' => ?_⟩
  · have := h1 a ha
    have : (UV x a).length ≤ 1 := by unfold UV; rwa [List.length_map]
    rcases hu : UV x a with _ | ⟨q, _ | ⟨q', r⟩⟩
    · exact List.Pairwise.nil
    · exact List.pairwise_singleton _ _
    · rw [hu] at this; simp at this
  · obtain ⟨u, -, rfl⟩ := List.mem_map.1 hq
    obtain ⟨u', -, rfl⟩ := List.mem_map.1 hq'
    exact h
theorem srt_bT (hd : 2 ≤ d) {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hm : StrictMono ts) (x : Site) : Srt (TV (bT d ts ev) x) := by
  refine srt_lt (fun a ha => ?_) (List.pairwise_ofFn.2 fun i j h => hm h)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
  exact unit_one hd _ _ (fun u v h => h) x
def shE (J : ℕ) (k : ℤ) (q : En) : En := (q.1 + k * J, q.2)
theorem chain_sh (k : ℤ) : ∀ (l : List En) (c : Letter), chain (l.map (shE J k)) c = chain l c
  | [], _ => rfl
  | q :: l, c => by simp only [List.map_cons, chain, shE]; split_ifs <;> [exact chain_sh k l _; rfl]
theorem chain_rep {l : List En} {c : Letter} (h : chain l c = some c) : ∀ K : List ℤ, chain (K.flatMap fun k => l.map (shE J k)) c = some c
  | [] => rfl
  | k :: K => by rw [List.flatMap_cons, chain_append, chain_sh, h, Option.bind_some]; exact chain_rep h K
/-- **the lift is a history whose units at every site are in strict order and run** -/
theorem nice_lift (hd : 2 ≤ d) {w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (D : Dt d J w ts ev) : Nice (liftH d J w (b0 ts ev)) := by
  have o : ∀ x, One (raw d J ts ev) x := fun x a ha => by
    obtain ⟨c, -, -, i, rfl⟩ := (mem_raw ts ev a).1 ha
    unfold rawE; dsimp only
    rw [List.filter_filter]
    have := unit_one hd (ev i) (shU d c) (fun u v h => by
      have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
      simp only [shU] at h1 h2
      exact Prod.ext (by simp only [redT]; congr 1; linarith) (by simp only [redT]; congr 1; linarith)) x
    refine le_trans (List.Sublist.length_le ?_) this
    exact List.monotone_filter_right _ fun u h => by simp only [Bool.and_eq_true] at h; exact h.1
  have tm : ∀ {i i' : Fin n} {k k' : ℤ}, ts i + k * J = ts i' + k' * J → k = k' ∧ i = i' := fun {i i' k k'} h => by
    have a := D.rng i; have b := D.rng i'
    have : k = k' := by
      rcases lt_trichotomy k k' with c | c | c
      · have : (k:ℝ) + 1 ≤ k' := by exact_mod_cast c
        nlinarith
      · exact c
      · have : (k':ℝ) + 1 ≤ k := by exact_mod_cast c
        nlinarith
    subst this
    exact ⟨rfl, D.mono.injective (by linarith)⟩
  have ds : ∀ x, Dst (raw d J ts ev) x := fun x => by
    unfold Dst raw
    rw [List.pairwise_flatMap]
    constructor
    · intro c _
      split_ifs with h
      · exact List.Pairwise.nil
      · unfold b0; rw [List.map_ofFn]
        refine List.pairwise_ofFn.2 fun i j hij _ _ h => ?_
        exact hij.ne (tm (k := c.2.2) (k' := c.2.2) h).2
    · refine cps_nodup.imp fun {c c'} hc a ha a' ha' ⟨u, hu, hx⟩ ⟨u', hu', hx'⟩ h => hc ?_
      split_ifs at ha <;> [simp at ha; skip]
      split_ifs at ha' <;> [simp at ha'; skip]
      unfold b0 at ha ha'
      rw [List.map_ofFn] at ha ha'
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      obtain ⟨i', rfl⟩ := List.mem_ofFn.1 ha'
      obtain ⟨k, rfl⟩ := tm (k := c.2.2) (k' := c'.2.2) h
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hu).1
      obtain ⟨v', hv', rfl⟩ := List.mem_map.1 (List.mem_filter.1 hu').1
      have e := hx.trans hx'.symm
      have e1 := congrArg Prod.fst e; have e2 := congrArg Prod.snd e
      simp only [shU] at e1 e2
      have : v = v' := unit_inj hd hv hv' (Prod.ext
        (by simp only [redT]; rw [← Int.add_mul_emod_self_right v.x.1 c.1, e1, Int.add_mul_emod_self_right])
        (by simp only [redT]; rw [← Int.add_mul_emod_self_right v.x.2 c.2.1, e2, Int.add_mul_emod_self_right]))
      subst this
      have d0 : (d:ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
      exact Prod.ext (mul_right_cancel₀ d0 (add_left_cancel e1)) (Prod.ext (mul_right_cancel₀ d0 (add_left_cancel e2)) k)
  have sr := fun x => srt_chron (o x) (ds x)
  rw [liftH_eq]
  refine ⟨fun x a ha => o x a ((chron_perm _).mem_iff.1 ha), fun x => (chron_perm _).symm.pairwise (ds x) fun h u v => (h v u).symm, sr, fun x => ?_⟩
  by_cases hx : winS d x
  · refine ⟨w x, ?_⟩
    have sb := srt_bT hd D.mono (ev := ev) (redT d x)
    have rb := D.run (redT d x)
    rw [D.per] at rb
    have : TV (chron (raw d J ts ev)) x = ([-2, -1, 0, 1, 2] : List ℤ).flatMap fun k => (TV (bT d ts ev) (redT d x)).map (shE J k) := by
      refine (sr x).eq ?_ fun q => ?_
      · unfold Srt; rw [List.pairwise_flatMap]
        refine ⟨fun k _ => ?_, ?_⟩
        · rw [List.pairwise_map]; exact sb.imp fun h => by simpa [shE] using h
        · have : ([-2, -1, 0, 1, 2] : List ℤ).Pairwise (· < ·) := by decide
          refine this.imp fun {k k'} hk q hq q' hq' => ?_
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
          obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hq'
          obtain ⟨i, -, h, -⟩ := (mem_TVb x p).1 hp
          obtain ⟨i', -, h', -⟩ := (mem_TVb x p').1 hp'
          have a := D.rng i; have b := D.rng i'
          have : (k:ℝ) + 1 ≤ k' := by exact_mod_cast hk
          simp only [shE]; rw [h, h']; nlinarith
      · rw [mem_TV_chron, mem_TVraw (by omega) D.ok, List.mem_flatMap]
        constructor
        · rintro ⟨-, k, hk, i, h1, h2, h3⟩
          refine ⟨k, by simp; omega, List.mem_map.2 ⟨(ts i, q.2), (mem_TVb x _).2 ⟨i, h1, rfl, h3⟩, ?_⟩⟩
          exact Prod.ext h2.symm rfl
        · rintro ⟨k, hk, h⟩
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
          obtain ⟨i, h1, h2, h3⟩ := (mem_TVb x p).1 hp
          exact ⟨hx, k, by simp at hk; omega, i, h1, by simp only [shE]; rw [h2], h3⟩
    show chain (TV (chron (raw d J ts ev)) x) (w x) = _
    rw [this]; exact chain_rep rb _
  · refine ⟨w x, ?_⟩
    have : TV (chron (raw d J ts ev)) x = [] := List.eq_nil_iff_forall_not_mem.2 fun q hq => by
      rw [mem_TV_chron, mem_TVraw (by omega) D.ok] at hq; exact hx hq.1
    show chain (TV (chron (raw d J ts ev)) x) (w x) = _
    rw [this]; rfl
/-- the second history is the image of the first one under `e`, mod `d` -/
structure Rl (d : ℕ) (e : Site ≃ Site) (w : Word) (ev : Fin n → FreeEvent) (w' : Word) (ev' : Fin n → FreeEvent) : Prop where
  w : ∀ x, w' (e x) = w x
  h : ∀ i x a a', Has d (ev' i) (e x) a a' ↔ Has d (ev i) x a a'
  p : ∀ i, (ev' i).isPin = (ev i).isPin
open FH.R3 in
/-- **the lift of the image agrees with the image of the lift** on supports that lie, with their images, in the window -/
theorem agree_lift (hd : 2 ≤ d) {e : Site ≃ Site} {w w' : Word} {ts : Fin n → ℝ} {ev ev' : Fin n → FreeEvent} (D : Dt d J w ts ev) (D' : Dt d J w' ts ev') (R : Rl d e w ev w' ev') {X : Finset Cell}
    (hX : ∀ z ∈ X, winS d z.1 ∧ winS d (e z.1)) : AgreeOn (X.image fun z => (e z.1, z.2)) (hmap e 0 (liftH d J w (b0 ts ev))) (liftH d J w' (b0 ts ev')) := by
  refine agree (nice_map e (nice_lift hd D)) (nice_lift hd D') fun z' hz' => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
  obtain ⟨h1, h2⟩ := hX z hz
  refine ⟨by simp only [hmap, Equiv.symm_apply_apply]; exact (R.w _).symm, fun q => ?_⟩
  have : TV (hmap e 0 (liftH d J w (b0 ts ev))).acts (e z.1) = TV (liftH d J w (b0 ts ev)).acts z.1 := TV_map e _ _
  simp only [this]
  rw [liftH_eq, liftH_eq]
  simp only [mem_TV_chron]
  rw [mem_TVraw (by omega) D.ok, mem_TVraw (by omega) D'.ok]
  simp only [h1, h2, true_and, R.h, R.p]
#print axioms agree_lift
end
end FH.R4
