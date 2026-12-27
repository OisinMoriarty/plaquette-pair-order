/-
FH.PE_Lst: configurations as lists of vertices in the order of time; tags `ι` for the components. `cut_run`: if the cells of the failed pieces and of the vertices lie in a union of sets `Zp i` that are disjoint and not adjacent in time, the sublist of tag `i` with the failed labels cut to `Zp i` runs like the restriction of the whole ("each vertex and each failed piece belongs to exactly one component").
`mrg_run`: the converse, components merge to a consistent whole. No axioms, no `sorry`.
-/
import FH.PD_Srt
open MeasureTheory FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
open FH.PD (Inc)
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S}
abbrev St (Y : Sys S) := S → Option Y.Λ
def upY (v : Y.V) (σ : St Y) : St Y := fun x => if x ∈ Y.X v.1 then mask (v.2.2 x) else σ x
/-- failed labels at time `t` -/
def stR : List (ℝ × Y.V) → St Y → ℝ → St Y
  | [], σ, _ => σ
  | a :: L, σ, t => if a.1 ≤ t then stR L (upY a.2 σ) t else σ
/-- failed labels at the end -/
def srn : List (ℝ × Y.V) → St Y → St Y
  | [], σ => σ
  | a :: L, σ => srn L (upY a.2 σ)
/-- input labels fit -/
def VL : List (ℝ × Y.V) → St Y → Prop
  | [], _ => True
  | a :: L, σ => (∀ x ∈ Y.X a.2.1, σ x = mask (a.2.2.1 x)) ∧ VL L (upY a.2 σ)
lemma stR_lt {L : List (ℝ × Y.V)} {σ : St Y} {t : ℝ} (h : ∀ a ∈ L, t < a.1) : stR L σ t = σ := by
  cases L with
  | nil => rfl
  | cons a L => exact if_neg (not_le.2 (h a (List.mem_cons_self ..)))
lemma stR_ge : ∀ {L : List (ℝ × Y.V)} {σ : St Y} {t : ℝ}, (∀ a ∈ L, a.1 ≤ t) → stR L σ t = srn L σ
  | [], _, _, _ => rfl
  | a :: L, σ, t, h => (if_pos (h a (List.mem_cons_self ..))).trans (stR_ge fun b hb => h b (List.mem_cons_of_mem _ hb))
variable {ι : Type} [DecidableEq ι]
/-- vertices with tags -/
abbrev TL (Y : Sys S) (ι : Type) := List ((ℝ × Y.V) × ι)
def un (T : TL Y ι) : List (ℝ × Y.V) := T.map Prod.fst
def fi (i : ι) (T : TL Y ι) : List (ℝ × Y.V) := (T.filter fun a => decide (a.2 = i)).map Prod.fst
lemma fi_cons (i : ι) (a : (ℝ × Y.V) × ι) (T : TL Y ι) : fi i (a :: T) = if a.2 = i then a.1 :: fi i T else fi i T := by
  unfold fi; rw [List.filter_cons]; by_cases h : a.2 = i <;> simp [h]
lemma mem_fi {i : ι} {T : TL Y ι} {b : ℝ × Y.V} : b ∈ fi i T ↔ (b, i) ∈ T := by
  unfold fi; rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; have := List.mem_filter.1 ha; rw [← of_decide_eq_true this.2]; exact this.1
  · intro h; exact ⟨(b, i), List.mem_filter.2 ⟨h, by simp⟩, rfl⟩
lemma mem_un {T : TL Y ι} {b : ℝ × Y.V} : b ∈ un T ↔ ∃ i, (b, i) ∈ T := by
  unfold un; rw [List.mem_map]; exact ⟨fun ⟨a, h, e⟩ => ⟨a.2, by rw [← e]; exact h⟩, fun ⟨i, h⟩ => ⟨_, h, rfl⟩⟩
/-- increasing times, all after `s` -/
def Af (s : ℝ) (T : TL Y ι) : Prop := (∀ a ∈ T, s < a.1.1) ∧ T.Pairwise fun a b => a.1.1 < b.1.1
lemma Af.tail {s : ℝ} {a : (ℝ × Y.V) × ι} {T : TL Y ι} (h : Af s (a :: T)) : Af a.1.1 T := List.pairwise_cons.1 h.2

/-! ## cells -/
variable (Zp : ι → S → ℕ → Prop)
/-- disjoint, and not adjacent in time -/
structure ApT : Prop where
  dj : ∀ i j x k, i ≠ j → Zp i x k → ¬ Zp j x k
  up : ∀ i j x k, i ≠ j → Zp i x k → ¬ Zp j x (k+1)
def UZ (x : S) (k : ℕ) : Prop := ∃ i, Zp i x k
variable {Zp}
lemma ApT.dn (h : ApT Zp) {i j x k} (n : i ≠ j) (a : Zp i x (k+1)) : ¬ Zp j x k := fun b => h.up j i x k n.symm b a
lemma ApT.chain (h : ApT Zp) (i : ι) (x : S) (a : ℕ) : ∀ b, a ≤ b → (∀ k, a ≤ k → k ≤ b → UZ Zp x k) → (Zp i x a ↔ Zp i x b) := by
  intro b hb; induction b, hb using Nat.le_induction with
  | base => exact fun _ => Iff.rfl
  | succ b hb ih =>
    intro H; rw [ih fun k h1 h2 => H k h1 (h2.trans (Nat.le_succ b))]
    obtain ⟨j, hj⟩ := H b hb (Nat.le_succ b); obtain ⟨j', hj'⟩ := H (b+1) (hb.trans (Nat.le_succ b)) le_rfl
    have e : j = j' := by by_contra n; exact h.up j j' x b n hj hj'
    subst e
    constructor
    · intro q; have : i = j := by { by_contra n; exact h.dj i j x b n q hj }
      rw [this]; exact hj'
    · intro q; have : i = j := by { by_contra n; exact h.dj i j x (b+1) n q hj' }
      rw [this]; exact hj
variable (Zp) in
open Classical in
/-- restriction of the failed labels to `Zp i` in slab `k` -/
def cut (i : ι) (k : ℕ) (σ : St Y) : St Y := fun x => if Zp i x k then σ x else none
/-- the labels of the components are those of the whole -/
def Mg (σ : St Y) (σs : ι → St Y) : Prop := ∀ x, (∀ i, σs i x ≠ none → σs i x = σ x ∧ ∀ j, j ≠ i → σs j x = none) ∧ (σ x ≠ none → ∃ i, σs i x = σ x)
/-- ... along the list, and no component is failed where another one has a vertex -/
def Gd : TL Y ι → St Y → (ι → St Y) → Prop
  | [], σ, σs => Mg σ σs
  | a :: T, σ, σs => Mg σ σs ∧ (∀ x ∈ Y.X a.1.2.1, ∀ j, j ≠ a.2 → σs j x = none) ∧ Gd T (upY a.1.2 σ) fun i => if a.2 = i then upY a.1.2 (σs i) else σs i
lemma cut_Mg (h : ApT Zp) {σ : St Y} {k : ℕ} (o : ∀ x, σ x ≠ none → UZ Zp x k) : Mg σ fun i => cut Zp i k σ := by
  classical
  intro x
  refine ⟨fun i hi => ?_, fun hx => ?_⟩
  · have z : Zp i x k := by by_contra z; exact hi (if_neg z)
    exact ⟨if_pos z, fun j n => if_neg (h.dj i j x k n.symm z)⟩
  · obtain ⟨i, z⟩ := o x hx; exact ⟨i, if_pos z⟩
lemma fl_le {a b : ℝ} (h : a ≤ b) : ⌊a⌋₊ ≤ ⌊b⌋₊ := Nat.floor_le_floor h
/-- a constant failed piece from `s` to before `t` meets all slabs in between -/
lemma cover {P : ℕ → Prop} {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (h : ∀ r, s ≤ r → r < t → P ⌊r⌋₊) (hl : P ⌊t⌋₊) : ∀ k, ⌊s⌋₊ ≤ k → k ≤ ⌊t⌋₊ → P k := fun k h1 h2 => by
  rcases eq_or_lt_of_le h2 with rfl | h2
  · exact hl
  rcases eq_or_lt_of_le h1 with rfl | h1
  · exact h s le_rfl hst
  have a : s < k := (Nat.floor_lt hs).1 h1
  have b : (k:ℝ) < t := lt_of_lt_of_le (Nat.cast_lt.2 h2) (Nat.floor_le (hs.trans hst.le))
  have := h k a.le b; rwa [Nat.floor_natCast] at this
/-- one vertex: cutting commutes with the update -/
lemma cut_up (h : ApT Zp) {σ : St Y} {v : Y.V} {i0 : ι} {k0 k : ℕ} (hX : ∀ x ∈ Y.X v.1, Zp i0 x k) (hc : ∀ x, σ x ≠ none → ∀ i, (Zp i x k0 ↔ Zp i x k)) (i : ι) :
    (if i0 = i then upY v (cut Zp i k0 σ) else cut Zp i k0 σ) = cut Zp i k (upY v σ) := by
  classical
  have e : cut Zp i k0 σ = cut Zp i k σ := by
    funext x; unfold cut; by_cases hx : σ x = none
    · rw [hx, ite_self, ite_self]
    · rw [if_congr (hc x hx i) rfl rfl]
  rw [e]; funext x
  by_cases hx : x ∈ Y.X v.1
  · by_cases n : i0 = i
    · subst n; rw [if_pos rfl]; unfold upY cut; rw [if_pos hx, if_pos (hX x hx)]; exact (if_pos hx).symm
    · rw [if_neg n]; unfold cut; rw [if_neg (h.dj i0 i x k n (hX x hx)), if_neg (h.dj i0 i x k n (hX x hx))]
  · have : (if i0 = i then upY v (cut Zp i k σ) else cut Zp i k σ) x = cut Zp i k σ x := by split_ifs; exacts [if_neg hx, rfl]
    rw [this]; unfold cut upY; rw [if_neg hx]
/-- **splitting** -/
theorem cut_run (h : ApT Zp) (J : ℝ) : ∀ (T : TL Y ι) (s : ℝ) (σ : St Y), 0 ≤ s → Af s T → (∀ a ∈ T, a.1.1 < J) →
    (∀ t, s ≤ t → t < J → ∀ x, stR (un T) σ t x ≠ none → UZ Zp x ⌊t⌋₊) → (∀ a ∈ T, ∀ x ∈ Y.X a.1.2.1, Zp a.2 x ⌊a.1.1⌋₊) → s < J →
    (∀ i t, s ≤ t → t < J → stR (fi i T) (cut Zp i ⌊s⌋₊ σ) t = cut Zp i ⌊t⌋₊ (stR (un T) σ t)) ∧ (VL (un T) σ → ∀ i, VL (fi i T) (cut Zp i ⌊s⌋₊ σ)) ∧ Gd T σ fun i => cut Zp i ⌊s⌋₊ σ
  | [], s, σ, hs, _, _, h1, _, hJ => by
    classical
    refine ⟨fun i t h2 h3 => ?_, fun _ _ => trivial, cut_Mg h (h1 s le_rfl hJ)⟩
    show cut Zp i ⌊s⌋₊ σ = cut Zp i ⌊t⌋₊ σ
    funext x; unfold cut; by_cases hx : σ x = none
    · rw [hx, ite_self, ite_self]
    · refine if_congr (h.chain i x _ _ (fl_le h2) ?_) rfl rfl
      rcases eq_or_lt_of_le h2 with rfl | h2
      · intro k a b; rw [le_antisymm b a]; exact h1 _ le_rfl hJ x hx
      · exact cover hs h2 (fun r a b => h1 r a (b.trans h3) x hx) (h1 t h2.le h3 x hx)
  | a :: T, s, σ, hs, ha, hT, h1, h2, hJ => by
    classical
    have a0 : s < a.1.1 := ha.1 a (List.mem_cons_self ..)
    have aJ := hT a (List.mem_cons_self ..)
    have hX := h2 a (List.mem_cons_self ..)
    have lt : ∀ t, t < a.1.1 → stR (un (a :: T)) σ t = σ := fun t ht => if_neg (not_le.2 ht)
    have ge : ∀ t, a.1.1 ≤ t → stR (un (a :: T)) σ t = stR (un T) (upY a.1.2 σ) t := fun t ht => if_pos ht
    have ti := ha.tail
    have h1' : ∀ t, a.1.1 ≤ t → t < J → ∀ x, stR (un T) (upY a.1.2 σ) t x ≠ none → UZ Zp x ⌊t⌋₊ := fun t p q x hx => h1 t (a0.le.trans p) q x (by rw [ge t p]; exact hx)
    -- all slabs up to the vertex are covered
    have cov : ∀ x, σ x ≠ none → ∀ k, ⌊s⌋₊ ≤ k → k ≤ ⌊a.1.1⌋₊ → UZ Zp x k := fun x hx => cover hs a0 (fun r p q => h1 r p (q.trans aJ) x (by rw [lt r q]; exact hx)) (by
      by_cases m : x ∈ Y.X a.1.2.1
      · exact ⟨_, hX x m⟩
      · refine h1' _ le_rfl aJ x ?_
        rw [stR_lt fun b hb => by obtain ⟨i, hi⟩ := mem_un.1 hb; exact ti.1 _ hi]
        show (if _ then _ else _) ≠ none; rw [if_neg m]; exact hx)
    have hc : ∀ x, σ x ≠ none → ∀ i, (Zp i x ⌊s⌋₊ ↔ Zp i x ⌊a.1.1⌋₊) := fun x hx i => h.chain i x _ _ (fl_le a0.le) (cov x hx)
    have cu := cut_up h hX hc
    obtain ⟨r1, r2, r3⟩ := cut_run h J T a.1.1 (upY a.1.2 σ) (hs.trans a0.le) ti (fun b hb => hT b (List.mem_cons_of_mem _ hb)) h1' (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) aJ
    have o0 := h1 s le_rfl hJ; rw [lt s a0] at o0
    refine ⟨fun i t p q => ?_, fun V i => ?_, cut_Mg h o0, fun x hx j n => ?_, ?_⟩
    · by_cases c : a.1.1 ≤ t
      · rw [ge t c, ← r1 i t c q, ← cu i, fi_cons]; by_cases n : a.2 = i
        · rw [if_pos n, if_pos n]; exact if_pos c
        · rw [if_neg n, if_neg n]
      · have c := not_le.1 c
        rw [lt t c, stR_lt fun b hb => c.trans_le ?_]
        · funext x; unfold cut; by_cases hx : σ x = none
          · rw [hx, ite_self, ite_self]
          · exact if_congr (h.chain i x _ _ (fl_le p) fun k k1 k2 => cov x hx k k1 (k2.trans (fl_le c.le))) rfl rfl
        · rcases List.mem_cons.1 (mem_fi.1 hb) with e | e
          · rw [← e]
          · exact (ti.1 _ e).le
    · have V' := r2 V.2 i; rw [← cu i] at V'; rw [fi_cons]; by_cases n : a.2 = i
      · rw [if_pos n] at V' ⊢
        refine ⟨fun x hx => ?_, V'⟩
        rw [← V.1 x hx]; unfold cut; by_cases hs : σ x = none
        · rw [hs, ite_self]
        · exact if_pos ((hc x hs i).2 (n ▸ hX x hx))
      · rw [if_neg n] at V' ⊢; exact V'
    · show cut Zp j ⌊s⌋₊ σ x = none; unfold cut; by_cases hs : σ x = none
      · rw [hs, ite_self]
      · exact if_neg fun z => h.dj j a.2 x _ n ((hc x hs j).1 z) (hX x hx)
    · simp only [cu]; exact r3
/-- **merging** -/
theorem mrg_run (h : ApT Zp) (J : ℝ) : ∀ (T : TL Y ι) (s : ℝ) (σ : St Y), 0 ≤ s → Af s T → (∀ a ∈ T, a.1.1 < J) →
    (∀ i t, s ≤ t → t < J → ∀ x, stR (fi i T) (cut Zp i ⌊s⌋₊ σ) t x ≠ none → Zp i x ⌊t⌋₊) → (∀ a ∈ T, ∀ x ∈ Y.X a.1.2.1, Zp a.2 x ⌊a.1.1⌋₊) → s < J → (∀ x, σ x ≠ none → UZ Zp x ⌊s⌋₊) →
    (∀ t, s ≤ t → t < J → ∀ x, stR (un T) σ t x ≠ none → UZ Zp x ⌊t⌋₊) ∧ ((∀ i, VL (fi i T) (cut Zp i ⌊s⌋₊ σ)) → VL (un T) σ)
  | [], s, σ, hs, _, _, h1, _, hJ, o => by
    classical
    refine ⟨fun t p q x hx => ?_, fun _ => trivial⟩
    obtain ⟨i, z⟩ := o x hx
    exact ⟨i, h1 i t p q x (by show (if _ then _ else _) ≠ none; rw [if_pos z]; exact hx)⟩
  | a :: T, s, σ, hs, ha, hT, h1, h2, hJ, o => by
    classical
    have a0 : s < a.1.1 := ha.1 a (List.mem_cons_self ..)
    have aJ := hT a (List.mem_cons_self ..)
    have hX := h2 a (List.mem_cons_self ..)
    have ti := ha.tail
    have lt' : ∀ i t, t < a.1.1 → stR (fi i (a :: T)) (cut Zp i ⌊s⌋₊ σ) t = cut Zp i ⌊s⌋₊ σ := fun i t ht => stR_lt fun b hb => by
      rcases List.mem_cons.1 (mem_fi.1 hb) with e | e
      · rw [← e] at ht; exact ht
      · exact ht.trans (ti.1 _ e)
    have at' : ∀ i x, (a.2 = i → x ∉ Y.X a.1.2.1) → stR (fi i (a :: T)) (cut Zp i ⌊s⌋₊ σ) a.1.1 x = cut Zp i ⌊s⌋₊ σ x := fun i x hx => by
      have g : ∀ τ : St Y, stR (fi i T) τ a.1.1 = τ := fun τ => stR_lt fun b hb => ti.1 _ (mem_fi.1 hb)
      rw [fi_cons]; by_cases n : a.2 = i
      · rw [if_pos n]; show (if a.1.1 ≤ a.1.1 then stR (fi i T) _ a.1.1 else _) x = _; rw [if_pos le_rfl, g]; exact if_neg (hx n)
      · rw [if_neg n, g]
    have own : ∀ x i, Zp i x ⌊s⌋₊ → σ x ≠ none → Zp i x ⌊a.1.1⌋₊ := fun x i z hx => by
      by_cases m : a.2 = i ∧ x ∈ Y.X a.1.2.1
      · rw [← m.1]; exact hX x m.2
      · refine h1 i _ a0.le aJ x ?_
        rw [at' i x fun e q => m ⟨e, q⟩]; show (if _ then _ else _) ≠ none; rw [if_pos z]; exact hx
    have hc : ∀ x, σ x ≠ none → ∀ i, (Zp i x ⌊s⌋₊ ↔ Zp i x ⌊a.1.1⌋₊) := fun x hx i => by
      refine ⟨fun z => own x i z hx, fun z => ?_⟩
      obtain ⟨j, zj⟩ := o x hx
      have : i = j := by by_contra n; exact h.dj i j x _ n z (own x j zj hx)
      rw [this]; exact zj
    have cu := cut_up h hX hc
    have h1' : ∀ i t, a.1.1 ≤ t → t < J → ∀ x, stR (fi i T) (cut Zp i ⌊a.1.1⌋₊ (upY a.1.2 σ)) t x ≠ none → Zp i x ⌊t⌋₊ := fun i t p q x hx => by
      refine h1 i t (a0.le.trans p) q x ?_
      rw [← cu i] at hx; rw [fi_cons]; by_cases n : a.2 = i
      · rw [if_pos n] at hx ⊢; show (if a.1.1 ≤ t then stR (fi i T) _ t else _) x ≠ none; rw [if_pos p]; exact hx
      · rw [if_neg n] at hx ⊢; exact hx
    have o' : ∀ x, upY a.1.2 σ x ≠ none → UZ Zp x ⌊a.1.1⌋₊ := fun x hx => by
      by_cases m : x ∈ Y.X a.1.2.1
      · exact ⟨_, hX x m⟩
      · have hx : σ x ≠ none := by rwa [show upY a.1.2 σ x = σ x from if_neg m] at hx
        obtain ⟨i, z⟩ := o x hx; exact ⟨i, own x i z hx⟩
    obtain ⟨r1, r2⟩ := mrg_run h J T a.1.1 (upY a.1.2 σ) (hs.trans a0.le) ti (fun b hb => hT b (List.mem_cons_of_mem _ hb)) h1' (fun b hb => h2 b (List.mem_cons_of_mem _ hb)) aJ o'
    refine ⟨fun t p q x hx => ?_, fun V => ?_⟩
    · by_cases c : a.1.1 ≤ t
      · exact r1 t c q x (by rwa [show stR (un (a :: T)) σ t = stR (un T) (upY a.1.2 σ) t from if_pos c] at hx)
      · have c := not_le.1 c
        rw [show stR (un (a :: T)) σ t = σ from if_neg (not_le.2 c)] at hx
        obtain ⟨i, z⟩ := o x hx
        exact ⟨i, h1 i t p q x (by rw [lt' i t c]; show (if _ then _ else _) ≠ none; rw [if_pos z]; exact hx)⟩
    · refine ⟨fun x hx => ?_, r2 fun i => ?_⟩
      · have v := V a.2; rw [fi_cons, if_pos rfl] at v
        rw [← v.1 x hx]; unfold cut; by_cases hs : σ x = none
        · rw [hs, ite_self]
        · exact (if_pos ((hc x hs a.2).2 (hX x hx))).symm
      · have v := V i; rw [← cu i]; rw [fi_cons] at v; by_cases n : a.2 = i
        · rw [if_pos n] at v ⊢; exact v.2
        · rw [if_neg n] at v ⊢; exact v
end
end FH.PE
#print axioms FH.PE.cut_run
#print axioms FH.PE.mrg_run
