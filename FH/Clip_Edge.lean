/-
Free moves crossing the edge of a support are not read there. Only the free
events whose units all lie in the hull of the support are compared. This
closes the gap between a torus history and a history shown in a window,
where a move with one unit in the window is seen as a prescribed unit.
Adapts FH.Weak_Loc.
-/
import FH.Weak_Stage
import FH.Marks_Cells
import FH.Inset_Induct
import FH.CT_Hull
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Edge
open FH.R6
open Weak (crossing)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

def inner (X : Finset (RC d J)) (t : ℝ) (a : Ac d) : Prop :=
  ∀ u ∈ uo a, (u.1,PA.tj J ⌊t⌋) ∈ hul X

def ag (X : Finset (RC d J)) (ω ω' : HB d J) : Prop :=
  (∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x,t) ∈ X →
    vl ω.1 x t = vl ω'.1 x t ∧
    ∀ a : Ac d, isMk a = false → inner X t a → (∃ u ∈ uo a, u.1 = x) →
      ((t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs ω'.1)) ∧
  ∀ x : Pl d, cellR (x,(0:ℝ)) ∈ X → ω.1.1.2.1 x = ω'.1.1.2.1 x

theorem hul_mono {X Y : Finset (RC d J)} (h : X ⊆ Y) : hul X ⊆ hul Y := by
  intro z hz
  apply CT.Tile.hul_mem.mpr
  rcases CT.Tile.hul_mem.mp hz with a|⟨i,a|⟨y,e,a⟩⟩
  · exact .inl (h a)
  · exact .inr ⟨i,.inl (h a)⟩
  · exact .inr ⟨i,.inr ⟨y,e,h a⟩⟩

/-- the two sites of a free event are joined by an edge of the cell graph -/
theorem ends (e : EvT d) {u v} (hu : u ∈ uo (.inl e : Ac d)) (hv : v ∈ uo (.inl e : Ac d))
    (j : Fin J) : v.1 = u.1 ∨ ∃ k : Fin 3, k ≠ 2 ∧ (nxt (u.1,j) k = (v.1,j) ∨ nxt (v.1,j) k = (u.1,j)) := by
  obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
  obtain ⟨v',hv',rfl⟩ := List.mem_map.mp hv
  have key (x : Site) (b : Bool) :
      nxt (J:=J) (tp d x,j) (if b then 0 else 1) = (tp d (nbr x b),j) := by
    have p := Prim.tj_add d x.1 1
    have q := Prim.tj_add d x.2 1
    cases b
    · unfold nxt nbr
      simp only [Bool.false_eq_true,if_false,if_neg (show (1:Fin 3) ≠ 0 by decide),if_true]
      exact Prod.ext (Prod.ext (Prim.tj_id _) q) rfl
    · unfold nxt nbr
      simp only [if_true]
      exact Prod.ext (Prod.ext p (Prim.tj_id _)) rfl
  obtain ⟨e,_⟩ := e
  cases e with
  | pin x a a' =>
    simp only [FreeEvent.units,List.mem_singleton] at hu' hv'
    exact .inl (by rw [hu',hv'])
  | move x b a c a' c' =>
    simp only [FreeEvent.units,List.mem_cons,List.not_mem_nil,or_false] at hu' hv'
    rcases hu' with rfl|rfl <;> rcases hv' with rfl|rfl
    · exact .inl rfl
    · exact .inr ⟨_,by cases b <;> decide,.inl (key x b)⟩
    · exact .inr ⟨_,by cases b <;> decide,.inr (key x b)⟩
    · exact .inl rfl

theorem half {n : ℕ} [NeZero n] {z c L : ℝ} (h : |cdf n (z-c)| < L/2) {y : ℝ} (m : ℤ)
    (hy : |y - z - n*m| ≤ 1/2) : |cdf n (y-c)| < L/2 + 1/2 := by
  have a := cdf_tri (p:=n) dpos (z-c) (y-z)
  have b := (cdf_min (p:=n) dpos (y-z) m).trans hy
  rw [show z-c+(y-z) = y-c by ring] at a
  linarith

theorem step_real {n : ℕ} [NeZero n] {a b : Fin n} (h : tj n ((a:ℕ)+1) = b) :
    ∃ m : ℤ, ((a:ℕ):ℝ) = (b:ℕ) - 1 + n*m := by
  have e : ((b:ℕ):ℤ) = ((a:ℕ)+1) % n := by
    rw [← h]
    change (((((a:ℕ):ℤ)+1) % n).toNat:ℤ) = _
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (show (n:ℤ) ≠ 0 by exact_mod_cast NeZero.ne n))
  have q := Int.emod_add_mul_ediv (((a:ℕ):ℤ)+1) n
  refine ⟨(((a:ℕ):ℤ)+1)/n,?_⟩
  have r : ((a:ℕ):ℤ) = (b:ℕ) - 1 + n*((((a:ℕ):ℤ)+1)/n) := by rw [e]; linarith
  exact_mod_cast r

theorem in_cube {Q : Box} {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X)
    {x : Pl d} {t : ℝ} (hx : inS Q x) (ht : inT Q J t) (h0 : 0 < t) (h1 : t < J)
    (k : Fin 3) (hk : k ≠ 2) : ((x,PA.tj J ⌊t⌋),some k) ∈ X ∧
      ∀ y, nxt (y,PA.tj J ⌊t⌋) k = (x,PA.tj J ⌊t⌋) → ((y,PA.tj J ⌊t⌋),some k) ∈ X := by
  have f0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.2 h0.le
  have f1 : ⌊t⌋ < J := by have := (Int.floor_le t).trans_lt h1; exact_mod_cast this
  have fl := Int.floor_le t
  have fu := Int.lt_floor_add_one t
  have time : |cdf J ((((PA.tj J ⌊t⌋ : Fin J) : ℕ) : ℝ) + 1/2 + 0 - (Q.t0 + Q.len/2))| <
      Q.len/2 + 1/2 := by
    refine half ht 0 ?_
    rw [FH.R5.tj_real f0 f1,abs_le]
    constructor <;> simp <;> linarith
  have same {c L : ℝ} {z : ℝ} (h : |cdf d (z-c)| < L/2) : |cdf d (z-c)| < L/2+1/2 := by linarith
  have up {c L : ℝ} {z : ℝ} (h : |cdf d (z-c)| < L/2) : |cdf d (z+1/2-c)| < L/2+1/2 :=
    half h 0 (by norm_num)
  have down {c L : ℝ} {a b : Fin d} (h : |cdf d (((b:ℕ):ℝ)-c)| < L/2)
      (e : tj d ((a:ℕ)+1) = b) : |cdf d (((a:ℕ):ℝ)+1/2-c)| < L/2+1/2 := by
    obtain ⟨m,hm⟩ := step_real e
    exact half h m (by rw [hm]; ring_nf; norm_num)
  obtain ⟨a,b⟩ := hx
  fin_cases k
  · refine ⟨hX (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩),fun y hy =>
      hX (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩)⟩
    · simp only [rlc,pos]
      simpa [one_div] using And.intro (up a) (And.intro (same b) time)
    · have e := congrArg Prod.fst hy
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have e2' : y.2 = x.2 := (Prim.tj_id y.2).symm.trans e2
      simp only [rlc,pos]
      simpa [e2',one_div] using And.intro (down a e1) (And.intro (same b) time)
  · refine ⟨hX (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩),fun y hy =>
      hX (Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩)⟩
    · simp only [rlc,pos]
      simpa [one_div] using And.intro (same a) (And.intro (up b) time)
    · have e := congrArg Prod.fst hy
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      have e1' : y.1 = x.1 := (Prim.tj_id y.1).symm.trans e1
      simp only [rlc,pos]
      simpa [e1',one_div] using And.intro (same a) (And.intro (down b e2) time)
  · exact (hk rfl).elim

theorem inner_cube {Q : Box} {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X)
    {t : ℝ} (ht : inT Q J t) (h0 : 0 < t) (h1 : t < J) (e : EvT d)
    {u} (hu : u ∈ uo (.inl e : Ac d)) (hx : inS Q u.1) : inner X t (.inl e) := by
  intro v hv
  rcases ends (J:=J) e hu hv (PA.tj J ⌊t⌋) with p|⟨k,hk,p|p⟩
  · rw [p]; exact Inset.hul_cell (hX (FH.R5.cell_in h0 h1 hx ht))
  · exact CT.Tile.hul_mem.mpr (.inr ⟨k,.inr ⟨_,p,(in_cube hX hx ht h0 h1 k hk).1⟩⟩)
  · exact CT.Tile.hul_mem.mpr (.inr ⟨k,.inl ((in_cube hX hx ht h0 h1 k hk).2 _ p)⟩)

omit [NeZero J] in
theorem free_of {ω : HB d J} {t : ℝ} {a : Ac d} (ha : (t,a) ∈ acs ω.1) (f : isMk a = false) :
    ∃ e, a = .inl e := by
  obtain ⟨i,hi⟩ := mem_acs'.1 ha
  have hg := ω.2.gd i
  rw [(Prod.mk.inj hi).2] at hg
  cases a with
  | inl e => exact ⟨e,rfl⟩
  | inr p => obtain ⟨x,a,a',s,rfl⟩ := hg; cases f

omit [NeZero J] in
theorem time_mem {ω : HB d J} {r : ℝ} {z : Ac d} (h : (r,z) ∈ acs ω.1) : 0 < r ∧ r < J := by
  obtain ⟨i,hi⟩ := mem_acs'.1 h
  rw [← (Prod.mk.inj hi).1]
  exact ω.2.tm i

section two
variable {Q : Box} {X : Finset (RC d J)}
lemma ag.symm' {ω ω' : HB d J} (H : ag X ω ω') : ag X ω' ω := ⟨fun x t h0 h1 hc => ⟨(H.1 x t h0 h1 hc).1.symm, fun a f hi ha => ((H.1 x t h0 h1 hc).2 a f hi ha).symm⟩, fun x hc => (H.2 x hc).symm⟩
/-- the words at `t_-` and `t_+` -/
lemma words (hl : Q.len < J) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {x : Pl d} (hx : inS Q x) : vl ω.1 x (md J Q.t0) = vl ω'.1 x (md J Q.t0) ∧ vm ω.1 x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by
  classical
  have m0 := md_pos (J := J) Q.t0
  constructor
  · have c := hX (cell_cl m0.1 m0.2 hx (t0_cl Q))
    rcases m0.1.eq_or_lt with q | q
    · have z : ∀ ω : HB d J, vl ω.1 x (md J Q.t0) = ω.1.1.2.1 x := fun ω => vl_none fun j hj => absurd (ω.2.tm j).1 (not_lt.2 (by rw [← q] at hj; exact hj))
      rw [z, z]; rw [← q] at c; exact H.2 x c
    · exact (H.1 x _ q m0.2 c).1
  · have a := us_spec (J := J) Q hl ω.1; have b := us_spec (J := J) Q hl ω'.1
    let s := max (us Q J ω.1) (us Q J ω'.1)
    have hs : (0 < s ∧ s < J) ∧ s < mdR J Q.t1 ∧ inT Q J s := by
      rcases max_choice (us Q J ω.1) (us Q J ω'.1) with q | q
      · simp only [s, q]; exact ⟨a.1, a.2.1, a.2.2.1⟩
      · simp only [s, q]; exact ⟨b.1, b.2.1, b.2.2.1⟩
    rw [vm_eq_vl hs.2.1 fun i p q => absurd ((a.2.2.2 i q).trans_le (le_max_left _ _)) (not_lt.2 p.le), vm_eq_vl hs.2.1 fun i p q => absurd ((b.2.2.2 i q).trans_le (le_max_right _ _)) (not_lt.2 p.le)]
    exact (H.1 x s hs.1.1 hs.1.2 (hX (FH.R5.cell_in hs.1.1 hs.1.2 hx hs.2.2))).1
variable {G : Finset (MkB d J)}
theorem glu_can (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) : Can J (glu Q G (extC Q ω'.1 G₂) c t) := by
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have dg : ∀ a ∈ acs (glu Q G (extC Q ω.1 G₁) c t), ∀ b ∈ acs (glu Q G (extC Q ω.1 G₁) c t), a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha; obtain ⟨j, rfl⟩ := mem_acs'.1 hb
    exact hc.dj i j fun q => hab (by rw [q])
  have dg' : ∀ a ∈ acs (extC Q ω'.1 G₂).2.2.1, ∀ b ∈ acs (extC Q ω'.1 G₂).2.2.1, a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha; obtain ⟨j, rfl⟩ := mem_acs'.1 hb
    exact R'.can.dj i j fun q => hab (by rw [q])
  have ii : ∀ a ∈ Il G c t, inA Q J a := fun a => Il_in hG c ht
  have inn : ∀ {ω : HB d J} {a : ℝ × Ac d}, a ∈ acs ω.1 → isMk a.2 = false → ∀ {u}, u ∈ uo a.2 →
      inS Q u.1 → inT Q J a.1 → inner X a.1 a.2 := by
    rintro ω ⟨s,a⟩ ha f u hu hq ht
    obtain ⟨e,rfl⟩ := free_of ha f
    have tm := time_mem ha
    exact inner_cube hX ht tm.1 tm.2 e hu hq
  have ndI : (Il G c t).Nodup := by
    have n1 : (acs (glu Q G (extC Q ω.1 G₁) c t)).Nodup := (srt_pw hc).imp fun q r => (ne_of_lt q) (congrArg key r)
    have := (acs_glu Q G (extC Q ω.1 G₁) c t).nodup_iff.1 n1
    rw [List.append_assoc] at this; exact (List.nodup_append.1 this).2.1
  have cr : ∀ a ∈ acs (extC Q ω'.1 G₂).2.2.1, ∀ b ∈ Il G c t, a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab u hu v hv huv => by
    have ha' := (ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) (a := a) rfl).1 ha
    have bi := ii b hb
    obtain ⟨i, hi⟩ := mem_acs'.1 ha'.1
    have tm := ω'.2.tm i
    rw [show ω'.1.2 i = a.1 from congrArg Prod.fst hi] at tm
    have inX : cellR (v.1, a.1) ∈ X := hX (FH.R5.cell_in tm.1 tm.2 (bi.2 v hv) (by rw [hab]; exact bi.1))
    have f := crossing (ω:=ω') ha'.1 ha'.2 (show inT Q J a.1 by rw [hab]; exact bi.1) u hu (by rw [huv]; exact bi.2 v hv)
    have a1 : a ∈ acs ω.1 := ((H.1 v.1 a.1 tm.1 tm.2 inX).2 a.2 f (inn ha'.1 f hu (by rw [huv]; exact bi.2 v hv) (by rw [hab]; exact bi.1)) ⟨u, hu, huv⟩).2 ha'.1
    have a2 := (ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) (a := a) rfl).2 ⟨a1, ha'.2⟩
    exact dg a (mem_glu.2 (.inl a2)) b (mem_glu.2 (.inr hb)) (fun q => ha'.2 (by rw [q]; exact bi)) hab u hu v hv huv
  unfold glu; rw [List.append_assoc]
  refine can_mk ?_ (fun a ha => ?_) (fun a ha => ?_) fun a ha b hb hab => ?_
  · exact List.nodup_append.2 ⟨(srt_pw R'.can).imp fun q r => (ne_of_lt q) (congrArg key r), ndI, fun a ha b hb q => R'.out a ha (by rw [q]; exact ii b hb)⟩
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact R'.can.tm i
    · obtain ⟨i, rfl⟩ := mem_acs'.1 (mem_glu.2 (.inr h) : a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)); exact hc.tm i
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact R'.can.gd i
    · obtain ⟨i, rfl⟩ := mem_acs'.1 (mem_glu.2 (.inr h) : a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)); exact hc.gd i
  · rcases List.mem_append.1 ha with h | h <;> rcases List.mem_append.1 hb with h' | h'
    · exact dg' a h b h' hab
    · exact cr a h b h'
    · exact fun q u hu v hv r => cr b h' a h q.symm v hv u hu r.symm
    · exact dg a (mem_glu.2 (.inr h)) b (mem_glu.2 (.inr h')) hab
/-- actions at points of `X` -/
theorem glu_act {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} {x : Pl d} {s : ℝ} (h0 : 0 < s) (h1 : s < J) (hX : cellR (x, s) ∈ X) {a : Ac d} (f : isMk a = false) (hi : inner X s a) (ha : ∃ u ∈ uo a, u.1 = x) :
    (s, a) ∈ acs (glu Q G (extC Q ω.1 G₁) c t) ↔ (s, a) ∈ acs (glu Q G (extC Q ω'.1 G₂) c t) := by
  rw [mem_glu, mem_glu, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl, (H.1 x s h0 h1 hX).2 a f hi ha]
/-- **the glued histories**: same constraints, same letters in the cube, agreement on `X` -/
theorem glu_loc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) (hK : Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)) :
    ∃ hc' : Can J (glu Q G (extC Q ω'.1 G₂) c t), Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 (glu Q G (extC Q ω'.1 G₂) c t) ∧ ag X ⟨_, hc⟩ ⟨_, hc'⟩ ∧
      ∀ x s, inS Q x → inT Q J s → 0 < s → s < J → vl (glu Q G (extC Q ω.1 G₁) c t) x s = vl (glu Q G (extC Q ω'.1 G₂) c t) x s := by
  classical
  have hc' := glu_can hG hX H (G₂ := G₂) c ht hc
  set γ := glu Q G (extC Q ω.1 G₁) c t with hγ
  set γ' := glu Q G (extC Q ω'.1 G₂) c t with hγ'
  have ii : ∀ a ∈ Il G c t, inA Q J a := fun a => Il_in hG c ht
  -- exterior actions
  have ea : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) a, ¬ inA Q J a → (a ∈ acs ω.1 ↔ a ∈ acs (glu Q G (extC Q ω.1 G₁) c t)) := fun ω G₁ a ha => by
    rw [mem_glu, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl]
    exact ⟨fun m => .inl ⟨m, ha⟩, fun m => m.elim (·.1) fun m => absurd (ii a m) ha⟩
  have ew : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) x, ¬ seam Q J x → ω.1.1.2.1 x = (glu Q G (extC Q ω.1 G₁) c t).1.2.1 x := fun ω G₁ x hx =>
    ((if_neg hx).trans (if_neg hx) : (glu Q G (extC Q ω.1 G₁) c t).1.2.1 x = ω.1.1.2.1 x).symm
  -- actions at interior points
  have ia : ∀ x s, inS Q x → inT Q J s → 0 < s → s < J → ∀ a : Ac d, (tu a x).isSome = true → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ') := fun x s hx hs h0 h1 a ha =>
    by
      by_cases f : isMk a = false
      · obtain ⟨u,hu,e⟩ := tu_uo ha
        cases a with
        | inl e' =>
          exact glu_act H c h0 h1 (hX (FH.R5.cell_in h0 h1 hx hs)) f
            (inner_cube hX hs h0 h1 e' hu (e.symm ▸ hx)) ⟨u,hu,e⟩
        | inr p =>
          have no : ∀ (η : HB d J), (s,(.inr p : Ac d)) ∉ acs η.1 := fun η hm => by
            obtain ⟨_,q⟩ := free_of hm f
            cases q
          exact iff_of_false (no ⟨_,hc⟩) (no ⟨_,hc'⟩)
      obtain ⟨u,hu,e⟩ := tu_uo ha
      have miss (ν : HB d J) (D : Finset (MkB d J)) :
          (s,a) ∉ acs (extC Q ν.1 D).2.2.1 := by
        intro hm
        obtain ⟨ha₀,ha₁⟩ := (ext_acs (J:=J) (Q:=Q) (e:=extC Q ν.1 D) rfl).1 hm
        exact f (crossing (ω:=ν) ha₀ ha₁ hs u hu (e.symm ▸ hx))
      rw [mem_glu,mem_glu,or_iff_right (miss ω G₁),or_iff_right (miss ω' G₂)]
  have rng : ∀ {s : ℝ} {a : Ac d}, (0 < s ∧ s < J → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ')) → ((s, a) ∈ acs γ ↔ (s, a) ∈ acs γ') := fun {s a} q => by
    by_cases h : 0 < s ∧ s < J
    · exact q h
    · exact ⟨fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc.tm i; rw [show γ.2 i = s from congrArg Prod.fst hi] at tm; exact absurd tm h,
        fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc'.tm i; rw [show γ'.2 i = s from congrArg Prod.fst hi] at tm; exact absurd tm h⟩
  have W := fun x (hx : inS Q x) => words hl hX H hx
  have w0 : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) x, inS Q x → (extC Q ω.1 G₁).1 x = vl ω.1 x (md J Q.t0) ∧ (extC Q ω.1 G₁).2.1 x = vm ω.1 x (mdR J Q.t1) := fun ω G₁ x hx => ⟨if_pos hx, if_pos hx⟩
  have m0 := md_pos (J := J) Q.t0; have m1 := mdR_pos (J := J) Q.t1
  -- main step: letters at `t_-`, at interior points, at `t_+`
  have main : ∀ x, inS Q x → vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) ∧ vm γ x (mdR J Q.t1) = vm γ' x (mdR J Q.t1) ∧ (∀ s, inT Q J s → 0 < s → s < J → vl γ x s = vl γ' x s ∧ vm γ x s = vm γ' x s) ∧ (seam Q J x → vl γ x J = vl γ' x J) := fun x hx => by
    rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
    · have ns : ¬ seam Q J x := fun q => h' q.2
      have T0 : vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) := by
        have k : ∀ (ω : HB d J) (G₁ : Finset (MkB d J)) (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)), vl ω.1 x (md J Q.t0) = vl (glu Q G (extC Q ω.1 G₁) c t) x (md J Q.t0) := fun ω G₁ hc => by
          refine (seg_z ω.2 hc m0.1 (fun s p q a ha => ea ω G₁ _ fun r => ?_) (ew ω G₁ x ns)).1
          have := (inT_iff Q hl p (q.trans_lt m0.2)).1 r.1
          rw [if_neg h'] at this; exact absurd this.1 (not_lt.2 q)
        rw [← k ω G₁ hc, ← k ω' G₂ hc']; exact (W x hx).1
      have I : ∀ s, md J Q.t0 < s → s ≤ mdR J Q.t1 → vm γ x s = vm γ' x s ∧ (s < mdR J Q.t1 → vl γ x s = vl γ' x s) := fun s h1 h2 => by
        have act : ∀ r, md J Q.t0 < r → r < mdR J Q.t1 → ∀ a : Ac d, (tu a x).isSome = true → ((r, a) ∈ acs γ ↔ (r, a) ∈ acs γ') := fun r p q a ha =>
          rng fun tm => ia x r hx ((inT_iff Q hl tm.1 tm.2).2 (by rw [if_neg h']; exact ⟨p, q⟩)) tm.1 tm.2 a ha
        refine ⟨?_, fun h3 => (seg_op hc hc' h1 (fun r p q a ha => act r p (q.trans_lt h3) a ha) T0).1⟩
        obtain ⟨b', q1, q2, q3, q4⟩ := gap γ.2 γ'.2 h1
        refine seg_vm hc hc' q2 (fun r p q a ha => act r (q1.trans_le p) (q.trans_le h2) a ha) ?_
        rw [vm_eq_vl q1 fun i p q => absurd (q3 i p) (not_le.2 q), vm_eq_vl q1 fun i p q => absurd (q4 i p) (not_le.2 q), T0]
      refine ⟨T0, (I _ (by have := Q.hlen; linarith) le_rfl).1, fun s hs p q => ?_, fun q => absurd q ns⟩
      have := (inT_iff Q hl p q).1 hs
      rw [if_neg h'] at this; exact ⟨(I s this.1 this.2.le).2 this.2, (I s this.1 this.2.le).1⟩
    · have sm : seam Q J x := ⟨hx, h'⟩
      have wd : γ.1.2.1 x = γ'.1.2.1 x := (if_pos sm).trans (if_pos sm).symm
      have act : ∀ r, (md J Q.t0 < r ∨ r < mdR J Q.t1) → ∀ a : Ac d, (tu a x).isSome = true → ((r, a) ∈ acs γ ↔ (r, a) ∈ acs γ') := fun r p a ha =>
        rng fun tm => ia x r hx ((inT_iff Q hl tm.1 tm.2).2 (by rw [if_pos h']; exact p)) tm.1 tm.2 a ha
      have T1 : vm γ x (mdR J Q.t1) = vm γ' x (mdR J Q.t1) := by
        obtain ⟨b', q1, q2, q3, q4⟩ := gap γ.2 γ'.2 m1.1
        refine seg_vm hc hc' q2 (fun r p q a ha => act r (.inr q) a ha) ?_
        have z : ∀ {ω : Hs d}, Can J ω → vl ω x 0 = ω.1.2.1 x := fun hc => vl_none fun j hj => absurd (hc.tm j).1 (not_lt.2 hj)
        rw [vm_eq_vl q1 fun i p q => absurd (q3 i p) (not_le.2 q), vm_eq_vl q1 fun i p q => absurd (q4 i p) (not_le.2 q), z hc, z hc', wd]
      have T1' : vm γ' x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by rw [← T1, (hK.2.1 x hx).2, (w0 ω G₁ x hx).2, (W x hx).2]
      have T0 : vl γ x (md J Q.t0) = vl γ' x (md J Q.t0) := by
        have k : vl ω'.1 x (md J Q.t0) = vl γ' x (md J Q.t0) := by
          have := Q.hlen
          refine seg_vl ω'.2 hc' (by linarith) (fun s p q a ha => ea ω' G₂ _ fun r => ?_) T1'.symm
          have := (inT_iff Q hl (m1.1.trans_le p) (q.trans_lt m0.2)).1 r.1
          rw [if_pos h'] at this
          rcases this with u | u
          · exact absurd u (not_lt.2 q)
          · exact absurd u (not_lt.2 p)
        rw [← k, (hK.2.1 x hx).1, (w0 ω G₁ x hx).1, (W x hx).1]
      refine ⟨T0, T1, fun s hs p q => ?_, fun _ => (seg_op hc hc' m0.2 (fun r p q a ha => act r (.inl p) a ha) T0).1⟩
      have := (inT_iff Q hl p q).1 hs
      rw [if_pos h'] at this
      rcases this with u | u
      · exact seg_op hc hc' u (fun r p q a ha => act r (.inl p) a ha) T0
      · exact seg_z hc hc' p.le (fun r p q a ha => act r (.inr (q.trans_lt u)) a ha) wd
  have K' : Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 γ' := by
    refine ⟨fun i x p hp hR => ?_, fun x hx => ⟨?_, ?_⟩, fun x hx => ?_⟩
    · have tm := hc'.tm i
      have ha : (tu (γ'.1.2.2 i) x).isSome = true := by rw [hp]; rfl
      obtain ⟨j, hj⟩ := mem_acs'.1 ((ia x _ hR.1 hR.2 tm.1 tm.2 _ ha).2 (mem_acs'.2 ⟨i, rfl⟩))
      have e1 : γ.2 j = γ'.2 i := congrArg Prod.fst hj
      have e2 : γ.1.2.2 j = γ'.1.2.2 i := congrArg Prod.snd hj
      have := hK.1 j x p (by rw [e2]; exact hp) (by rw [e1]; exact hR)
      rw [e1] at this
      rw [← ((main x hR.1).2.2.1 _ hR.2 tm.1 tm.2).2, this]
    · rw [← (main x hx).1, (hK.2.1 x hx).1, (w0 ω G₁ x hx).1, (w0 ω' G₂ x hx).1, (W x hx).1]
    · rw [← (main x hx).2.1, (hK.2.1 x hx).2, (w0 ω G₁ x hx).2, (w0 ω' G₂ x hx).2, (W x hx).2]
    · rw [← (main x hx.1).2.2.2 hx, hK.2.2 x hx]
      exact (if_pos hx).trans (if_pos hx).symm
  have S : SameE Q J ω.1 γ := ⟨ea ω G₁, ew ω G₁, fun x hx => by rw [(hK.2.1 x hx).2, (w0 ω G₁ x hx).2]⟩
  have S' : SameE Q J ω'.1 γ' := ⟨ea ω' G₂, ew ω' G₂, fun x hx => by rw [(K'.2.1 x hx).2, (w0 ω' G₂ x hx).2]⟩
  refine ⟨hc', K', ⟨fun x s h0 h1 hx => ⟨?_, fun a f hi ha => glu_act H c h0 h1 hx f hi ha⟩, fun x hx => ?_⟩, fun x s hx hs h0 h1 => ((main x hx).2.2.1 s hs h0 h1).1⟩
  · show vl γ x s = vl γ' x s
    by_cases q : inS Q x ∧ inT Q J s
    · exact ((main x q.1).2.2.1 s q.2 h0 h1).1
    · have E := (Exp_iff Q hl x h0 h1).1 q
      rw [← (ext_vl hl ω.2 hc S h0.le E).1, ← (ext_vl hl ω'.2 hc' S' h0.le E).1]
      exact (H.1 x s h0 h1 hx).1
  · show γ.1.2.1 x = γ'.1.2.1 x
    by_cases q : seam Q J x
    · exact (if_pos q).trans (if_pos q).symm
    · rw [← ew ω G₁ x q, ← ew ω' G₂ x q]; exact H.2 x hx
variable (P : Params) (g : ℝ)
theorem Kf_loc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    {F : Hs d → ℝ≥0∞} (hF : ∀ ω ω' : HB d J, ag X ω ω' → F ω.1 = F ω'.1) :
    Kf P g Q F (extC Q ω.1 G₁) (glu Q G (extC Q ω.1 G₁) c t) = Kf P g Q F (extC Q ω'.1 G₂) (glu Q G (extC Q ω'.1 G₂) c t) := by
  classical
  unfold Kf
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', K', A, V⟩ := glu_loc hl hG hX H (G₂ := G₂) c ht h.1 h.2
    rw [if_pos h, if_pos ⟨hc', K'⟩, hF ⟨_, h.1⟩ ⟨_, hc'⟩ A, Din_loc P g h.1 hc' (fun a ha => ?_) V]
    rw [mem_glu, mem_glu]
    exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m), fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl
  · rw [if_neg h, if_neg fun h' => h ?_]
    obtain ⟨hc', K', -, -⟩ := glu_loc hl hG hX (ag.symm' H) (G₂ := G₁) c ht h'.1 h'.2
    exact ⟨hc', K'⟩
/-- **locality of the kernels** -/
theorem klocC (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) {F : HB d J → ℂ} (mF : Measurable F) (hF : ∀ ω ω', ag X ω ω' → F ω = F ω') :
    ∫ ω, F ω ∂kerC P g Q G (extC Q ω.1 G₁) = ∫ ω, F ω ∂kerC P g Q G (extC Q ω'.1 G₂) := by
  classical
  have e : (kerC P g Q G (extC Q ω.1 G₁)).map F = (kerC P g Q G (extC Q ω'.1 G₂)).map F := by
    ext B hB
    rw [Measure.map_apply mF hB, Measure.map_apply mF hB, ← lintegral_indicator_one (mF hB), ← lintegral_indicator_one (mF hB)]
    let I : HB d J → ℝ≥0∞ := (F ⁻¹' B).indicator 1
    have mI : Measurable I := measurable_one.indicator (mF hB)
    let I' : Hs d → ℝ≥0∞ := Function.extend Subtype.val I 0
    have mI' : Measurable I' := FH.PD.val_emb.measurable_extend mI measurable_const
    have eI : ∀ ω : HB d J, I' ω.1 = I ω := fun ω => Subtype.val_injective.extend_apply I 0 ω
    have hI : ∀ ω ω' : HB d J, ag X ω ω' → I' ω.1 = I' ω'.1 := fun ω ω' h => by
      rw [eI, eI]; simp only [I, Set.indicator_apply, Set.mem_preimage, hF ω ω' h, Pi.one_apply]
    show ∫⁻ ω, I ω ∂_ = ∫⁻ ω, I ω ∂_
    simp only [← eI]
    rw [ker_lint P g Q G _ mI', ker_lint P g Q G _ mI', if_pos (Rok_ext Q ω G₁), if_pos (Rok_ext Q ω' G₂)]
    exact tsum_congr fun c => setLIntegral_congr_fun (Ti_meas Q _) fun t ht => Kf_loc P g hl hG hX H G₁ G₂ c ht.2 hI
  have i : ∀ ν : Measure (HB d J), ∫ ω, F ω ∂ν = ∫ z, z ∂ν.map F := fun ν => (integral_map mF.aemeasurable aestronglyMeasurable_id).symm
  rw [i, i, e]
end two
open FH.R5 (acs_inj mem_acs cell_in)
theorem wilocB (P : Params) (hor : Bool) (Q : (pmB d P hor J).Cb) (X : Finset (pmB d P hor J).Cell) (y : C.Fld) (ω ω' : (pmB d P hor J).Hist) (hQ : (pmB d P hor J).cells Q ⊆ X) (H : ag X ω ω') :
    (pmB d P hor J).wi Q y ω = (pmB d P hor J).wi Q y ω' := by
  classical
  show wiT Q.1 P hor J y ω.1 = wiT Q.1 P hor J y ω'.1
  have hQ' : cls' (d := d) (J := J) Q.1 ⊆ X := hQ
  let f : ℝ × Ac d → ℂ := fun a => if inA Q.1 J a then ta hor y a.2 else 1
  have pr : ∀ ω : HB d J, (∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then ta hor y (ω.1.1.2.2 i) else 1) = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a := fun ω => by
    rw [Finset.prod_image fun i _ j _ h => acs_inj ω h]
  -- an action with a factor has a unit in the cube
  have uni : ∀ {ω : HB d J} {a}, a ∈ acs ω.1 → f a ≠ 1 → (0 < a.1 ∧ a.1 < J) ∧ ∃ u ∈ uo a.2, cellR (u.1, a.1) ∈ X := by
    intro ω a ha hf
    obtain ⟨i, hi⟩ := mem_acs.1 ha
    have tm := ω.2.tm i
    have ia : inA Q.1 J a := by by_contra h; exact hf (if_neg h)
    have e1 : a.1 = ω.1.2 i := by rw [← hi]
    rw [← e1] at tm
    refine ⟨tm, ?_⟩
    obtain ⟨t, b⟩ := a
    cases b with
    | inr p => exact absurd (show f (t, Sum.inr p) = 1 by show (if _ then ta hor y (Sum.inr p) else 1) = 1; rw [if_pos ia]; rfl) hf
    | inl e =>
      obtain ⟨u, hu⟩ : ∃ u, u ∈ uo (Sum.inl e : Ac d) := by
        unfold uo; obtain ⟨e, he⟩ := e
        cases e <;> exact ⟨_, List.mem_map_of_mem List.mem_cons_self⟩
      exact ⟨u, hu, hQ' (cell_in tm.1 tm.2 (ia.2 u hu) ia.1)⟩
  have uin : ∀ {ω : HB d J} {a}, a ∈ acs ω.1 → f a ≠ 1 → inner X a.1 a.2 := by
    intro ω a ha hf u hu
    have ia : inA Q.1 J a := by by_contra h; exact hf (if_neg h)
    have tm := time_mem (z:=a.2) (r:=a.1) ha
    exact Inset.hul_cell (hQ' (cell_in tm.1 tm.2 (ia.2 u hu) ia.1))
  have sub : ∀ {ω ω' : HB d J}, ag X ω ω' → ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)) ∪ Finset.univ.image (fun i => (ω'.1.2 i, ω'.1.1.2.2 i)), f a := fun {ω ω'} H => by
    refine Finset.prod_subset Finset.subset_union_left fun a ha hn => ?_
    by_contra hf
    have ha' : a ∈ acs ω'.1 := by
      rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hn
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact mem_acs.2 ⟨i, hi⟩
    obtain ⟨tm, u, hu, hc⟩ := uni ha' hf
    have free : isMk a.2 = false := by
      obtain ⟨t,b⟩ := a
      cases b with
      | inl e => rfl
      | inr p => exact absurd (by simp [f,ta] : f (t,Sum.inr p) = 1) hf
    have := ((H.1 u.1 a.1 tm.1 tm.2 hc).2 a.2 free (uin ha' hf) ⟨u, hu, rfl⟩).2 ha'
    obtain ⟨i, hi⟩ := mem_acs.1 this
    exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have H' := ag.symm' H
  have oc : ocR J ω.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) = ocR J ω'.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) := by
    unfold ocR
    refine Finset.sum_congr rfl fun x _ => intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ J := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht hI
    rw [Set.uIoc_of_le (Nat.cast_nonneg _)] at hI
    split_ifs with h
    · rw [(H.1 x t hI.1 (lt_of_le_of_ne hI.2 ht) (hQ' (cell_in hI.1 (lt_of_le_of_ne hI.2 ht) h.1 h.2))).1]
    · rfl
  unfold wiT
  rw [pr ω, pr ω', oc, sub H, sub H', Finset.union_comm]

theorem rcB_loc {Q : Box} (hl : Q.len < J) {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : ag X ω ω') (G₁ G₂ : Finset (MkB d J)) : rcB Q (extC Q ω.1 G₁) = rcB Q (extC Q ω'.1 G₂) := by
  classical
  have w0 : (extC Q ω.1 G₁).1 = (extC Q ω'.1 G₂).1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hl hX H h).1
    · rfl
  have w1 : (extC Q ω.1 G₁).2.1 = (extC Q ω'.1 G₂).2.1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hl hX H h).2
    · rfl
  let p : ℝ × Ac d → Bool := fun a => decide (inT Q J a.1 ∧ ∃ u ∈ uo a.2, inS Q u.1)
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have fl : (acs (extC Q ω.1 G₁).2.2.1).filter p = (acs (extC Q ω'.1 G₂).2.2.1).filter p := srt_eq ((srt_pw R.can).filter _) ((srt_pw R'.can).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl]
    have tm : ∀ {ω : HB d J}, a ∈ acs ω.1 → 0 < a.1 ∧ a.1 < J := fun {ω} h => by
      obtain ⟨i, hi⟩ := FH.R5.mem_acs.1 h; rw [← hi]; exact ω.2.tm i
    have key : ∀ {ω ω' : HB d J}, ag X ω ω' → p a = true → ¬ inA Q J a → a ∈ acs ω.1 → a ∈ acs ω'.1 := fun {ω ω'} H hp hout h => by
      obtain ⟨h1, u, hu, h2⟩ := of_decide_eq_true hp
      have t := tm h
      have f := crossing h hout h1 u hu h2
      obtain ⟨s,b⟩ := a
      obtain ⟨e,rfl⟩ := free_of h f
      exact ((H.1 u.1 s t.1 t.2 (hX (FH.R5.cell_in t.1 t.2 h2 h1))).2 _ f
        (inner_cube hX h1 t.1 t.2 e hu h2) ⟨u, hu, rfl⟩).1 h
    exact ⟨fun h => ⟨⟨key H h.2 h.1.2 h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨key (ag.symm' H) h.2 h.1.2 h.1.1, h.1.2⟩, h.2⟩⟩
  unfold rcB recT
  dsimp only
  rw [w0, w1]
  congr 1
  rw [flat_filt _ p (fun a ha => ?_) (acs (extC Q ω.1 G₁).2.2.1), flat_filt _ p (fun a ha => ?_) (acs (extC Q ω'.1 G₂).2.2.1), fl]
  all_goals
    split_ifs with k
    · refine List.flatMap_eq_nil_iff.2 fun u hu => ?_
      have hS : ¬ inS Q u.1 := fun h => by have := of_decide_eq_false ha; exact this ⟨k.1, u, hu, h⟩
      have : (Q.sites.toList.filter fun z => decide (tp d z = u.1)) = [] := List.filter_eq_nil_iff.2 fun z hz h => hS ((inS_iff Q _).2 ⟨z, Finset.mem_toList.1 hz, of_decide_eq_true h⟩)
      rw [this]; rfl
    · rfl
theorem locC (P : Params) (hor : Bool) (g : ℝ) : Loc6 (pmC d J P hor) g ag := by
  classical
  rintro Q X ⟨ω, G₁⟩ ⟨ω', G₂⟩ hX ⟨H, hG⟩
  have hX' : cls' (d := d) (J := J) Q.1 ⊆ X := hX
  have hl := len_lt Q
  have H' : ag X ω ω' := H
  have hG' : (G₁.filter fun z : MkB d J => z.cell ∈ X) = G₂.filter fun z : MkB d J => z.cell ∈ X := by convert hG
  have pl : ∀ {ω ω' : HB d J} {G₁ G₂ : Finset (MkB d J)}, (G₁.filter fun z : MkB d J => z.cell ∈ X) = (G₂.filter fun z : MkB d J => z.cell ∈ X) → plB Q.1 (extC Q.1 ω.1 G₁) → plB Q.1 (extC Q.1 ω'.1 G₂) := fun {ω ω' G₁ G₂} e h z hz he hc => by
    have hz' := Finset.mem_filter.1 hz
    have : z ∈ G₁.filter fun z : MkB d J => z.cell ∈ X := by rw [e]; exact Finset.mem_filter.2 ⟨hz'.1, hX' hc⟩
    exact h z (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 this).1, hz'.2⟩) he hc
  show (adC P g Q.1 (extC Q.1 ω.1 G₁)) = adC P g Q.1 (extC Q.1 ω'.1 G₂)
  refine propext ⟨fun h => ⟨Rok_ext _ _ _, pl hG' h.2.1, ?_⟩, fun h => ⟨Rok_ext _ _ _, pl hG'.symm h.2.1, ?_⟩⟩
  · rw [← rcB_loc hl hX' H' G₁ G₂]; exact h.2.2
  · rw [rcB_loc hl hX' H' G₁ G₂]; exact h.2.2
theorem lxC (P : Params) (hor : Bool) (g : ℝ) : Lx6 (pmC d J P hor) g ag where
  amono _ _ _ _ h H := ⟨fun x t p q c => ⟨(H.1 x t p q (h c)).1, fun a f hi => (H.1 x t p q (h c)).2 a f fun u hu => hul_mono h (hi u hu)⟩, fun x c => H.2 x (h c)⟩
  arefl _ _ := ⟨fun _ _ _ _ _ => ⟨rfl, fun _ _ _ _ => Iff.rfl⟩, fun _ _ => rfl⟩
  wiloc Q X y ω ω' hX H := wilocB P hor Q X y ω ω' hX H
  kloc Q _ _ p q hX hG H _ mF hF := klocC P g (len_lt Q) hG hX H.1 p.2 q.2 mF hF

end FH.RiskH.Edge
#print axioms FH.RiskH.Edge.lxC
#print axioms FH.RiskH.Edge.locC

namespace FH.RiskH.Edge
open FH.R6 FH.HI FH.AR FH.R6.CN
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
section fj
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool)
local notation "𝐘" => Ysy b ε hor d

/-- the veto of a primitive label reads both ends of a move at a failed site -/
theorem veto_reads {Z : Finset (Sl d × Fin J)} {θ : (𝐘).Ω} (hf : foot 1 J θ ⊆ Z)
    {ω ω' : HB d J} (h : ag (SZr d J Z) ω ω') (v : veto b ε hor d J ω.1 θ) :
    veto b ε hor d J ω'.1 θ := by
  refine ⟨fun i x m s => ?_, fun x t t0 tJ hs => ?_⟩
  · by_contra c
    have ht := ω'.2.tm i
    have hc := cell_of b ε hor hf ht.1.le ht.2 c
    have hz := hf (foot_of b ε hor ht.1.le ht.2 c)
    have mem : (ω'.1.2 i,ω'.1.1.2.2 i) ∈ acs ω'.1 := List.mem_ofFn.2 ⟨i, rfl⟩
    obtain ⟨e,he⟩ := free_of mem m
    obtain ⟨u,hu,ex⟩ := tu_uo s
    have hi : inner (SZr d J Z) (ω'.1.2 i) (ω'.1.1.2.2 i) := by
      rw [he] at hu ⊢
      intro w hw
      have star (k : Fin 3) (z : Pl d × Fin J) (q : z ∈ Z ∨ nxt z k ∈ Z) :
          (z,some k) ∈ SZr d J Z :=
        (@Finset.mem_filter _ _ (fun a => Classical.propDecidable _) _ _).2
          ⟨Finset.mem_univ _,q⟩
      have hz' : (u.1,PA.tj J ⌊ω'.1.2 i⌋) ∈ Z := by rw [ex]; exact hz
      rcases ends (J:=J) e hu hw (PA.tj J ⌊ω'.1.2 i⌋) with p|⟨k,_,p|p⟩
      · rw [p]; exact Inset.hul_cell (by rw [ex]; exact hc)
      · exact CT.Tile.hul_mem.mpr (.inr ⟨k,.inr ⟨_,p,star _ _ (.inl hz')⟩⟩)
      · exact CT.Tile.hul_mem.mpr (.inr ⟨k,.inl (star _ _ (.inr (p.symm ▸ hz')))⟩)
    have a := (h.1 x _ ht.1 ht.2 hc).2 (ω'.1.1.2.2 i) m hi ⟨u,hu,ex⟩
    obtain ⟨i', e⟩ := List.mem_ofFn.1 (a.2 mem)
    have e1 : ω.1.2 i' = ω'.1.2 i := congrArg Prod.fst e
    have e2 : ω.1.1.2.2 i' = ω'.1.1.2.2 i := congrArg Prod.snd e
    exact c (by rw [← e1]; exact v.1 i' x (by rw [e2]; exact m) (by rw [e2]; exact s))
  · rw [← (h.1 x t t0 tJ (cell_of b ε hor hf t0.le tJ hs)).1]; exact v.2 x t t0 tJ hs

open Classical in
theorem f_reads (P : Params) (κ : ℝ) (Z : Finset (Sl d × Fin J)) {ω ω' : HB d J}
    (h : ag (SZr d J Z) ω ω') (θ : (𝐘).Ω) (y : C.Fld) :
    (if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω.1 θ y else 0) =
      if cfg b ε hor d J Z θ then f0 b ε P hor d J κ Z ω'.1 θ y else 0 := by
  split_ifs with c
  · unfold f0; congr 1
    exact if_congr ⟨veto_reads b ε hor c.2.2 h, veto_reads b ε hor c.2.2 (ag.symm' h)⟩ rfl rfl
  · rfl
end fj

variable {s : Data} {k : ℕ}

theorem start {hor : Bool} (h : s.Base d J hor) :
    Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g ag s.c c5 s.q.R₀ ∧
    FH.R6.In5 (M:=s.M d J hor) (mGB d J) ag s.c (s.c.lam s.q.R₀ 0) 14 (s.initial d J hor) := by
  obtain ⟨m,i⟩ := h
  refine ⟨⟨m.rate,m.crude,m.geo,m.bgeo,m.balg,m.bconn,m.den,m.ms,locC _ _ _,m.gx,lxC _ _ _,m.mx⟩,
    ⟨?_,i.flag,i.size,i.B⟩⟩
  intro Z
  have hz := i.ok Z
  refine ⟨hz.conn,hz.m1,hz.prob,hz.inside,hz.res,hz.dis,hz.A0,hz.tri,?_,hz.mm⟩
  obtain ⟨gd,hg,hf,ha⟩ := hz.gd
  refine ⟨gd,hg,hf,?_⟩
  intro θ ht f hF
  refine ⟨?_,(ha θ ht f hF).2⟩
  intro p q y hs
  exact f_reads s.b s.q.ε hor s.P s.c.κ Z.1 hs.1 θ.1 y

end FH.RiskH.Edge
#print axioms FH.RiskH.Edge.start
