/-
A necessary condition for a Shw witness and its exact transport.
The original RevSafe condition permits compound actions. If two
visible units at one time disagree at one site, there is no witness.
This is independent of whether the total word run succeeded.
-/
import FH.P84S_Seen
import FH.R6_Real
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d]
    {X Y : Finset Cell} {h k : History}
    {s : ℝ} {a b : Ac d} {u v : Pl d × Letter × Letter}

lemma uo_single (hd : 2 ≤ d) (ha : gd a)
    (hu : u ∈ uo a) (hv : v ∈ uo a) (e : u.1 = v.1) : u = v := by
  rcases a with f | p
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    have eq := R4.unit_inj hd hr hw (tp_eq_red.mp e)
    rw [eq]
  · obtain ⟨x,c₁,c₂,z,rfl⟩ := ha
    rw [List.mem_singleton.mp hu,List.mem_singleton.mp hv]

lemma uo_nonempty (ha : gd a) : ∃ u, u ∈ uo a := by
  rcases a with ⟨e,he⟩ | p
  · cases e <;> exact ⟨_,List.mem_cons_self⟩
  · obtain ⟨x,c₁,c₂,z,rfl⟩ := ha
    exact ⟨_,List.mem_cons_self⟩

lemma occ_good (ha : Occ X h s a) : gd a := by
  rcases a with f | p
  · trivial
  · obtain ⟨_,⟨x,c₁,c₂⟩,_,rfl⟩ := ha
    exact ⟨x,c₁,c₂,0,rfl⟩

lemma occ_seen (ha : Occ X h s a) (hu : u ∈ uo a) : seen d X h s u := by
  rcases a with f | p
  · exact (ha.1 _).mp hu
  · obtain ⟨_,v,hv,rfl⟩ := ha
    exact (List.mem_singleton.mp hu).symm ▸ hv

lemma seen_occ (hu : seen d X h s u) : ∃ a : Ac d, Occ X h s a ∧ u ∈ uo a := by
  by_cases he : ∃ f : EvT d, isEv X h s f
  · obtain ⟨f,hf⟩ := he
    exact ⟨.inl f,hf,(hf.1 u).mpr hu⟩
  · exact ⟨.inr ([u],some 0,false),⟨he,u,hu,rfl⟩,List.mem_cons_self⟩

lemma occ_shown {ω : HB d J} (hw : Shw X h ω) (ha : Occ X h s a) : (s,a) ∈ acs ω.1 := by
  obtain ⟨v,hv⟩ := uo_nonempty (occ_good ha)
  obtain ⟨q,_,_,u,_,hx,rfl⟩ := occ_seen ha hv
  exact ((hw _ hx s ⟨Int.floor_le _,Int.lt_floor_add_one _⟩).2 a ⟨_,hv,rfl⟩).mpr ha

lemma same_act {ω : HB d J} (ha : (s,a) ∈ acs ω.1) (hb : (s,b) ∈ acs ω.1)
    (hu : u ∈ uo a) (hv : v ∈ uo b) (e : u.1 = v.1) : a = b := by
  obtain ⟨i,hi⟩ := mem_acs'.mp ha
  obtain ⟨j,hj⟩ := mem_acs'.mp hb
  obtain ⟨ti,ai⟩ := Prod.mk.inj hi
  obtain ⟨tj,aj⟩ := Prod.mk.inj hj
  by_cases q : i = j
  · subst j; exact ai.symm.trans aj
  exact (ω.2.dj i j q (ti.trans tj.symm) u (ai.symm ▸ hu) v (aj.symm ▸ hv) e).elim

structure Displayable (d : ℕ) [NeZero d] (X : Finset Cell) (h : History) : Prop where
  finite : {p : ℝ × Ac d | Occ X h p.1 p.2}.Finite
  unique : ∀ s (a b : Ac d), Occ X h s a → Occ X h s b →
    ∀ u ∈ uo a, ∀ v ∈ uo b, u.1 = v.1 → a = b ∧ u = v

theorem displayable (hd : 2 ≤ d) {ω : HB d J} (hw : Shw X h ω) : Displayable d X h := by
  refine ⟨(List.finite_toSet (acs ω.1)).subset (fun p hp => occ_shown hw hp), ?_⟩
  intro s a b ha hb u hu v hv e
  have eq := same_act (occ_shown hw ha) (occ_shown hw hb) hu hv e
  subst b
  exact ⟨rfl,uo_single hd (occ_good ha) hu hv e⟩

theorem Displayable.single (hd : Displayable d X h) (hu : seen d X h s u)
    (hv : seen d X h s v) (e : u.1 = v.1) : u = v := by
  obtain ⟨a,ha,hu⟩ := seen_occ hu
  obtain ⟨b,hb,hv⟩ := seen_occ hv
  exact (hd.unique s a b ha hb u hu v hv e).2

theorem Motion.Views.display {m : Motion} (o : m.Views X h Y k) (hd : Displayable d X h) :
    Displayable d Y k := by
  refine ⟨(hd.finite.image (fun p => (m.t.real p.1,m.ac p.2))).subset ?_, ?_⟩
  · rintro ⟨t,a⟩ ha
    exact ⟨(m.t.real t,m.ac a),o.symm.occ_fwd ha,Prod.ext (m.t.real_real _) (m.ac_ac _)⟩
  · intro t a b ha hb u hu v hv e
    have eq : (m.unit u).1 = (m.unit v).1 := congrArg m.pl e
    obtain ⟨ea,eu⟩ := hd.unique _ _ _ (o.symm.occ_fwd ha) (o.symm.occ_fwd hb)
      _ (m.mem_uo.mpr hu) _ (m.mem_uo.mpr hv) eq
    exact ⟨Function.Involutive.injective m.ac_ac ea, Function.Involutive.injective m.unit_unit eu⟩

/-- In a chart the canonical representative of a visible site is the
site itself. Taking a time index does not wrap around the seam. -/
def Indoor (d J : ℕ) (Y : Finset Cell) : Prop :=
  ∀ z ∈ Y, inW d z.1 ∧ 0 < z.2 ∧ z.2 < J

omit [NeZero d] in
theorem indoor (hJ : 4 ≤ J) (hf : fits d J X) : Indoor d J (window d J X) := by
  intro z hz
  obtain ⟨p,_,t⟩ := hf.2 z hz
  refine ⟨p,?_,t⟩
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  have e : PA.lo X (fun z => z.2) ≤ u.2 := by
    unfold PA.lo; rw [dif_pos hf.1]; exact Finset.inf'_le _ hu
  change 0 < u.2 + sT J X
  unfold sT; omega

omit [NeZero d] in
lemma Indoor.time (hY : Indoor d J X) {z : Cell} (hz : z ∈ X) (ht : s ∈ cellTime z.2) :
    0 < s ∧ s < J := by
  have hl : (0:ℝ) < z.2 := by exact_mod_cast (hY z hz).2.1
  have hu : (z.2:ℝ) + 1 ≤ J := by exact_mod_cast (show z.2 + 1 ≤ J by have := (hY z hz).2.2; omega)
  exact ⟨hl.trans_le ht.1,ht.2.trans_le hu⟩

theorem Indoor.occ_time (hY : Indoor d J X) (ha : Occ X h s a) : 0 < s ∧ s < J := by
  obtain ⟨v,hv⟩ := uo_nonempty (occ_good ha)
  obtain ⟨_,_,_,_,_,hx,_⟩ := occ_seen ha hv
  exact hY.time hx ⟨Int.floor_le _,Int.lt_floor_add_one _⟩

theorem Indoor.lift (hY : Indoor d J X) {x : Site} {i : ℤ} (hx : (x,i) ∈ X) :
    P84S.lift (tp d x) = x := by
  have h := (hY _ hx).1
  rw [lift_tp, R4.bx_red ((R4.mem_bx _).mpr ⟨⟨h.1,h.2.1⟩,h.2.2⟩)]

theorem Indoor.occ_site (hY : Indoor d J X) (ha : Occ X h s a) (hu : u ∈ uo a) :
    (P84S.lift u.1,⌊s⌋) ∈ X := by
  obtain ⟨_,_,_,_,_,hx,rfl⟩ := occ_seen ha hu
  rw [hY.lift hx]; exact hx

end FH.P84S
#print axioms FH.P84S.displayable
#print axioms FH.P84S.Displayable.single
#print axioms FH.P84S.Motion.Views.display
#print axioms FH.P84S.indoor
#print axioms FH.P84S.Indoor.occ_site
