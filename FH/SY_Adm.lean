/-
FH.SY_Adm: **`AdmJ` is a theorem** (`admJ`): `{(Q,ω,G) : Q admitted for its record}` is measurable for `pmC` (B.D7, C.1). No axioms, no `sorry`.
-/
import FH.SY_Ker
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.K (QM Dm RM SA evA)
open FH.PD (dec_m)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma flt_flat {α β : Type*} (l : List α) (p : α → Bool) (f : α → List β) : (l.filter p).flatMap f = l.flatMap fun a => if p a = true then f a else [] := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p a = true <;> simp [List.filter_cons, h, ih]
open Classical in
/-- the halves of one unit at one lift, symbolically -/
def hs1 {k : ℕ} (Q : Box) (i : Fin k) (a : Ac d) (u : Pl d × Letter × Letter) (z : Site) : List (SA k) :=
  let ot (z' : Site) : Prop := z' ∉ Q.sites ∧ ∃ v ∈ uo a, v.1 = tp d z' ∧ ¬ inS Q v.1
  let mk (f : Face) : List (SA k) := [.inl (i, ⟨z, u.2.1, u.2.2⟩, f, z, .half)]
  if ot (z.1 - 1, z.2) then mk .x1lo else if ot (z.1 + 1, z.2) then mk .x1hi else if ot (z.1, z.2 - 1) then mk .x2lo else if ot (z.1, z.2 + 1) then mk .x2hi else []
/-- lifted times -/
def Tl (Q : Box) (J : ℕ) {k : ℕ} (t : Fin k → ℝ) (i : Fin k) : ℝ := Q.t0 + Q.len / 2 + cdf J (t i - (Q.t0 + Q.len / 2))
open Classical in
/-- the wall actions, symbolically -/
def Lsy (c : Nm d) (Q : Box) (J : ℕ) (t : Fin c.1 → ℝ) : List (SA c.1) := (List.finRange c.1).flatMap fun i =>
  if ¬ inA Q J (t i, c.2.2 i) ∧ inT Q J (t i) ∧ isMk (c.2.2 i) = false then
    (uo (c.2.2 i)).flatMap fun u => (Q.sites.toList.filter fun z => decide (tp d z = u.1)).flatMap fun z => hs1 Q i (c.2.2 i) u z else []
lemma acts_eq (c : Nm d) (Q : Box) (t : Fin c.1 → ℝ) (G : Finset (MkB d J)) : (rcB Q (extC Q (⟨c, t⟩ : Hs d) G)).acts = (Lsy c Q J t).map (evA (Tl Q J t)) := by
  classical
  unfold rcB recT extC Lsy
  dsimp only
  rw [acs_mkH', flt_flat]
  unfold acs
  rw [List.ofFn_eq_map, List.flatMap_map, List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  dsimp only
  by_cases h1 : inA Q J (t i, c.2.2 i)
  · rw [if_neg (by simp [h1]), if_neg (fun h => h.1 h1)]; rfl
  rw [if_pos (by simp [h1])]
  by_cases h2 : inT Q J (t i) ∧ isMk (c.2.2 i) = false
  · rw [if_pos h2, if_pos ⟨h1, h2⟩, List.map_flatMap]
    refine List.flatMap_congr fun u _ => ?_
    rw [List.map_flatMap]
    refine List.flatMap_congr fun z _ => ?_
    unfold hs1; dsimp only
    split_ifs <;> rfl
  · rw [if_neg h2, if_neg (fun h => h2 h.2)]; rfl
variable {Z : Type} [MeasurableSpace Z] {Q : Z → Box}
lemma hs1_dm {k : ℕ} (hQ : QM Q) (i : Fin k) (a : Ac d) (u) (z : Site) : Dm fun w => hs1 (Q w) i a u z := by
  classical
  have ot : ∀ z' : Site, MeasurableSet {w | z' ∉ (Q w).sites ∧ ∃ v ∈ uo a, v.1 = tp d z' ∧ ¬ inS (Q w) v.1} := fun z' => by
    refine mand (mnot (hQ.sites.pre {S | z' ∈ S})) ?_
    have := FH.K.ms_exists_list (Z := Z) (uo a) (p := fun (v : Pl d × Letter × Letter) w => v.1 = tp d z' ∧ ¬ inS (Q w) v.1) fun v => mand (MeasurableSet.const _) (mnot (inS_f hQ v.1))
    exact this
  unfold hs1; dsimp only
  exact .ite (ot _) (.const _) (.ite (ot _) (.const _) (.ite (ot _) (.const _) (.ite (ot _) (.const _) (.const _))))
lemma Lsy_dm (c : Nm d) (hQ : QM Q) {T : Z → Fin c.1 → ℝ} (hT : Measurable T) : Dm fun w => Lsy c (Q w) J (T w) := by
  classical
  unfold Lsy
  refine Dm.flatMap _ fun i => .ite (mand (mnot (inA_f hQ (tc c hT i) _)) (mand (inT_f hQ (tc c hT i)) (MeasurableSet.const _))) (Dm.flatMap _ fun u => ?_) (.const _)
  exact (hQ.sites.comp fun S => S.toList.filter fun z => decide (tp d z = u.1)).bind (G := fun l w => l.flatMap fun z => hs1 (Q w) i (c.2.2 i) u z) fun l => Dm.flatMap l fun z => hs1_dm hQ i _ u z
/-- the record of a history with fixed names -/
lemma rc_RM (c : Nm d) (hQ : QM Q) {T : Z → Fin c.1 → ℝ} (hT : Measurable T) : RM (fun w => Tl (Q w) J (T w)) (fun w => rcB (Q w) (extC (Q w) (⟨c, T w⟩ : Hs d) (∅ : Finset (MkB d J)))) fun w => Lsy c (Q w) J (T w) := by
  classical
  have m0 : Measurable fun w (x : Pl d) => if inS (Q w) x then vl (⟨c, T w⟩ : Hs d) x (md J (Q w).t0) else .e :=
    measurable_pi_lambda _ fun x => Measurable.ite (inS_f hQ x) (vl_f c hT (md_m hQ.t0) x) measurable_const
  have m1 : Measurable fun w (x : Pl d) => if inS (Q w) x then vm (⟨c, T w⟩ : Hs d) x (mdR J (Q w).t1) else .e :=
    measurable_pi_lambda _ fun x => Measurable.ite (inS_f hQ x) (vm_f c hT (mdR_m hQ.t1) x) measurable_const
  exact ⟨hQ.sites.map2 (.of_countable m0) fun S (v : Pl d → Letter) z => if z ∈ S then v (tp d z) else .e, hQ.sites.map2 (.of_countable m1) fun S (v : Pl d → Letter) z => if z ∈ S then v (tp d z) else .e,
    Lsy_dm c hQ hT, fun w => acts_eq c _ _ _⟩
lemma rc_G (Q : Box) (ω : Hs d) (G : Finset (MkB d J)) : rcB Q (extC Q ω G) = rcB Q (extC Q ω (∅ : Finset (MkB d J))) := rfl
theorem adm_m (P : Params) (H : ℝ≥0∞) : MeasurableSet {p : Hs d × CbB d J | Admitted P H p.2.1 (rcB p.2.1 (extC p.2.1 p.1 (∅ : Finset (MkB d J))))} := by
  refine measurableSet_setOf.2 (hs_prod fun c => measurableSet_setOf.1 ?_)
  have hQ : QM fun p : (Fin c.1 → ℝ) × CbB d J => p.2.1 := QM.cm qm_cb measurable_snd
  have hT : Measurable fun p : (Fin c.1 → ℝ) × CbB d J => Tl p.2.1 J p.1 := by
    have mc := hQ.t0.add (hQ.len.div_const 2)
    exact measurable_pi_lambda _ fun i => mc.add (cdf_m (((measurable_pi_apply i).comp measurable_fst).sub mc))
  exact FH.K.adm_ms hT hQ (rc_RM (J := J) c hQ measurable_fst) P H
lemma cls_f (hQ : QM Q) (c : RC d J) : MeasurableSet {z | c ∈ cls' (d := d) (J := J) (Q z)} := by
  have a : Measurable fun z => ((Q z).L1 : ℝ) := (hQ.i.comp fun q => (q.2.2.1 : ℝ)).measb
  have b : Measurable fun z => ((Q z).L2 : ℝ) := (hQ.i.comp fun q => (q.2.2.2.1 : ℝ)).measb
  have a1 : Measurable fun z => ((Q z).x1 : ℝ) := (hQ.i.comp fun q => (q.1 : ℝ)).measb
  have b1 : Measurable fun z => ((Q z).x2 : ℝ) := (hQ.i.comp fun q => (q.2.1 : ℝ)).measb
  simp only [cls', Finset.mem_filter, Finset.mem_univ, true_and, rlc]
  refine mand (measurableSet_lt ?_ ((a.div_const _).add_const _)) (mand (measurableSet_lt ?_ ((b.div_const _).add_const _)) (measurableSet_lt ?_ ((hQ.len.div_const _).add_const _)))
  · exact FH.K.abs_m (cdf_m (measurable_const.sub (a1.add ((a.sub_const _).div_const _))))
  · exact FH.K.abs_m (cdf_m (measurable_const.sub (b1.add ((b.sub_const _).div_const _))))
  · exact FH.K.abs_m (cdf_m (measurable_const.sub (hQ.t0.add (hQ.len.div_const _))))
lemma isEd_m : MeasurableSet {z : MkB d J | z.isEd = true} := by
  have e : {z : MkB d J | z.isEd = true} = cd ⁻¹' {c | ∃ p, c = Sum.inr (Sum.inr p)} := by
    ext z; cases z with
    | ed c n h => exact ⟨fun _ => ⟨_, rfl⟩, fun _ => rfl⟩
    | un => exact ⟨fun h => absurd h (by simp [MkB.isEd]), fun ⟨p, h⟩ => by simp [cd] at h⟩
    | ps => exact ⟨fun h => absurd h (by simp [MkB.isEd]), fun ⟨p, h⟩ => by simp [cd] at h⟩
  rw [e]; exact cd_m trivial
/-- planarity of the record along measurable families of cubes and mark lists -/
lemma plB_f (hQ : QM Q) {G : Z → Finset (MkB d J)} (hG : @Measurable _ _ _ (mGB d J) G) (ω : Z → Hs d) : MeasurableSet {z | plB (Q z) (extC (Q z) (ω z) (G z))} := by
  classical
  have ms : ∀ c : RC d J, MeasurableSet {z : MkB d J | z.isEd = true ∧ z.cell = c} := fun c => mand isEd_m (cell_m {c})
  have e : {z | plB (Q z) (extC (Q z) (ω z) (G z))} = {z | ∀ c : RC d J, (∃ m ∈ G z, m ∈ {m : MkB d J | m.isEd = true ∧ m.cell = c}) → ¬ 0 < dep (Q z) c → ¬ c ∈ cls' (d := d) (J := J) (Q z)} := by
    ext p
    constructor
    · rintro h c ⟨z, hz, h1, rfl⟩ h3
      exact h z (Finset.mem_filter.2 ⟨hz, h3⟩) h1
    · intro h z hz h1
      have hz' := Finset.mem_filter.1 hz
      exact h _ ⟨z, hz'.1, h1, rfl⟩ hz'.2
  rw [e]
  refine mall fun c => ?_
  have h1 : MeasurableSet {z | ∃ m ∈ G z, m ∈ {m : MkB d J | m.isEd = true ∧ m.cell = c}} := hG (hit_m (ms c))
  have h2 : MeasurableSet {z | ¬ 0 < dep (Q z) c} := mnot (dep_f hQ c)
  have h3 : MeasurableSet {z | ¬ c ∈ cls' (d := d) (J := J) (Q z)} := mnot (cls_f hQ c)
  have h4 : MeasurableSet {z | ¬ 0 < dep (Q z) c → ¬ c ∈ cls' (d := d) (J := J) (Q z)} := mim h2 h3
  exact mim h1 h4
lemma adC_f (P : Params) (g : ℝ) {q : Z → CbB d J} (hq : Measurable q) {ω : Z → HB d J} (hω : Measurable ω) {G : Z → Finset (MkB d J)} (hG : @Measurable _ _ _ (mGB d J) G) :
    MeasurableSet {z | adC P g (q z).1 (extC (q z).1 (ω z).1 (G z))} := by
  have hA : MeasurableSet {z | Admitted P (FHG.Hof g) (q z).1 (rcB (q z).1 (extC (q z).1 (ω z).1 (∅ : Finset (MkB d J))))} := ((measurable_subtype_coe.comp hω).prodMk hq) (adm_m P (FHG.Hof g))
  have hP := plB_f (QM.cm qm_cb hq) hG fun z => (ω z).1
  have e : {z | adC P g (q z).1 (extC (q z).1 (ω z).1 (G z))} = {z | plB (q z).1 (extC (q z).1 (ω z).1 (G z)) ∧ Admitted P (FHG.Hof g) (q z).1 (rcB (q z).1 (extC (q z).1 (ω z).1 (∅ : Finset (MkB d J))))} := by
    ext p; exact ⟨fun h => h.2, fun h => ⟨Rok_ext _ _ _, h⟩⟩
  rw [e]; exact mand hP hA
/-- **admission is jointly measurable** -/
theorem admJ : AdmJ := fun P hor g _ _ d J _ _ =>
  @adC_f d _ J _ (CbB d J × HB d J × Finset (MkB d J)) (@Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J))) P g _
    (@measurable_fst _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J))) _
    (@Measurable.comp _ _ _ (@Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J))) (@Prod.instMeasurableSpace _ _ _ (mGB d J)) _ _ _ (@measurable_fst _ _ _ (mGB d J)) (@measurable_snd _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J)))) _
    (@Measurable.comp _ _ _ (@Prod.instMeasurableSpace _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J))) (@Prod.instMeasurableSpace _ _ _ (mGB d J)) (mGB d J) _ _ (@measurable_snd _ _ _ (mGB d J)) (@measurable_snd _ _ _ (@Prod.instMeasurableSpace _ _ _ (mGB d J))))
end FH.SY
#print axioms FH.SY.admJ
