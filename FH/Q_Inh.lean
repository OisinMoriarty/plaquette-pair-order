/-
FH.Q_Inh: the inherited half-actions of a box in its eight children: each lies in exactly one child, on an outer face of it; tiles; and the resulting demand of count and parity of each child (sum zero; the count demand is, up to
the centre `ν|P|`, minus the centred flux through the three outer quarter faces). No axioms, no `sorry`.
-/
import FH.Q_Near
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Q : Box} {lam : Record}
/-- the face `f` of the child `v` lies on the face `f` of the box -/
def tch (v : V8) : Face → Prop
  | .x1lo => v.1 = 0 | .x1hi => v.1 = 1 | .x2lo => v.2.1 = 0 | .x2hi => v.2.1 = 1 | .tlo => v.2.2 = 0 | .thi => v.2.2 = 1
instance (v : V8) : DecidablePred (tch v) := fun f => by cases f <;> unfold tch <;> infer_instance
def IF (v : V8) : Finset Face := Finset.univ.filter (tch v)
theorem mem_IF {v : V8} {f : Face} : f ∈ IF v ↔ tch v f := by simp [IF]
/-- what is used of the record -/
structure Rok (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  half : ∀ a ∈ lam.acts, a.kind = .half
  tm : ∀ a ∈ lam.acts, a.t ≠ pt Q 1
theorem Rok.tem (h : Rok Q lam) {a} (ha : a ∈ lam.acts) : a.f.temporal = false := ((h.wf a ha).2.2.2.1 (h.half a ha)).1
theorem Rok.foot (h : Rok Q lam) {a} (ha : a ∈ lam.acts) : a.foot = faceFoot a.f a.u.x a.t := by
  have h1 := (h.wf a ha).2.2.2.2 (by rw [h.half a ha]; simp)
  cases hf : a.f <;> rw [hf] at h1 <;> first | exact h1.1 | exact h1
theorem root_x (h : Big Q) (v : V8) (r : ℝ × ℝ) : (r ∈ (⟨.x1lo, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((py Q v.2.1 : ℝ) ≤ r.1 ∧ r.1 < py Q (v.2.1 + 1)) ∧ pt Q v.2.2 ≤ r.2 ∧ r.2 < pt Q (v.2.2 + 1)) ∧
    (r ∈ (⟨.x1hi, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((py Q v.2.1 : ℝ) ≤ r.1 ∧ r.1 < py Q (v.2.1 + 1)) ∧ pt Q v.2.2 ≤ r.2 ∧ r.2 < pt Q (v.2.2 + 1)) ∧
    (r ∈ (⟨.x2lo, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((px Q v.1 : ℝ) ≤ r.1 ∧ r.1 < px Q (v.1 + 1)) ∧ pt Q v.2.2 ≤ r.2 ∧ r.2 < pt Q (v.2.2 + 1)) ∧
    (r ∈ (⟨.x2hi, 0, 0, 0⟩ : Tile).region (ch Q v) ↔ ((px Q v.1 : ℝ) ≤ r.1 ∧ r.1 < px Q (v.1 + 1)) ∧ pt Q v.2.2 ≤ r.2 ∧ r.2 < pt Q (v.2.2 + 1)) := by
  have a1 := ch_X1 h v; have a2 := ch_X2 h v
  have t0 := ch_t0 (Q := Q) v; have t1 := ch_t1 (Q := Q) v
  have p0 : tplane (ch Q v) 0 0 = pt Q v.2.2 := by rw [← t0]; simp [tplane]
  have p1 : tplane (ch Q v) 0 1 = pt Q (v.2.2 + 1) := by rw [← t1]; simp [tplane, Box.t1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Tile.region, ivl1, ivl2, ivlt, xplane, if_true, zero_add, one_ne_zero, if_false, a1, a2, p0, p1, Set.mem_prod, Set.mem_Ico] <;> exact Iff.rfl
/-- **an inherited action lies in the child `v` iff its face is a face of `v` and its foot is on it** -/
theorem inB_iff (h : Big Q) (hR : Rok Q lam) {a : Action} (ha : a ∈ lam.acts) (v : V8) : inB (ch Q v) a ↔ tch v a.f ∧ a.foot ∈ (⟨a.f, 0, 0, 0⟩ : Tile).region (ch Q v) := by
  obtain ⟨w1, w2, w3, w4, w5⟩ := hR.wf a ha
  have hf := hR.tem ha
  have w5 := w5 (by rw [hR.half a ha]; simp)
  have hk := hR.half a ha
  have hm := hR.tm a ha
  have a0 := h.x 0 (by norm_num); have a1 := h.x 1 (by norm_num); have b0 := h.y 0 (by norm_num); have b1 := h.y 1 (by norm_num)
  simp only [zero_add, one_add_one_eq_two] at a0 a1 b0 b1
  have T0 := pt0 Q; have T2 := pt2 Q
  obtain ⟨r1, r2, r3, r4⟩ := root_x h v a.foot
  have tt : (pt Q v.2.2 < a.t ∧ a.t < pt Q (v.2.2 + 1)) ↔ (pt Q v.2.2 ≤ a.t ∧ a.t < pt Q (v.2.2 + 1)) := by
    refine and_congr_left fun _ => ⟨le_of_lt, fun h' => lt_of_le_of_ne h' fun e => ?_⟩
    rcases f2 v.2.2 with h2 | h2 <;> rw [h2] at e <;> simp only [Fin.val_zero, Fin.val_one] at e
    · rw [T0] at e; linarith
    · exact hm e.symm
  have q1 := px0 Q; have q2 := px2 Q; have q3 := py0 Q; have q4 := py2 Q
  rw [mem_Q] at w1
  unfold inB
  rw [mem_ch h, ch_t0, ch_t1, tt]
  cases hf' : a.f with
  | tlo => rw [hf'] at hf; simp [Face.temporal] at hf
  | thi => rw [hf'] at hf; simp [Face.temporal] at hf
  | x1lo =>
    rw [hf'] at w5; obtain ⟨e1, e2⟩ := w5; have e2 := e2 hk
    rw [r1, e1]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : px Q 0 ≤ a.u.x.1 ∧ a.u.x.1 < px Q 1 := by omega
      exact ⟨fun h => ⟨trivial, h.1.2, h.2⟩, fun h => ⟨⟨this, h.2.1⟩, h.2.2⟩⟩
    · have : ¬ (px Q 1 ≤ a.u.x.1) := by omega
      exact ⟨fun h => absurd h.1.1.1 this, fun h => absurd h.1 (by decide)⟩
  | x1hi =>
    rw [hf'] at w5; obtain ⟨e1, e2⟩ := w5; have e2 := e2 hk
    rw [r2, e1]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : ¬ (a.u.x.1 < px Q 1) := by omega
      exact ⟨fun h => absurd h.1.1.2 this, fun h => absurd h.1 (by decide)⟩
    · have : px Q 1 ≤ a.u.x.1 ∧ a.u.x.1 < px Q 2 := by omega
      exact ⟨fun h => ⟨trivial, h.1.2, h.2⟩, fun h => ⟨⟨this, h.2.1⟩, h.2.2⟩⟩
  | x2lo =>
    rw [hf'] at w5; obtain ⟨e1, e2⟩ := w5; have e2 := e2 hk
    rw [r3, e1]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : py Q 0 ≤ a.u.x.2 ∧ a.u.x.2 < py Q 1 := by omega
      exact ⟨fun h => ⟨trivial, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, this⟩, h.2.2⟩⟩
    · have : ¬ (py Q 1 ≤ a.u.x.2) := by omega
      exact ⟨fun h => absurd h.1.2.1 this, fun h => absurd h.1 (by decide)⟩
  | x2hi =>
    rw [hf'] at w5; obtain ⟨e1, e2⟩ := w5; have e2 := e2 hk
    rw [r4, e1]; simp only [Int.cast_le, Int.cast_lt, tch]
    rcases f2 v.2.1 with h1 | h1 <;> rw [h1] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two]
    · have : ¬ (a.u.x.2 < py Q 1) := by omega
      exact ⟨fun h => absurd h.1.2.2 this, fun h => absurd h.1 (by decide)⟩
    · have : py Q 1 ≤ a.u.x.2 ∧ a.u.x.2 < py Q 2 := by omega
      exact ⟨fun h => ⟨trivial, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, this⟩, h.2.2⟩⟩
open Classical in
/-- the inherited actions of the child -/
def inh (Q : Box) (lam : Record) (v : V8) : List Action := lam.acts.filter fun a => inB (ch Q v) a
theorem mem_inh {v : V8} {a} : a ∈ inh Q lam v ↔ a ∈ lam.acts ∧ inB (ch Q v) a := by simp [inh]
open Classical in
/-- the raw tiles of a child carry the actions of the corresponding tile of the box -/
theorem on_inh (h : Big Q) (hR : Rok Q lam) (v : V8) {T : Tile} (hT : tch v T.f) (h1 : T.k1 < 2 ^ T.j) (h2 : T.k2 < 2 ^ T.j) :
    (inh Q lam v).filter (fun a => a.f = T.f ∧ a.foot ∈ T.region (ch Q v)) = onTile Q lam (emb v T) := by
  unfold inh onTile
  rw [List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  rw [emb_f, emb_region h v h1 h2, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨fun h => h.1, fun h' => ⟨h', (inB_iff h hR ha v).2 ⟨by rw [h'.1]; exact hT, ?_⟩⟩⟩
  rw [h'.1]
  exact tile_sub (ch_lat h v) T.f T.j T.k1 T.k2 h1 h2 h'.2
theorem inh_face (h : Big Q) (hR : Rok Q lam) (v : V8) {a} (ha : a ∈ inh Q lam v) : tch v a.f := by
  obtain ⟨h1, h2⟩ := mem_inh.1 ha; exact ((inB_iff h hR h1 v).1 h2).1
/-- sums over the actions of the box split over the children -/
theorem inh_sum {A : Type*} [AddCommMonoid A] (h : Big Q) (hR : Rok Q lam) (g : Action → A) : ∑ v, ((inh Q lam v).map g).sum = (lam.acts.map g).sum := by
  classical
  unfold inh
  simp only [sum_filter_list]
  rw [← sum_list_comm]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  obtain ⟨w1, w2, w3, -⟩ := hR.wf a ha
  have D := (two h).D
  obtain ⟨v, -, h1⟩ := D.cov a.u.x w1 a.t w2 w3 (hR.tm a ha)
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _) fun v' _ hne => if_neg fun h2 => hne (D.dis v' (Finset.mem_univ _) v (Finset.mem_univ _) a.u.x a.t h2.1 h2.2 h1.1 h1.2)]
  exact if_pos h1
theorem layer_sum {A : Type*} [AddCommMonoid A] (h : Big Q) (c : Fin 2) (g : Site → A) : ∑ a : Fin 2, ∑ b : Fin 2, ∑ x ∈ (ch Q (a, b, c)).sites, g x = ∑ x ∈ Q.sites, g x := by
  classical
  have D := (two h).D
  have ne := (two h).lt
  have t : ∃ t, Q.t0 < t ∧ t < Q.t1 ∧ t ≠ pt Q 1 ∧ ∀ v : V8, ((ch Q v).t0 < t ∧ t < (ch Q v).t1) ↔ v.2.2 = c := by
    have T0 := pt0 Q; have T2 := pt2 Q
    refine ⟨(pt Q c + pt Q (c + 1)) / 2, ?_⟩
    rcases f2 c with rfl | rfl <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] <;>
      refine ⟨by linarith, by linarith, fun h => by linarith, fun v => ?_⟩ <;> rw [ch_t0, ch_t1] <;>
      rcases f2 v.2.2 with h | h <;> rw [h] <;> simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] <;> simp <;> first | (constructor <;> linarith) | (intro; linarith)
  obtain ⟨t, t0, t1, t2, t3⟩ := t
  rw [← Fintype.sum_prod_type' (f := fun a b => ∑ x ∈ (ch Q (a, b, c)).sites, g x)]
  have e : Q.sites = Finset.univ.biUnion fun q : Fin 2 × Fin 2 => (ch Q (q.1, q.2, c)).sites := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · intro hx
      obtain ⟨⟨a, b, c'⟩, -, h1, h2⟩ := D.cov x hx t t0 t1 t2
      have := (t3 _).1 h2; simp only at this; subst this; exact ⟨(a, b), h1⟩
    · rintro ⟨q, hq⟩; exact (D.sub _ (Finset.mem_univ _)).1 hq
  rw [e, Finset.sum_biUnion]
  intro q _ q' _ hne
  refine Finset.disjoint_left.2 fun x h1 h2 => hne ?_
  have := D.dis (q.1, q.2, c) (Finset.mem_univ _) (q'.1, q'.2, c) (Finset.mem_univ _) x t h1 ((t3 _).2 rfl) h2 ((t3 _).2 rfl)
  simp only [Prod.mk.injEq] at this; exact Prod.ext this.1 this.2.1
/-- demand of count of a child: minus what the given data contribute to its net count -/
def dem (Q : Box) (lam : Record) (v : V8) : ℤ := (if v.2.2 = 0 then count (ch Q v).sites lam.wlo else - count (ch Q v).sites lam.whi) + sumDn (inh Q lam v)
def demp (Q : Box) (lam : Record) (v : V8) : ZMod 2 := (if v.2.2 = 0 then parity (ch Q v).sites lam.wlo else - parity (ch Q v).sites lam.whi) + ((inh Q lam v).map fun a => a.u.dpar).sum
theorem dem_zero (h : Big Q) (hR : Rok Q lam) (hn : netCount Q lam = 0) : ∑ v, dem Q lam v = 0 := by
  have e0 := layer_sum h 0 fun x => (lam.wlo x).n
  have e1 := layer_sum h 1 fun x => (lam.whi x).n
  unfold dem; rw [Finset.sum_add_distrib]
  have := inh_sum h hR fun a => a.u.dn
  unfold sumDn; rw [this]
  unfold netCount sumDn count at hn
  have s : ∑ v : V8, (if v.2.2 = 0 then count (ch Q v).sites lam.wlo else - count (ch Q v).sites lam.whi) = count Q.sites lam.wlo - count Q.sites lam.whi := by
    unfold count; rw [← e0, ← e1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]; ring
  rw [s]; unfold count; linarith
theorem demp_zero (h : Big Q) (hR : Rok Q lam) (hn : netParity Q lam = 0) : ∑ v, demp Q lam v = 0 := by
  have e0 := layer_sum h 0 fun x => (lam.wlo x).par
  have e1 := layer_sum h 1 fun x => (lam.whi x).par
  unfold demp; rw [Finset.sum_add_distrib]
  rw [inh_sum h hR fun a => a.u.dpar]
  unfold netParity at hn
  have s : ∑ v : V8, (if v.2.2 = 0 then parity (ch Q v).sites lam.wlo else - parity (ch Q v).sites lam.whi) = parity Q.sites lam.wlo - parity Q.sites lam.whi := by
    unfold parity; rw [← e0, ← e1]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, if_true, if_neg (show ¬ (1 : Fin 2) = 0 by decide)]; ring
  rw [s]
  have h2 : ∀ a b c : ZMod 2, a - b - c = 0 → b - a + c = 0 := by decide
  exact h2 _ _ _ hn
end FH.QG
