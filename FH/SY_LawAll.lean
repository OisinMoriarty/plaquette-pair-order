/-
FH.SY_LawAll. Trial laws for all radii, individually for each convention.
The phase of an arbitrary Box can have an integer offset outside 0..255.
Reduce the residue and keep the quotient to make the maps invertible on
every box. On the actual candidates the quotient is zero. The restriction
to the torus size conditions commutes with all four maps.
-/
import FH.SY_Law
open MeasureTheory FH.C FH.PA FH.PB FH.R6
open scoped ENNReal
noncomputable section
namespace FH.SY

def offR (n : ℤ) := (1 - n) % 256 + (n - n % 256)
def offT (e n : ℤ) := (n + e) % 256 + (n - n % 256)

lemma offR_inv (n : ℤ) : offR (offR n) = n := by unfold offR; omega
lemma offT_inv (e n : ℤ) : offT (-e) (offT e n) = n := by unfold offT; omega
lemma offR_norm (n : Fin b₀) : offR (n : ℕ) = ((1 : ℤ) - (n : ℕ)) % 256 := by
  have : (n : ℕ) < 256 := n.2
  unfold offR; omega
lemma offT_norm (e : ℤ) (n : Fin b₀) : offT e (n : ℕ) = ((n : ℕ) + e) % 256 := by
  have : (n : ℕ) < 256 := n.2
  unfold offT; omega

def xBox (Q : Box) : Box := { Q with x1 := 1 - Q.x1 - Q.L1, ph := { Q.ph with o := (offR Q.ph.o.1, Q.ph.o.2), up1 := !Q.ph.up1 } }
def yBox (Q : Box) : Box := { Q with x2 := 1 - Q.x2 - Q.L2, ph := { Q.ph with o := (Q.ph.o.1, offR Q.ph.o.2), up2 := !Q.ph.up2 } }
def shiftBox (e : ℤ × ℤ) (s : ℝ) (Q : Box) : Box :=
  { Q with x1 := Q.x1 + e.1, x2 := Q.x2 + e.2, t0 := Q.t0 + s, ph := { Q.ph with o := (offT e.1 Q.ph.o.1, offT e.2 Q.ph.o.2) } }

lemma xBox_inv (Q : Box) : xBox (xBox Q) = Q := by
  simp only [xBox, offR_inv, Bool.not_not]
  rw [show 1 - (1 - Q.x1 - Q.L1) - Q.L1 = Q.x1 by ring]
lemma yBox_inv (Q : Box) : yBox (yBox Q) = Q := by
  simp only [yBox, offR_inv, Bool.not_not]
  rw [show 1 - (1 - Q.x2 - Q.L2) - Q.L2 = Q.x2 by ring]
lemma rvB_inv (Q : Box) : rvB (rvB Q) = Q := by
  simp only [rvB, Bool.not_not]
  rw [show -(-Q.t0 - Q.len) - Q.len = Q.t0 by ring]
lemma shiftBox_inv (e : ℤ × ℤ) (s : ℝ) (Q : Box) :
    shiftBox (-e) (-s) (shiftBox e s Q) = Q := by
  simp [shiftBox, offT_inv]

lemma xBox_m : Measurable xBox := box_map (fun q => ((1 - q.1.1 - q.1.2.2.1, q.1.2), ((offR q.2.1.1, q.2.1.2), !q.2.2.1, q.2.2.2))) (fun _ => rfl) box_parts.2.1 box_parts.2.2.1 box_parts.2.2.2
lemma yBox_m : Measurable yBox := box_map (fun q => ((q.1.1, 1 - q.1.2.1 - q.1.2.2.2, q.1.2.2), ((q.2.1.1, offR q.2.1.2), q.2.2.1, !q.2.2.2.1, q.2.2.2.2))) (fun _ => rfl) box_parts.2.1 box_parts.2.2.1 box_parts.2.2.2
lemma shiftBox_m (e : ℤ × ℤ) (s : ℝ) : Measurable (shiftBox e s) := box_map (fun q => ((q.1.1 + e.1, q.1.2.1 + e.2, q.1.2.2), ((offT e.1 q.2.1.1, offT e.2 q.2.1.2), q.2.2))) (fun _ => rfl) (box_parts.2.1.add_const s) box_parts.2.2.1 box_parts.2.2.2

def xE : Box ≃ᵐ Box := ⟨⟨xBox, xBox, xBox_inv, xBox_inv⟩, xBox_m, xBox_m⟩
def yE : Box ≃ᵐ Box := ⟨⟨yBox, yBox, yBox_inv, yBox_inv⟩, yBox_m, yBox_m⟩
def revE : Box ≃ᵐ Box := ⟨⟨rvB, rvB, rvB_inv, rvB_inv⟩, rvB_m, rvB_m⟩
def shiftE (e : ℤ × ℤ) (s : ℝ) : Box ≃ᵐ Box :=
  ⟨⟨shiftBox e s, shiftBox (-e) (-s), shiftBox_inv e s, fun Q => by
      simpa only [neg_neg] using shiftBox_inv (-e) (-s) Q⟩,
    shiftBox_m _ _, shiftBox_m _ _⟩

/-- The restriction used to define CbB. -/
def allowed (d J : ℕ) (Q : Box) : Prop :=
  Q.IsCube ∧ 1 ≤ Q.s ∧ 4 * Q.s ≤ d ∧ 4 * Q.s ≤ J ∧ 2 * Q.L1 ≤ d

lemma offR_dvd {o x : ℤ} {L : ℕ} (h : (b₀ : ℤ) ∣ x - o) (hL : b₀ ∣ L) :
    (b₀ : ℤ) ∣ 1 - x - L - offR o := by
  unfold offR
  norm_num [b₀] at *
  omega
lemma offT_dvd {o x : ℤ} (e : ℤ) (h : (b₀ : ℤ) ∣ x - o) :
    (b₀ : ℤ) ∣ x + e - offT e o := by
  unfold offT
  norm_num [b₀] at *
  omega

variable {d J : ℕ}
lemma allowed_x {Q : Box} (h : allowed d J Q) : allowed d J (xBox Q) :=
  ⟨⟨⟨offR_dvd h.1.1.1 h.1.1.2.2.1, h.1.1.2⟩, h.1.2⟩, h.2⟩
lemma allowed_y {Q : Box} (h : allowed d J Q) : allowed d J (yBox Q) :=
  ⟨⟨⟨h.1.1.1, offR_dvd h.1.1.2.1 h.1.1.2.2.2, h.1.1.2.2⟩, h.1.2⟩, h.2⟩
lemma allowed_shift {Q : Box} (e : ℤ × ℤ) (s : ℝ) (h : allowed d J Q) : allowed d J (shiftBox e s Q) :=
  ⟨⟨⟨offT_dvd _ h.1.1.1, offT_dvd _ h.1.1.2.1, h.1.1.2.2⟩, h.1.2⟩, h.2⟩

lemma lawT_nonpos (c : Cv8) (a : FHG.V3) {R : ℝ} (h : R ≤ 0) : lawT c a R = 0 := by
  rw [lawT_bs]
  have : bsM R = 0 := by
    rcases h.eq_or_lt with rfl | hlt
    · simp [bsM]
    · have he : {p : ℝ × FHG.V3 | R ≤ p.1 ∧ p.1 ≤ 2 * R ∧ p.2 ∈ FHG.cubeS (1/8) p.1} = ∅ := by
        ext p
        simp only [Set.mem_setOf_eq, Set.notMem_empty, iff_false]
        rintro ⟨h1,h2,_⟩
        linarith
      unfold bsM; rw [he]; simp
  rw [this, Measure.map_zero]

lemma lawT_same (c : Cv8) (a : FHG.V3) (R : ℝ) {f g : Box → Box}
    (hf : Measurable f) (hg : Measurable g)
    (same : ∀ u v, f (FHG.cand (phs c) a u v) = g (FHG.cand (phs c) a u v)) :
    (lawT c a R).map f = (lawT c a R).map g := by
  rw [lawT_bs, Measure.map_map hf (cand_meas _ _), Measure.map_map hg (cand_meas _ _)]
  exact congrArg (fun k => (bsM R).map k) (funext fun p => same p.1 p.2)

structure BoxSym where
  box : Box ≃ᵐ Box
  centre : FHG.V3 → FHG.V3
  convention : Cv8 ≃ Cv8
  ok : ∀ {d J Q}, allowed d J Q → allowed d J (box Q)
  ok_inv : ∀ {d J Q}, allowed d J Q → allowed d J (box.symm Q)
  law : ∀ c a R, (lawT c a R).map box = lawT (convention c) (centre a) R

def reflectX : BoxSym where
  box := xE
  centre a := (-a.1, a.2)
  convention := ⟨rc1, rc1, rc1_inv, rc1_inv⟩
  ok := allowed_x
  ok_inv := allowed_x
  law c a R := by
    refine (lawT_same c a R xBox_m rfB1_m ?_).trans (lawR_refl1 c a R)
    intro u v
    simp only [xBox, rfB1, FHG.cand, phs, offR_norm]

def reflectY : BoxSym where
  box := yE
  centre a := (a.1, -a.2.1, a.2.2)
  convention := ⟨rc2, rc2, rc2_inv, rc2_inv⟩
  ok := allowed_y
  ok_inv := allowed_y
  law c a R := by
    refine (lawT_same c a R yBox_m rfB2_m ?_).trans (lawR_refl2 c a R)
    intro u v
    simp only [yBox, rfB2, FHG.cand, phs, offR_norm]

def reverseT : BoxSym where
  box := revE
  centre a := (a.1, a.2.1, -a.2.2)
  convention := ⟨rcv, rcv, rcv_inv, rcv_inv⟩
  ok h := h
  ok_inv h := h
  law c a R := by
    rcases lt_or_ge 0 R with h | h
    · exact lawT_rev c a h
    · rw [lawT_nonpos c a h, Measure.map_zero, lawT_nonpos _ _ h]

lemma tc_inv (e : ℤ × ℤ) (c : Cv8) : tc' (-e) (tc' e c) = c := by
  obtain ⟨⟨u,v⟩, w⟩ := c
  simp only [tc', show (-e).1 = -e.1 from rfl, show (-e).2 = -e.2 from rfl, Prod.mk.injEq, and_true]
  constructor <;> apply fo_fo <;> rw [fo_v] <;> omega

def translate (e : ℤ × ℤ) (s : ℝ) : BoxSym where
  box := shiftE e s
  centre a := (a.1 + e.1, a.2.1 + e.2, a.2.2 + s)
  convention := ⟨tc' e, tc' (-e), tc_inv e, fun c => by simpa only [neg_neg] using tc_inv (-e) c⟩
  ok := allowed_shift e s
  ok_inv := allowed_shift (-e) (-s)
  law c a R := by
    refine (lawT_same c a R (shiftBox_m e s) (trB_m e s) ?_).trans (lawR_trans e s c a R)
    intro u v
    simp only [shiftBox, trB, FHG.cand, phs, offT_norm]

def BoxSym.onTorus (γ : BoxSym) (d J : ℕ) : CbB d J ≃ᵐ CbB d J :=
  ⟨⟨fun Q => ⟨γ.box Q, γ.ok Q.2⟩, fun Q => ⟨γ.box.symm Q, γ.ok_inv Q.2⟩,
    fun Q => Subtype.ext (γ.box.symm_apply_apply Q),
    fun Q => Subtype.ext (γ.box.apply_symm_apply Q)⟩,
  (γ.box.measurable.comp measurable_subtype_coe).subtype_mk,
  (γ.box.symm.measurable.comp measurable_subtype_coe).subtype_mk⟩

lemma BoxSym.valid_preimage (γ : BoxSym) (d J : ℕ) :
    γ.box ⁻¹' Set.range (Subtype.val : CbB d J → Box) = Set.range (Subtype.val : CbB d J → Box) := by
  rw [Subtype.range_coe_subtype]
  ext Q
  change allowed d J (γ.box Q) ↔ allowed d J Q
  exact ⟨fun h => by simpa only [MeasurableEquiv.symm_apply_apply] using γ.ok_inv h, γ.ok⟩

variable [NeZero d] [NeZero J]

/-- The law of the actual trial cube transforms by the indicated convention permutation.
    This includes sides for which the restricted law has mass strictly less than one. -/
theorem BoxSym.lawC (γ : BoxSym) (c : Cv8) (a : FHG.V3) (R : ℝ) :
    (lwC d J a R c).map (γ.onTorus d J) = lwC d J (γ.centre a) R (γ.convention c) := by
  have me : MeasurableEmbedding (Subtype.val : CbB d J → Box) := MeasurableEmbedding.subtype_coe cb_meas
  have h : ((lwC d J a R c).map (γ.onTorus d J)).map Subtype.val =
      (lwC d J (γ.centre a) R (γ.convention c)).map Subtype.val := by
    unfold lwC
    rw [me.map_comap, ← γ.law, Measure.restrict_map γ.box.measurable me.measurableSet_range,
      γ.valid_preimage, ← me.map_comap, Measure.map_map γ.box.measurable me.measurable,
      Measure.map_map me.measurable (γ.onTorus d J).measurable]
    rfl
  rw [← me.comap_map ((lwC d J a R c).map (γ.onTorus d J)), h, me.comap_map]

theorem BoxSym.lawC_sum (γ : BoxSym) (a : FHG.V3) (R : ℝ) :
    (∑ c : Cv8, lwC d J a R c).map (γ.onTorus d J) =
      ∑ c : Cv8, lwC d J (γ.centre a) R c := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (γ.onTorus d J).measurable hs, sum_ap, sum_ap,
    ← Equiv.sum_comp γ.convention (fun c => lwC d J (γ.centre a) R c s)]
  exact Finset.sum_congr rfl fun c _ => by
    rw [← Measure.map_apply (γ.onTorus d J).measurable hs, γ.lawC]

theorem BoxSym.law_pmC (γ : BoxSym) (P : Params) (hor : Bool) (c : Cv8) (a : FHG.V3) (R : ℝ) :
    ((pmC d J P hor).law c a R).map (γ.onTorus d J) =
      (pmC d J P hor).law (γ.convention c) (γ.centre a) R := γ.lawC c a R

/-- Trial laws are finite for every real radius. -/
theorem lawC_fin (a : FHG.V3) (R : ℝ) (c : Cv8) : IsFiniteMeasure (lwC d J a R c) := by
  have me : MeasurableEmbedding (Subtype.val : CbB d J → Box) := MeasurableEmbedding.subtype_coe cb_meas
  constructor
  unfold lwC
  rw [Measure.comap_apply _ me.injective (fun _ h => me.measurableSet_image.mpr h) _ MeasurableSet.univ]
  refine lt_of_le_of_lt (measure_mono (Set.subset_univ _)) ?_
  rcases lt_or_ge 0 R with h | h
  · rw [lawT_prob c a h]; exact ENNReal.one_lt_top
  · rw [lawT_nonpos c a h]; simp

end FH.SY
#print axioms FH.SY.BoxSym.law_pmC
#print axioms FH.SY.BoxSym.lawC_sum
#print axioms FH.SY.lawC_fin
