/-
FH.R6_PmC: **the path model `pmC`** = `FH.PB.pmB` with a corrected exterior record, kernel and admission. Changes:
(1) the word at `t_+` is read at the representative of `t_+` in `(0,J]` (`mdR`), as the left limit there. `pmB` uses the representative in `[0,J)`: for `t_+ = J` this is the word at time 0, which the interior does not change, so the kernel did not
    carry "the word at t_- to the word at t_+" (Lemma C.1), and (C2) was false (FH.S5_Face);
(2) "the record belongs to a history" is replaced by explicit conditions on the record (`Rok`), which are measurable and hold for every record of a history (`Rok_ext`).
Histories, marks, `μ_G`, densities, cells, balls, cubes and trial laws are those of `pmB` (`rfl`), so everything that reads only them carries over (`bgeoC`, `balgC`, `splitC`, `gxC`, `zrepC`). No axioms, no `sorry`.
-/
import FH.R5_PM
import FH.PB_Out
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.all false
noncomputable section
namespace FH.R6
open FHG (er)
/-- a path model with another exterior record, kernel, admission -/
def _root_.FH.C.PM.re (M : PM) (ext : M.Cb → M.Hist → ML M → M.Ext) (ker : ℝ → M.Cb → ML M → M.Ext → Measure M.Hist) (adm : ℝ → M.Cb → M.Ext → Prop) : PM := { M with ext := ext, ker := ker, adm := adm }
section re
variable {M : PM} (ext : M.Cb → M.Hist → ML M → M.Ext) (ker : ℝ → M.Cb → ML M → M.Ext → Measure M.Hist) (adm : ℝ → M.Cb → M.Ext → Prop) {g : ℝ}
/-- a label, a family of `M` read in the new model: the same data (`nT`, cubes, conventions, histories and marks are the same) -/
def labR (L : Label M g) : Label (M.re ext ker adm) g where
  S := L.S
  m := L.m
  Θ₀ := L.Θ₀
  tM := L.tM
  π₀ := L.π₀
  marks := L.marks
  nF := L.nF
  fF := L.fF
  x := L.x
  r := L.r
  f := L.f
  A := L.A
def famR (F : Fam M g) : Fam (M.re ext ker adm) g := ⟨F.ι, fun a => labR ext ker adm (F.lab a)⟩
theorem zrep_re (F : Fam M g) (y : C.Fld) : Zrep (Pot.zero (M.re ext ker adm)) (famR ext ker adm F) y = Zrep (Pot.zero M) F y := rfl
end re
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- the representative of `t` in `(0,J]` -/
def mdR (J : ℕ) (t : ℝ) : ℝ := J * (1 - Int.fract (-t / J))
lemma mdR_pos (t : ℝ) : 0 < mdR J t ∧ mdR J t ≤ J := by
  have h : (0:ℝ) < J := dpos
  have := Int.fract_nonneg (-t / J); have := Int.fract_lt_one (-t / J)
  unfold mdR; constructor
  · exact mul_pos h (by linarith)
  · nlinarith
lemma mdR_ex (t : ℝ) : ∃ k : ℤ, mdR J t = t + J * k := by
  have h : (J:ℝ) ≠ 0 := dpos.ne'
  refine ⟨1 + ⌊-t / J⌋, ?_⟩
  unfold mdR Int.fract; push_cast; field_simp; ring
lemma md_ex (t : ℝ) : ∃ k : ℤ, md J t = t + J * k := by
  have h : (J:ℝ) ≠ 0 := dpos.ne'
  refine ⟨-⌊t / J⌋, ?_⟩
  unfold md Int.fract; push_cast; field_simp; ring
lemma md_pos (t : ℝ) : 0 ≤ md J t ∧ md J t < J := by
  have h : (0:ℝ) < J := dpos
  have := Int.fract_nonneg (t / J); have := Int.fract_lt_one (t / J)
  unfold md; constructor
  · positivity
  · nlinarith
lemma mdR_J : mdR J (J:ℝ) = J := by
  have h : (J:ℝ) ≠ 0 := dpos.ne'
  unfold mdR; rw [neg_div, div_self h, show (-1:ℝ) = ((-1:ℤ):ℝ) by norm_num, Int.fract_intCast]; ring
/-- away from the seam nothing changes -/
lemma mdR_eq {t : ℝ} (h : md J t ≠ 0) : mdR J t = md J t := by
  have hJ : (J:ℝ) ≠ 0 := dpos.ne'
  have h0 : Int.fract (t / J) ≠ 0 := fun h' => h (by unfold md; rw [h', mul_zero])
  unfold mdR md; rw [neg_div, Int.fract_neg h0]; ring

open Classical in
/-- exterior record -/
def extC (Q : Box) (ω : Hs d) (G : Finset (MkB d J)) : ExB d J :=
  (fun x => if inS Q x then vl ω x (md J Q.t0) else .e, fun x => if inS Q x then vm ω x (mdR J Q.t1) else .e,
   mkH (fun x => if seam Q J x then .e else ω.1.2.1 x) ((acs ω).filter fun a => ¬ inA Q J a), G.filter fun z => ¬ 0 < dep Q z.cell)
/-- the record is one of a canonical history: canonical list of exterior actions, no letters where nothing is recorded, no markers inside -/
structure Rok (Q : Box) (e : ExB d J) : Prop where
  can : Can J e.2.2.1
  out : ∀ a ∈ acs e.2.2.1, ¬ inA Q J a
  sm : ∀ x, seam Q J x → e.2.2.1.1.2.1 x = .e
  w0 : ∀ x, ¬ inS Q x → e.1 x = .e ∧ e.2.1 x = .e
  mks : ∀ z ∈ e.2.2.2, ¬ 0 < dep Q z.cell
/-- the constraints on the interior path: consistent inside, from the word at `t_-` to the word at `t_+`, closed at the seam -/
def Kin (Q : Box) (J : ℕ) (w0 w1 : Pl d → Letter) (ω : Hs d) : Prop :=
  Cons ω (fun x t => inS Q x ∧ inT Q J t) ∧ (∀ x, inS Q x → vl ω x (md J Q.t0) = w0 x ∧ vm ω x (mdR J Q.t1) = w1 x) ∧ ∀ x, seam Q J x → vl ω x J = ω.1.2.1 x
variable (P : Params) (g : ℝ)
open Classical in
/-- interior weight -/
def Din (Q : Box) (J : ℕ) (ω : Hs d) : ℝ≥0∞ := er ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * Real.exp (P.τ * P.μ * ocR J ω fun x t => inS Q x ∧ inT Q J t))
/-- labels of the interior: a word on the seam sites, free events with all sites in the base -/
abbrev Lin (Q : Box) (J : ℕ) (d : ℕ) [NeZero d] := {c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) // (∀ x, ¬ seam Q J x → c.2.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (c.2.2 i) : Ac d), inS Q u.1}
open Classical in
/-- the glued history -/
def glu (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) (t : Fin c.1.1 → ℝ) : Hs d :=
  mkH (fun x => if seam Q J x then c.1.2.1 x else e.2.2.1.1.2.1 x) (skt (acs e.2.2.1 ++ (List.ofFn fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G))
open Classical in
/-- **`μ^Q_G(· | e)`** on glued histories -/
def kerC (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) : Measure (HB d J) := if Rok Q e then
  (((Measure.sum fun c : Lin Q J d => ((volume : Measure (Fin c.1.1 → ℝ)).restrict {t | t ∈ AR.Simp c.1.1 J ∧ ∀ i, inT Q J (t i)}).map (glu Q G e c)).restrict {ω | Kin Q J e.1 e.2.1 ω}).withDensity (Din P g Q J)).comap Subtype.val else 0
def adC (Q : Box) (e : ExB d J) : Prop := Rok Q e ∧ plB Q e ∧ Admitted P (FHG.Hof g) Q (rcB Q e)
variable (d J) in
/-- **the path model of Part C on the torus `d × d × J`** -/
def pmC (P : Params) (hor : Bool) : PM := (pmB d P hor J).re (fun Q ω => extC Q.1 ω.1) (fun g Q => kerC P g Q.1) fun g Q => adC P g Q.1

/-! ## what carries over -/
variable (hor : Bool)
theorem bgeoC : Bgeo (pmC d J P hor) := ⟨(bgeoB P hor).dist0, (bgeoB P hor).symm, (bgeoB P hor).tri, (bgeoB P hor).near, (bgeoB P hor).ball, (bgeoB P hor).mono⟩
theorem balgC : Balg (pmC d J P hor) := ⟨(balgB (d := d) (J := J) P hor).k0, (balgB (d := d) (J := J) P hor).kadd, (balgB (d := d) (J := J) P hor).w0, (balgB (d := d) (J := J) P hor).wi0, (balgB (d := d) (J := J) P hor).wreal, fun Q ω G h => by
  show plB Q.1 (extC (J := J) Q.1 ω.1 G)
  intro z hz _
  have hz' := Finset.mem_filter.1 hz
  rcases h z hz'.1 with h1 | h1
  · exact absurd (lt_trans (by norm_num) h1) hz'.2
  · exact h1⟩
theorem splitC (Q) (y : C.Fld) (ω) : (pmC d J P hor).w y ω = (pmC d J P hor).wi Q y ω * (pmC d J P hor).wo Q y ω := splitB P hor Q y ω
theorem gxC {Cv : ℝ} (hC : 108 ≤ Cv) : FH.R5.Gx (pmC d J P hor) Cv := ⟨(FH.R5.gxB P hor hC).cell_card, (FH.R5.gxB P hor hC).col⟩
theorem ball_cardC {Cv : ℝ} (hC : 256 ≤ Cv) (a : (pmC d J P hor).Pt) {ρ : ℝ} (h : 1 ≤ ρ) : (((pmC d J P hor).B a ρ).card : ℝ) ≤ Cv * ρ ^ 3 := pmB_ball_card d P hor J hC a h
def famC {P : Params} {hor : Bool} {g : ℝ} (F : Fam (pmB d P hor J) g) : Fam (pmC d J P hor) g := famR _ _ _ F
/-- **the sum (C5) at `U = 0`, in particular the vacuum trace, is the same** -/
theorem zrepC {P : Params} {hor : Bool} {g : ℝ} (F : Fam (pmB d P hor J) g) (y : C.Fld) : Zrep (Pot.zero (pmC d J P hor)) (famC F) y = Zrep (Pot.zero (pmB d P hor J)) F y := zrep_re _ _ _ F y
/-- every record of a history satisfies the conditions -/
lemma acs_mkH' (α : Pl d → Letter) (l : List (ℝ × Ac d)) : acs (mkH α l) = l := by unfold acs mkH; dsimp only; exact List.ofFn_get l
lemma can_of_sub {ω : Hs d} (h : Can J ω) (α : Pl d → Letter) {l : List (ℝ × Ac d)} (hl : l.Sublist (acs ω)) : Can J (mkH α l) := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.1 hl
  let c : Fin (acs ω).length ≃o Fin ω.1.1 := Fin.castOrderIso (by unfold acs; simp)
  have e : ∀ i, l.get i = (ω.2 (c (f i)), ω.1.2.2 (c (f i))) := fun i => by
    rw [hf i]; unfold acs; simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl
  have e1 : ∀ i, (mkH α l).2 i = ω.2 (c (f i)) := fun i => by show (l.get i).1 = _; rw [e]
  have e2 : ∀ i, (mkH α l).1.2.2 i = ω.1.2.2 (c (f i)) := fun i => by show (l.get i).2 = _; rw [e]
  refine ⟨fun i j hij => ?_, fun i => ?_, fun i => ?_, fun i j hij ht => ?_⟩
  · show key ((mkH α l).2 i, (mkH α l).1.2.2 i) < key ((mkH α l).2 j, (mkH α l).1.2.2 j)
    rw [e1, e2, e1, e2]; exact h.ord (c.strictMono (f.strictMono hij))
  · rw [e1]; exact h.tm _
  · rw [e2]; exact h.gd _
  · rw [e1, e1] at ht; rw [e2, e2]
    exact h.dj _ _ (fun h' => hij (f.injective (c.injective h'))) ht
theorem Rok_ext (Q : Box) (ω : HB d J) (G : Finset (MkB d J)) : Rok Q (extC Q ω.1 G) := by
  classical
  refine ⟨can_of_sub ω.2 _ List.filter_sublist, fun a ha => ?_, fun x hx => if_pos hx, fun x hx => ⟨if_neg hx, if_neg hx⟩, fun z hz => (Finset.mem_filter.1 hz).2⟩
  have : a ∈ (acs ω.1).filter fun a => ¬ inA Q J a := by
    have h := ha; unfold extC at h; dsimp only at h; rwa [acs_mkH'] at h
  exact of_decide_eq_true (List.mem_filter.1 this).2
end FH.R6
#print axioms FH.R6.bgeoC
#print axioms FH.R6.balgC
#print axioms FH.R6.gxC
#print axioms FH.R6.zrepC
#print axioms FH.R6.Rok_ext
