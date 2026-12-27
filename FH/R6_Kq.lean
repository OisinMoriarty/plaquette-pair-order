/-
FH.R6_Kq: measurability in the cube and the history: the class `Meas6` for `pmC` (`ms6C`: `mcellsC`, `KmeasC`, `mwiC`, `mextC`). No axioms, no `sorry`.
-/
import FH.R6_MG
import FH.R6_Cls
open MeasureTheory FH.C FH.PA FH.PB FH.PD
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- the data of a cube: the integers, the reals -/
def qi (Q : Box) : ℤ × ℤ × ℕ × ℕ := (Q.x1, Q.x2, Q.L1, Q.L2)
def qr (Q : Box) : ℝ × ℝ × ℝ := (Q.t0, Q.len, Q.s)
lemma qi_m : Measurable qi := measurable_fst.comp (comap_measurable _)
lemma qr_m : Measurable qr := (measurable_fst.comp measurable_snd).comp (comap_measurable _)
lemma cdf_m (p : ℝ) : Measurable (cdf p) := by
  have r : Measurable (fun x : ℝ => round x) := by
    have : (fun x : ℝ => round x) = fun x => ⌊x + 1/2⌋ := funext fun x => round_eq x
    rw [this]; exact flr_m.comp (measurable_id.add_const _)
  exact measurable_id.sub (measurable_const.mul ((measurable_of_countable (fun n : ℤ => (n:ℝ))).comp (r.comp (measurable_id.div_const p))))
theorem mcellsC (P : Params) (hor : Bool) (z : RC d J) : MeasurableSet {Q : (pmC d J P hor).Cb | z ∈ (pmC d J P hor).cells Q} := by
  classical
  have h : MeasurableSet {Q : Box | z ∈ cls' (d := d) (J := J) Q} := by
    have e : (fun Q : Box => z ∈ cls' (d := d) (J := J) Q) = fun Q => (fun (n : ℤ × ℤ × ℕ × ℕ) (r : ℝ × ℝ × ℝ) => |cdf d ((pos z).1 - (n.1 + ((n.2.2.1 : ℝ) - 1) / 2))| < n.2.2.1 / 2 + 1 / 2 ∧
        |cdf d ((pos z).2.1 - (n.2.1 + ((n.2.2.2 : ℝ) - 1) / 2))| < n.2.2.2 / 2 + 1 / 2 ∧ |cdf J ((pos z).2.2 - (r.1 + r.2.1 / 2))| < r.2.1 / 2 + 1 / 2) (qi Q) (qr Q) := by
      funext Q; unfold cls'; rw [Finset.mem_filter]; exact propext (and_iff_right (Finset.mem_univ _))
    refine measurableSet_setOf.2 ?_
    rw [e]
    refine pat (v := qi) (F := fun n Q => |cdf d ((pos z).1 - (n.1 + ((n.2.2.1 : ℝ) - 1) / 2))| < n.2.2.1 / 2 + 1 / 2 ∧ |cdf d ((pos z).2.1 - (n.2.1 + ((n.2.2.2 : ℝ) - 1) / 2))| < n.2.2.2 / 2 + 1 / 2 ∧ |cdf J ((pos z).2.2 - ((qr Q).1 + (qr Q).2.1 / 2))| < (qr Q).2.1 / 2 + 1 / 2) qi_m fun n => ?_
    refine measurable_const.and (measurable_const.and (measurableSet_setOf.1 (measurableSet_lt ?_ ?_)))
    · exact ((cdf_m J).comp (measurable_const.sub ((measurable_fst.comp qr_m).add (((measurable_fst.comp measurable_snd).comp qr_m).div_const 2)))).norm
    · exact (((measurable_fst.comp measurable_snd).comp qr_m).div_const 2).add_const _
  exact measurable_subtype_coe h
theorem KmeasC (P : Params) (hor : Bool) (Q : (pmC d J P hor).Cb) : Measurable (KiB Q : HB d J → ℕ) := by
  classical
  have h : Measurable fun ω : Hs d => (Finset.univ.filter fun i => isMv (ω.1.2.2 i) = true ∧ inA Q.1 J (ω.2 i, ω.1.2.2 i)).card := by
    refine hs_meas fun c => ?_
    simp only [Finset.card_filter]
    refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
    exact (MeasurableSet.const _).inter (((inT_meas Q.1).preimage (measurable_pi_apply i)).inter (MeasurableSet.const (∀ u ∈ uo (c.2.2 i), inS Q.1 u.1)))
  exact h.comp measurable_subtype_coe
/-! ## jointly in the cube and the history -/
lemma inS_q (p : (Pl d → Prop) → Prop) : MeasurableSet {Q : Box | p (inS Q)} := by
  let iS : ℤ × ℤ × ℕ × ℕ → Pl d → Prop := fun n x => |cdf d ((x.1 : ℕ) - (n.1 + ((n.2.2.1 : ℝ) - 1) / 2))| < n.2.2.1 / 2 ∧ |cdf d ((x.2 : ℕ) - (n.2.1 + ((n.2.2.2 : ℝ) - 1) / 2))| < n.2.2.2 / 2
  exact qi_m (show MeasurableSet {n | p (iS n)} from (Set.to_countable _).measurableSet)
lemma dep_q (z : RC d J) : MeasurableSet {Q : Box | 0 < dep Q z} := by
  have h0 : Measurable fun Q : Box => Q.t0 := measurable_fst.comp qr_m
  have h1 : Measurable fun Q : Box => Q.len := (measurable_fst.comp measurable_snd).comp qr_m
  let f1 : ℤ × ℤ × ℕ × ℕ → ℝ := fun n => (n.2.2.1 : ℝ) / 2 - |cdf d ((pos z).1 - (n.1 + ((n.2.2.1 : ℝ) - 1) / 2))|
  let f2 : ℤ × ℤ × ℕ × ℕ → ℝ := fun n => (n.2.2.2 : ℝ) / 2 - |cdf d ((pos z).2.1 - (n.2.1 + ((n.2.2.2 : ℝ) - 1) / 2))|
  let f3 : Box → ℝ := fun Q => Q.len / 2 - |cdf J ((pos z).2.2 - (Q.t0 + Q.len / 2))|
  have a1 : Measurable fun Q : Box => f1 (qi Q) := (measurable_of_countable f1).comp qi_m
  have a2 : Measurable fun Q : Box => f2 (qi Q) := (measurable_of_countable f2).comp qi_m
  have a3 : Measurable f3 := (h1.div_const 2).sub ((cdf_m J).comp (measurable_const.sub (h0.add (h1.div_const 2)))).norm
  have a4 : Measurable fun Q : Box => min (f1 (qi Q)) (min (f2 (qi Q)) (f3 Q)) - 1 / 2 := (a1.min (a2.min a3)).sub_const _
  have e : {Q : Box | 0 < dep Q z} = (fun Q : Box => min (f1 (qi Q)) (min (f2 (qi Q)) (f3 Q)) - 1 / 2) ⁻¹' Set.Ioi 0 := rfl
  rw [e]; exact a4 measurableSet_Ioi
lemma t0_m : Measurable fun Q : Box => Q.t0 := measurable_fst.comp qr_m
lemma len_m : Measurable fun Q : Box => Q.len := (measurable_fst.comp measurable_snd).comp qr_m
lemma inT_j {α : Type*} [MeasurableSpace α] {f : α → Box} {t : α → ℝ} (hf : Measurable f) (ht : Measurable t) : MeasurableSet {a | inT (f a) J (t a)} := by
  have h0 := t0_m.comp hf; have h1 := len_m.comp hf
  exact measurableSet_lt ((cdf_m J).comp (ht.sub (h0.add (h1.div_const 2)))).norm (h1.div_const 2)
lemma fract_m : Measurable (fun t : ℝ => Int.fract t) := by
  have : (fun t : ℝ => Int.fract t) = fun t => t - (⌊t⌋ : ℝ) := funext fun t => rfl
  rw [this]; exact measurable_id.sub ((measurable_of_countable (fun n : ℤ => (n:ℝ))).comp flr_m)
lemma md_m : Measurable (md J) := measurable_const.mul (fract_m.comp (measurable_id.div_const _))
lemma mdR_m : Measurable (mdR J) := by
  unfold mdR
  exact measurable_const.mul (measurable_const.sub (fract_m.comp (measurable_id.neg.div_const _)))
lemma vl_j (c : Nm d) (x : Pl d) {α : Type*} [MeasurableSpace α] {u : α → Fin c.1 → ℝ} {t : α → ℝ} (hu : Measurable u) (ht : Measurable t) (l : Letter) : MeasurableSet {a | vl (⟨c, u a⟩ : Hs d) x (t a) = l} := by
  refine set_fac (β := Fin c.1 → Bool) (v := fun a i => decide (u a i ≤ t a)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_le ((measurable_pi_apply i).comp hu) ht)) fun a a' e => ?_
  simp only [funext_iff, decide_eq_decide] at e
  unfold vl; simp only [e]
lemma vm_j (c : Nm d) (x : Pl d) {α : Type*} [MeasurableSpace α] {u : α → Fin c.1 → ℝ} {t : α → ℝ} (hu : Measurable u) (ht : Measurable t) (l : Letter) : MeasurableSet {a | vm (⟨c, u a⟩ : Hs d) x (t a) = l} := by
  refine set_fac (β := Fin c.1 → Bool) (v := fun a i => decide (u a i < t a)) (measurable_pi_lambda _ fun i => dec_m (measurableSet_lt ((measurable_pi_apply i).comp hu) ht)) fun a a' e => ?_
  simp only [funext_iff, decide_eq_decide] at e
  unfold vm; simp only [e]
lemma inA_j (c : Nm d) (i : Fin c.1) : MeasurableSet {p : (Fin c.1 → ℝ) × Box | inA p.2 J (p.1 i, c.2.2 i)} :=
  mand (inT_j measurable_snd ((measurable_pi_apply i).comp measurable_fst)) (measurable_snd (inS_q fun S => ∀ u ∈ uo (c.2.2 i), S u.1))
theorem ocR_j (c : Nm d) : Measurable fun p : (Fin c.1 → ℝ) × Box => ocR J (⟨c, p.1⟩ : Hs d) fun x t => inS p.2 x ∧ inT p.2 J t := by
  classical
  unfold ocR
  refine Finset.measurable_sum _ fun x _ => ?_
  have jm : Measurable fun p : ((Fin c.1 → ℝ) × Box) × ℝ => ((vl (⟨c, p.1.1⟩ : Hs d) x p.2).n : ℝ) :=
    (measurable_of_countable (fun l : Letter => (l.n : ℝ))).comp (let_m fun l => vl_j c x (measurable_fst.comp measurable_fst) measurable_snd l)
  have mS : MeasurableSet {p : ((Fin c.1 → ℝ) × Box) × ℝ | inS p.1.2 x ∧ inT p.1.2 J p.2} :=
    mand ((measurable_snd.comp measurable_fst) (inS_q fun S => S x)) (inT_j (measurable_snd.comp measurable_fst) measurable_snd)
  have jm' : Measurable fun p : ((Fin c.1 → ℝ) × Box) × ℝ => if inS p.1.2 x ∧ inT p.1.2 J p.2 then ((vl (⟨c, p.1.1⟩ : Hs d) x p.2).n : ℝ) else 0 := Measurable.ite mS jm measurable_const
  simp only [intervalIntegral.integral_of_le (Nat.cast_nonneg (α := ℝ) J)]
  refine mcg (jm'.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc (0:ℝ) J))).measurable fun p => ?_
  congr! 2; dsimp only; congr
set_option maxHeartbeats 1000000 in
theorem mwiC (P : Params) (hor : Bool) (y : C.Fld) : Measurable fun p : (pmC d J P hor).Cb × (pmC d J P hor).Hist => (pmC d J P hor).wi p.1 y p.2 := by
  classical
  have h : Measurable fun p : Hs d × Box => wiT p.2 P hor J y p.1 := by
    refine hs_prod fun c => ?_
    have a : Measurable fun Q : Box => ((Q.L1 : ℝ) * Q.L2) := (measurable_of_countable (fun n : ℤ × ℤ × ℕ × ℕ => ((n.2.2.1 : ℝ) * n.2.2.2))).comp qi_m
    have v : Measurable fun p : (Fin c.1 → ℝ) × Box => p.2.vol := (a.mul len_m).comp measurable_snd
    have m1 : Measurable fun p : (Fin c.1 → ℝ) × Box => ∏ i : Fin c.1, if inA p.2 J (p.1 i, c.2.2 i) then ta hor y (c.2.2 i) else 1 :=
      Finset.measurable_prod _ fun i _ => Measurable.ite (inA_j c i) measurable_const measurable_const
    have r : Measurable fun p : (Fin c.1 → ℝ) × Box => (ocR J (⟨c, p.1⟩ : Hs d) (fun x t => inS p.2 x ∧ inT p.2 J t) - P.ν * p.2.vol : ℝ) := (ocR_j c).sub (v.const_mul _)
    have m2 : Measurable fun p : (Fin c.1 → ℝ) × Box => Complex.exp (y 2 * ((ocR J (⟨c, p.1⟩ : Hs d) (fun x t => inS p.2 x ∧ inT p.2 J t) - P.ν * p.2.vol : ℝ) : ℂ)) := Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp r).const_mul _)
    refine mcg (Measurable.mul (M := ℂ) m1 m2) fun p => ?_
    unfold wiT; congr!
  have k : Measurable fun p : CbB d J × HB d J => (p.2.1, p.1.1) := (measurable_subtype_coe.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
  exact Measurable.comp (g := fun p : Hs d × Box => wiT p.2 P hor J y p.1) h k
lemma iS_j (c : Nm d) (x : Pl d) : MeasurableSet {p : (Fin c.1 → ℝ) × Box | inS (d := d) p.2 x} := measurable_snd (inS_q (d := d) fun S => S x)
open Classical in
lemma ex0 (c : Nm d) : Measurable fun p : (Fin c.1 → ℝ) × Box => fun x : Pl d => if inS p.2 x then vl (⟨c, p.1⟩ : Hs d) x (md J p.2.t0) else .e := by
  have t0' : Measurable fun p : (Fin c.1 → ℝ) × Box => md J p.2.t0 := md_m.comp (t0_m.comp measurable_snd)
  exact measurable_pi_lambda _ fun x => Measurable.ite (iS_j c x) (let_m fun l => vl_j c x measurable_fst t0' l) measurable_const
open Classical in
lemma ex1 (c : Nm d) : Measurable fun p : (Fin c.1 → ℝ) × Box => fun x : Pl d => if inS p.2 x then vm (⟨c, p.1⟩ : Hs d) x (mdR J p.2.t1) else .e := by
  have t1' : Measurable fun p : (Fin c.1 → ℝ) × Box => mdR J p.2.t1 := mdR_m.comp ((t0_m.add len_m).comp measurable_snd)
  exact measurable_pi_lambda _ fun x => Measurable.ite (iS_j c x) (let_m fun l => vm_j c x measurable_fst t1' l) measurable_const
open Classical in
lemma ex2 (c : Nm d) : Measurable fun p : (Fin c.1 → ℝ) × Box => mkH (fun x => if seam p.2 J x then .e else c.2.1 x) ((acs (⟨c, p.1⟩ : Hs d)).filter fun a => ¬ inA p.2 J a) := by
  have mv1 : Measurable fun (p : (Fin c.1 → ℝ) × Box) => (fun x : Pl d => decide (seam p.2 J x)) := measurable_pi_lambda _ fun x => dec_m (mand (iS_j c x) (inT_j (J := J) (t := fun _ => (0:ℝ)) measurable_snd measurable_const))
  have mv2 : Measurable fun (p : (Fin c.1 → ℝ) × Box) => (fun i : Fin c.1 => decide (¬ inA p.2 J (p.1 i, c.2.2 i))) := measurable_pi_lambda _ fun i => dec_m (mnot (inA_j c i))
  let F : (Pl d → Bool) × (Fin c.1 → Bool) → (Fin c.1 → ℝ) × Box → Hs d := fun q p => mkH (fun x => if q.1 x then .e else c.2.1 x) (((List.finRange c.1).filter fun i => q.2 i).map fun i => (p.1 i, c.2.2 i))
  have mF : ∀ q, Measurable (F q) := fun q => by
    let L := (List.finRange c.1).filter fun i => q.2 i
    have e : ∀ p : (Fin c.1 → ℝ) × Box, F q p = ⟨⟨L.length, (fun x => if q.1 x then .e else c.2.1 x), fun j => c.2.2 (L.get j)⟩, fun j => p.1 (L.get j)⟩ := fun p => by
      have : (L.map fun i => (p.1 i, c.2.2 i)) = List.ofFn fun j => (p.1 (L.get j), c.2.2 (L.get j)) := by
        conv_lhs => rw [← List.ofFn_get L]
        rw [List.map_ofFn]; rfl
      show mkH _ (L.map fun i => (p.1 i, c.2.2 i)) = _
      rw [this]; exact mkH_of _ _
    rw [funext e]
    exact (hs_mk (⟨L.length, (fun x => if q.1 x then .e else c.2.1 x), fun j => c.2.2 (L.get j)⟩ : Nm d)).comp (measurable_pi_lambda _ fun j => (measurable_pi_apply (L.get j)).comp measurable_fst)
  refine mcg (pat (mv1.prodMk mv2) mF) fun p => ?_
  show mkH _ (((List.finRange c.1).filter _).map _) = mkH _ ((List.ofFn fun i => (p.1 i, c.2.2 i)).filter _)
  rw [List.ofFn_eq_map, List.filter_map]
  simp only [decide_eq_true_eq]; rfl
open Classical in
lemma ex3 (c : Nm d) (G : Finset (MkB d J)) : Measurable fun p : (Fin c.1 → ℝ) × Box => G.filter fun z => ¬ 0 < dep p.2 z.cell := by
  have mv : Measurable fun (p : (Fin c.1 → ℝ) × Box) => ((fun z => decide (¬ 0 < dep p.2 z)) : RC d J → Bool) := measurable_pi_lambda _ fun z => dec_m (mnot (measurable_snd (dep_q (d := d) (J := J) z)))
  refine mcg (pat mv (F := fun q _ => G.filter fun z => q z.cell = true) fun q => measurable_const) fun p => ?_
  exact Finset.filter_congr fun z _ => by simp
theorem extC_j (G : Finset (MkB d J)) : Measurable fun p : Hs d × Box => extC (J := J) p.2 p.1 G :=
  hs_prod fun c => (ex0 c).prodMk ((ex1 c).prodMk ((ex2 c).prodMk (ex3 c G)))
set_option maxHeartbeats 2000000 in
theorem mextC (P : Params) (hor : Bool) (G : Finset (MkB d J)) : Measurable fun p : (pmC d J P hor).Cb × (pmC d J P hor).Hist => (pmC d J P hor).ext p.1 p.2 G := by
  have k : Measurable fun p : CbB d J × HB d J => (p.2.1, p.1.1) := (measurable_subtype_coe.comp measurable_snd).prodMk (measurable_subtype_coe.comp measurable_fst)
  have r : Measurable fun p : CbB d J × HB d J => extC (J := J) p.1.1 p.2.1 G := mcg ((extC_j G).comp k) fun p => rfl
  exact r
/-- **the class `Meas6`** -/
theorem ms6C (P : Params) (hor : Bool) (g : ℝ) : Meas6 (pmC d J P hor) KiB g := ⟨KmeasC P hor, mwiC P hor, mextC P hor, mcellsC P hor⟩
end FH.R6
#print axioms FH.R6.mcellsC
#print axioms FH.R6.KmeasC
#print axioms FH.R6.ms6C
