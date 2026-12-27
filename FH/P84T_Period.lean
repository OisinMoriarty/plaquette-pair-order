import FH.P84T_Wrap
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Wrap
open FH FH.P84A FH.HX.Cu FH.HX.Sh FH.QG.SH.MF Classical
open FH.RiskH.Bridge (liftClock rotateCut rotate_pi clock_iff)
variable {d J n : ℕ} {V : Box} {U : Multiset Ev → ℝ≥0∞}

def out (d J : ℕ) (V : Box) (t : ℝ) (e : FreeEvent) := ¬marked d J V t e

def tor (d J : ℕ) (V : Box) (U : Multiset Ev → ℝ≥0∞) (M : Multiset Ev) :=
  FH.HX.Sh.ind (∀ y ∈ M, ¬ out d J V y.1 y.2) * U M

def box (d J : ℕ) (V : Box) (U : Multiset Ev → ℝ≥0∞) (M : Multiset Ev) :=
  FH.HX.Sh.ind (∀ y ∈ M, inP V y.1 y.2) * U (M.map (reduceEv d J))

theorem tor_mm (d J : ℕ) (V : Box) (h : MM U) : MM (tor d J V U) :=
  h.indmul (p:=fun t e => ¬out d J V t e) fun e => (marked_meas d J V e).compl.compl

theorem box_mm (d J : ℕ) (V : Box) (h : MM U) : MM (box d J V U) := by
  refine MM.indmul (G:=fun M => U (M.map (reduceEv d J))) ?_ (inP_meas V)
  intro n f
  have eq (t : Fin n → ℝ) :
      (ms t f).map (reduceEv d J) = ms (reduceTime J ∘ t) (reduceFree d ∘ f) := by
    unfold ms
    rw [Multiset.map_map]; rfl
  simp only [eq]
  exact (h n _).comp (measurable_pi_lambda _ fun i => (reduce_meas J).comp (measurable_pi_apply i))

theorem mapped (p : Place d J V) (t : Fin n → ℝ) (e : Fin n → FreeEvent)
    (ht : t ∈ Cb 0 (J:ℝ) (Fin n)) (a : ∀ i, inP V (liftClock V J (t i)) (e i)) :
    ((ms t e).map (fun y => (liftClock V J y.1,y.2))).map (reduceEv d J) =
      ms t (perm d V ∘ e) := by
  unfold ms
  rw [Multiset.map_map,Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ => ?_
  exact Prod.ext (time_eq p (ht i)) (perm_eq p (a i)).symm

theorem pointwise (p : Place d J V) (U : Multiset Ev → ℝ≥0∞)
    (t : Fin n → ℝ) (e : Fin n → FreeEvent) (ht : t ∈ Cb 0 (J:ℝ) (Fin n)) :
    tor d J V U (ms t (perm d V ∘ e)) = rotateCut V J (box d J V U) (ms t e) := by
  letI : NeZero J := ⟨p.hJ.ne'⟩
  let Z := (ms t e).map (fun y => (liftClock V J y.1,y.2))
  have m : (∀ y ∈ ms t (perm d V ∘ e), ¬out d J V y.1 y.2) ↔
      ∀ i, inP V (liftClock V J (t i)) (e i) := by
    rw [ms_forall (p:=fun t e => ¬out d J V t e)]
    simp [out,marked]
  have l : (∀ y ∈ Z, inP V y.1 y.2) ↔ ∀ i, inP V (liftClock V J (t i)) (e i) := by
    have z : Z = ms (liftClock V J ∘ t) e := by unfold Z ms;rw [Multiset.map_map];rfl
    rw [z,ms_forall];rfl
  rw [tor,rotateCut]
  by_cases a : ∀ i, inP V (liftClock V J (t i)) (e i)
  · have k : ∀ y ∈ ms t e, PA.inT V J y.1 := (ms_forall (p:=fun s _ => PA.inT V J s)).mpr
      (fun i => (clock_iff p.short (ht i)).mpr (a i).2)
    rw [ind_t (m.mpr a),if_pos k,box,ind_t (l.mpr a),mapped p t e ht a]
  rw [ind_f (mt m.mp a),zero_mul]
  split
  · rw [box,ind_f (mt l.mp a),zero_mul]
  rfl

theorem rotate (p : Place d J V) (h : MM U) :
    FH.HX.Sh.J 0 J (tor d J V U) = FH.HX.Sh.J V.t0 V.t1 (box d J V U) := by
  letI : NeZero J := ⟨p.hJ.ne'⟩
  refine tsum_congr fun n => ?_
  have ef : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (ENNReal.mul_right_inj ef (ENNReal.natCast_ne_top _)).mp
  rw [← ord _ (tor_mm d J V h),← ord _ (box_mm d J V h)]
  let f : (Fin n → FreeEvent) ≃ (Fin n → FreeEvent) := Equiv.arrowCongr (Equiv.refl _) (perm d V)
  rw [← f.tsum_eq]
  refine tsum_congr fun e => ?_
  rw [← rotate_pi p.short (box_mm d J V h) e]
  exact setLIntegral_congr_fun (Cb_meas _ _ _) fun t ht => pointwise p U t e ht

#print axioms tor_mm
#print axioms box_mm
#print axioms mapped
#print axioms pointwise
#print axioms rotate
end P84T.Wrap
