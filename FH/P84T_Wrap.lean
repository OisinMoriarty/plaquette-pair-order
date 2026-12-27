import FH.P84A_Circle
import FH.Proof_Arc
import FH.RF_Transfer
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Wrap
open FH FH.P84A FH.HX.Cu FH.HX.Sh FH.QG.SH.MF Classical
open FH.RiskH.Bridge (liftClock clock_mod clock_bounds clock_meas)
variable {d J : ℕ} {V : Box} {u t : ℝ} {e : FreeEvent}

def rename (p : Site → Site) : FreeEvent → FreeEvent
  | .pin x a b => .pin (p x) a b
  | .move x o a b c₁ r => .move (p x) o a b c₁ r

def names (p : Site ≃ Site) : FreeEvent ≃ FreeEvent where
  toFun := rename p
  invFun := rename p.symm
  left_inv e := by cases e <;> simp [rename]
  right_inv e := by cases e <;> simp [rename]

theorem sites (p : Place d J V) :
    Set.InjOn (FHG.redT d) (↑V.sites : Set Site) := by
  intro x hx y hy h
  have a := p.unit (u:=⟨x,.e,.e⟩) hx
  have b := p.unit (u:=⟨y,.e,.e⟩) hy
  simp only [alignUnit,reduceUnit,Unit1.mk.injEq,and_true] at a b
  exact a.symm.trans ((congrArg _ h).trans b)

theorem chart_eq (p : Place d J V) {x : Site} (hx : x ∈ V.sites) :
    chart d V.sites x = FHG.redT d x := by
  unfold chart
  rw [dif_pos (sites p)]
  exact (extend_sites _ _ (sites p)).choose_spec _ hx

def perm (d : ℕ) (V : Box) := names (chart d V.sites)

theorem perm_eq (p : Place d J V) (h : inP V t e) : perm d V e = reduceFree d e := by
  cases e with
  | pin x a b =>
    have m : x ∈ V.sites := h.1 ⟨x,a,b⟩ List.mem_cons_self
    simp [perm,names,rename,chart_eq p m,reduceFree]
  | move x o a b c₁ r =>
    have m : x ∈ V.sites := h.1 ⟨x,a,c₁⟩ List.mem_cons_self
    simp [perm,names,rename,chart_eq p m,reduceFree]

theorem time_eq (p : Place d J V) (h : t ∈ Set.Ioo 0 (J:ℝ)) :
    reduceTime J (liftClock V J t) = t := by
  letI : NeZero J := ⟨p.hJ.ne'⟩
  obtain ⟨k,u⟩ := clock_mod (J:=J) V t
  rw [u,mul_comm (J:ℝ),reduceTime_add p.hJ,reduceTime_id ⟨h.1.le,h.2⟩]

def marked (d J : ℕ) (V : Box) (t : ℝ) (e : FreeEvent) :=
  inP V (liftClock V J t) ((perm d V).symm e)

theorem marked_meas (d J : ℕ) (V : Box) (e : FreeEvent) : MeasurableSet {t | marked d J V t e} :=
  (clock_meas V J) (inP_meas V _)

theorem marked_iff (p : Place d J V) (h : t ∈ Set.Ioo 0 (J:ℝ)) :
    marked d J V t e ↔ InCut d J V t e := by
  letI : NeZero J := ⟨p.hJ.ne'⟩
  constructor
  · intro a
    refine ⟨(liftClock V J t,(perm d V).symm e),a,Prod.ext (time_eq p h) ?_⟩
    exact (perm_eq p a).symm.trans ((perm d V).apply_symm_apply e)
  rintro ⟨⟨v,f⟩,a,b⟩
  have u : liftClock V J t = v :=
    reduceTime_inj p.hJ (clock_bounds V h) ⟨a.2.1,a.2.2.le.trans p.sub.2.2⟩
      ((time_eq p h).trans (congrArg Prod.fst b).symm)
  have m : (perm d V).symm e = f :=
    (perm d V).symm_apply_eq.mpr ((congrArg Prod.snd b).symm.trans (perm_eq p a).symm)
  rw [marked,u,m]
  exact a

theorem reduce_meas (J : ℕ) : Measurable (reduceTime J) := by
  unfold reduceTime
  have f : Measurable (Int.floor : ℝ → ℤ) := Int.floor_mono.measurable
  have z : Measurable (fun x : ℤ => (x : ℝ)) := measurable_of_countable _
  exact measurable_id.sub ((z.comp (f.comp (measurable_id.div_const (J:ℝ)))).mul_const _)

#print axioms sites
#print axioms perm_eq
#print axioms time_eq
#print axioms marked_meas
#print axioms marked_iff
#print axioms reduce_meas
end P84T.Wrap
