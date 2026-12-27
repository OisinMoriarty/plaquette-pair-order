/-
  Time measurability for the vertical current, and its exact reduction to centered occupation wherever the tilt is constant.
-/
import FH.SH_YVertSplit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

open FH.K in
theorem UnitField.symbolic (h : UnitField β) (P : Params) (Q : Box) (w : Word)
    {k : ℕ} (l : List (ST k)) :
    Measurable fun ts : Fin k → ℝ => vertical P β Q w (l.map (FH.K.evT ts)) := by
  have hm : Measurable fun p : (Fin k → ℝ) × ℝ =>
      totalWire P β Q.sites w (l.map (FH.K.evT p.1)) p.2 := by
    unfold totalWire wire
    refine Finset.measurable_sum _ fun x _ => ?_
    have hh : Measurable fun p : (Fin k → ℝ) × ℝ =>
        ((wordAt w (l.map (FH.K.evT p.1)) p.2 x).n : ℝ) :=
      ((word_dm (Z := (Fin k → ℝ) × ℝ) measurable_fst measurable_snd w (.const l)).comp
        fun v => ((v x).n:ℝ)).measb
    exact ((h.meas x 2).comp measurable_snd).mul (hh.sub_const _)
  simp only [vertical_set]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Set.Ioo Q.t0 Q.t1))).measurable

open FH.K in
theorem UnitField.vertical_meas (h : UnitField β) (P : Params) (Q : Box) (lam : Record)
    (G : Graph) (n : ℕ) (e : Fin n → FreeEvent) :
    Measurable fun ts : Fin n → ℝ => vertical P β Q lam.wlo (events lam Q G (lst ts e)) := by
  simp only [events_eq,allActs_eq]
  exact (sort_dm (T:=fun ts : Fin n → ℝ => ts) measurable_id (symA (lam.timed ++ nodes Q G) e)).meas
    (G:=fun l ts => vertical P β Q lam.wlo (l.map (FH.K.evT ts))) fun l =>
    h.symbolic P Q lam.wlo l

def EqualOn (β : Subfield) (Q : Box) (b : Vec) :=
  ∀ x ∈ Q.sites, ∀ t, Q.t0 < t → t < Q.t1 → β x t = b

theorem EqualOn.vert (h : EqualOn β Q b) (P : Params) (a : Word) (l : List Timed) :
    vertical P β Q a l = b 2 * (occupation Q a l - P.ν * Q.vol) := by
  have c : IntegrableOn (fun _ : ℝ => (Q.sites.card:ℝ) * P.ν) (Set.Ioo Q.t0 Q.t1) :=
    integrableOn_const (by simp)
  have e : ∫ _t in Set.Ioo Q.t0 Q.t1, (Q.sites.card:ℝ) * P.ν = P.ν * Q.vol := by
    rw [setIntegral_const,Real.volume_real_Ioo_of_le (by unfold Box.t1;linarith [Q.hlen])]
    rw [show Q.t1-Q.t0 = Q.len by unfold Box.t1;ring,FH.F4.card_sites,smul_eq_mul]
    unfold Box.vol
    ring
  rw [vertical_set,occ_set,← e,← integral_sub (cnt_int a l Q.sites Q.t0 Q.t1) c,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  unfold totalWire wire count
  push_cast
  rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [h x hx t ht.1 ht.2]

#print axioms UnitField.vertical_meas
#print axioms EqualOn.vert
end FH.QG.SH.MF
