/-
Torus occupation comes with the full slope term. The sorting step is accounted for at every site.
-/
import FH.CY_GRun
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

def trial (d J : ℕ) (w : PA.KT d) (Γ : FHG.Graph) (ts : Fin n → ℝ)
    (ev : Fin n → EvT d) : FHG.THist :=
  ⟨d,J,FHG.perW w,Γ,⟨n,ts,fun i => (ev i).1⟩⟩

theorem Reads.occupation (h : Reads ω L) (hd : 2 ≤ d) (k : Can J ω)
    (c : cls J ω) :
    (∫ t in (0:ℝ)..J, (count (tbox d 1).sites (wordAt (FHG.perW ω.1.2.1) L t) : ℝ)) =
    ocR J ω (fun _ _ => True) := by
  unfold ocR
  rw [← intervalIntegral.integral_finset_sum fun x _ => vl_int ω x (fun _ => True)
      (by simp) 0 J,
    intervalIntegral.integral_of_le (Nat.cast_nonneg J),intervalIntegral.integral_of_le
      (Nat.cast_nonneg J),integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  rw [count_res,PA.cn]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [if_pos trivial]
  exact congrArg (fun l : Letter => (l.n : ℝ)) (h.word hd k c x ht.1.le ht.2)

theorem occupation_match (hp : (prescribed Γ).Perm ((unB G).map toTimed))
    (hd : 2 ≤ d) (k : Can J (hc (unB G) w ev ts)) (c : cls J (hc (unB G) w ev ts)) :
    (trial d J w Γ ts ev).occ = ocR J (hc (unB G) w ev ts) (fun _ _ => True) :=
  (read_hc (w:=w) (ev:=ev) (ts:=ts) hp).chron.occupation (J:=J) hd k c

#print axioms occupation_match
end FH.CY.GT
