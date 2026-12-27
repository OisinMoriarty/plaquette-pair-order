/-
FH.BP_Admission. Admission of the actual candidate from four elementary placement conditions. The rank order is supplied by R7 and no test of a regular side is required.
-/
import FH.BP_Counts
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

open Classical
variable {Q R : Box} {fl : FreeList} {G : Graph} {lam : Record} {rk : RankRule}
    {P : Params} {H : ℝ≥0∞} {rk₀ : FH.B.RankRule}

def sources (Q : Box) (fl : FreeList) := List.ofFn fl.2.1 ++ slots Q

def Clear (P : Params) (Q R : Box) (fl : FreeList) : Prop :=
  ∀ t ∈ sources Q fl, ∀ k ≤ 2^lastLevel P.B R.s,
    gap Q.s ≤ |t - tplane R (lastLevel P.B R.s) k|

theorem entry (Q : Box) (fl : FreeList) (i : Fin fl.1) : fl.2.1 i ∈ sources Q fl :=
  List.mem_append.mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem Clear.upper (h : Clear P Q R fl) (d : 0 < Q.s) : ∀ i, fl.2.1 i ≠ R.t1 := by
  intro i hit
  have a := h _ (entry Q fl i) _ le_rfl
  have eq (j : ℕ) : tplane R j (2^j) = R.t1 := by simp [tplane,Box.t1]
  rw [eq,hit,sub_self,abs_zero] at a
  exact (gap_pos d).not_ge a

theorem clock_sources (ok : Valid Q lam G fl)
    (m : ∀ t ∈ times rk R G, t ∈ slots Q) :
    ∀ t ∈ (recd rk Q lam G fl R).clock, t ∈ sources Q fl := by
  rw [clock_eq ok]
  intro t mt
  rcases List.mem_append.mp mt with a | a
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp a
    exact entry Q fl i
  exact List.mem_append.mpr (.inr (m _ a))

structure Suitable (P : Params) (Q R : Box) (G : Graph) (fl : FreeList) : Prop where
  ex : B.Excl R
  up : fresh R G
  clr : Clear P Q R fl
  few : burden Q R G fl ≤ R.s^(2+P.σ)

theorem admitted_of (hG : U.GraphOk Q G) (ok : Valid Q lam G fl) (wf : WellFormed Q lam)
    (nil : lam.added = []) (h : Room Q R) (hc : R.IsCube) (len : 2 ≤ R.s)
    (size : R.s ≤ Q.s) (hB : b₀ ≤ P.B) (hr : FH.B.RankOk b₀ rk₀)
    (s0 : 0 ≤ P.σ) (s1 : P.σ ≤ 1) (sc : Screened P H R.s)
    (q : qAp P R.s ≤ gap Q.s) (sd : gap Q.s ≤ sep R)
    (ts : StrictMono fl.2.1) (av : ∀ i, fl.2.1 i ∉ slots Q)
    (good : Suitable P Q R G fl) : Admitted P H R (recd (W.rkF rk₀) Q lam G fl R) := by
  let k := W.rkF rk₀
  let r := recd k Q lam G fl R
  have rr : RankOk k := W.rankOk_of hr
  have sm := narrow_of good.few s1 (by linarith)
  have l : 1 < R.len := by rw [hc.2.2.2];linarith
  have a := clean ok hG rr sm good.ex l
  have m := times_slots h hG rr good.ex l (by linarith) size sm
  have u : 0 < Q.s := by linarith
  have x := clock_sources ok m
  have par := parity_ok h.sub good.up (h.old wf nil) hG.toGraphOk ok (good.clr.upper u) k
  have z : r.caps.length ≤ Ms R.s := by
    rw [show r.caps = _ from only_caps ok k R,W.capsOf_len]
    exact sm
  have neq : H ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top sc
  have entryok : NotExcluded R r :=
    ⟨good.ex,fun t ht => ⟨(a _ ht).2.1.ne',(a _ ht).2.2.1.ne⟩⟩
  have ord : CapOrd P.B R r := R7.capOrd_candF ⟨Q,lam,G,fl,false⟩ hG
    (by decide) hB hr (by linarith) hc.1 good.ex l
  refine ⟨a,candRec_added ..,⟨entryok,z,par,fun t => (neq t).elim⟩,
    counts good.few s0 (by linarith) hc.1 a,
    ⟨⟨clock_unique rr sm ok ts av m,ord⟩,fun t ht j hj => q.trans (good.clr t (x _ ht) j hj)⟩,
    ?_,fun v => (v sc).elim⟩
  unfold test4
  rw [if_pos sc]
  simp only [tol₀,one_mul]
  refine (gap_total ok rr sm ts av m (Real.exp_pos _) q (q.trans sd)).trans ?_
  have k1 := good.few
  rw [burden_eq] at k1
  linarith only [k1,Nat.cast_nonneg (α:=ℝ) (countX R G),Nat.cast_nonneg (α:=ℝ) (marks R fl).length]

#print axioms admitted_of
end FH.BP
