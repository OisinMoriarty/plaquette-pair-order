/-
FH.BP_Planes. Union estimates for dyadic planes against event and cap clocks.
-/
import FH.BP_Faces
import FH.Fin_Tiles
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u C : ℝ} {Q : Box} {fl : FreeList} {G : Graph} {P : Params}

theorem max_planes (hB : 0 < P.B) (hu : (P.B:ℝ) ≤ u) :
    ((2^lastLevel P.B u+1:ℕ):ℝ) ≤ 2*u := by
  have h : (1:ℝ) ≤ P.B := by exact_mod_cast hB
  have k := (le_div_iff₀ (by positivity)).mp
    (h.trans (Fin.lastLevel_spec _ _ hB hu).1)
  push_cast
  linarith

theorem sources_size (hc : Q.IsCube) (h : 2 ≤ Q.s) (cp : Cheap Q G C fl) :
    ((sources Q fl).length:ℝ) ≤ (C+300)*Q.s^7 := by
  have a : (fl.1:ℝ) ≤ C*Q.s^3 := (bill_ge _ _ _ _).trans
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans cp.2.2)
  have hc' : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((Nat.cast_nonneg _).trans a) (by positivity)
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ Q.s by linarith)
    (show (3:ℕ) ≤ 7 by decide)) hc'
  rw [sources,List.length_append,List.length_ofFn,Nat.cast_add]
  linarith only [a,b,slots_size hc h]

theorem shifts_tplane (hu : 0 < u) (ph : Phase) (z : V3) (j k : ℕ) (v : V3) :
    tplane (cand ph z u v) j k = v.2.2 + (z.2.2-u/2+u*k/2^j) := by
  simp only [tplane,cand,if_pos hu];ring

theorem one_clock (hu : 0 < u) (ph : Phase) (z : V3) (j : ℕ) (t w : ℝ) (hw : 0 ≤ w) :
    Cover u ((↑(2^j+1:ℕ):ℝ)*(8*w/u))
      (fun v => ∀ k ≤ 2^j, w ≤ |t - tplane (cand ph z u v) j k|) := by
  let c (k : ℕ) := t-(z.2.2-u/2+u*k/2^j)
  have a := cover_all (Finset.range (2^j+1)) (t:=fun k v => w < |coord .t v-c k|)
    (fun k _ => outside hu hw .t (c k))
  rw [Finset.card_range] at a
  refine a.weaken ?_
  intro v _ hv k hk
  have e := hv k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  rw [shifts_tplane hu,abs_sub_comm,show v.2.2+(z.2.2-u/2+u*k/2^j)-t=v.2.2-c k by unfold c;ring]
  exact e.le

theorem clear_cost {D n j : ℝ} (h : 2 ≤ D) (hu : 0 < u)
    (wj : 0 ≤ j) (hj : j ≤ 2*u) (hn : n ≤ (C+300)*D^7)
    (hd : 128*(C+300) ≤ D) : n*(j*(8*gap D/u)) ≤ 1/8 := by
  have hg := gap_pos (show 0 < D by linarith)
  have s := mul_le_mul_of_nonneg_right hj (show 0 ≤ 8*gap D/u by positivity)
  have k : j*(8*gap D/u) ≤ 16*gap D :=
    s.trans_eq (by field_simp;ring)
  have t := pow_le_pow_right₀ (show 1 ≤ D by linarith) (show (1:ℕ) ≤ 5 by decide)
  rw [pow_one] at t
  rcases le_total n 0 with e | e
  · exact (mul_nonpos_of_nonpos_of_nonneg e (by positivity)).trans (by norm_num)
  refine (mul_le_mul hn k (by positivity) (e.trans hn)).trans ?_
  unfold gap
  field_simp
  linarith only [hd,t]

theorem clear_shift (hB : 0 < P.B) (hu : (P.B:ℝ) ≤ u)
    (hc : Q.IsCube) (h : 2 ≤ Q.s) (cp : Cheap Q G C fl) (hd : 128*(C+300) ≤ Q.s)
    (ph : Phase) (z : V3) :
    Cover u (1/8) (fun v => Clear P Q (cand ph z u v) fl) := by
  have up : 0 < u := (Nat.cast_pos.mpr hB).trans_le hu
  have hw := gap_pos (show 0 < Q.s by linarith)
  have r := Cover.list (sources Q fl) (t:=fun t v => ∀ k ≤ 2^lastLevel P.B u,
    gap Q.s ≤ |t - tplane (cand ph z u v) (lastLevel P.B u) k|)
    (show 0 ≤ (↑(2^lastLevel P.B u+1:ℕ):ℝ)*(8*gap Q.s/u) by positivity)
    (fun t _ => one_clock up ph z _ t _ hw.le)
  exact r.raise (clear_cost h up (by positivity) (max_planes hB hu) (sources_size hc h cp) hd)
#print axioms clear_shift

end FH.BP
