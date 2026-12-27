/-
FH.S8_Markers. Exterior marks absent from a connected support
strictly inside the box. The remaining terms cost at most twice the
mass meeting the boundary cells.
-/
import FH.S8_Even
import FH.U_FStmt
import FH.DR_NeedD
noncomputable section
namespace FH.S8
open FH FH.HX.Sh FH.HX.Cu FH.BR

def state (P : Params) (Φ : MPot) : State := ⟨P,fun X h => Φ X h [],0,0,0⟩
def erase : ExtM → Ext
  | .open_ => .open_
  | .cond h _ => .cond h

variable {Q : Box} {P : Params} {Φ : MPot} {lam : Record} {e : ExtM} {M s : ℝ}

theorem erase_ok (h : FH.U.ExtOk e Q lam) : (erase e).ok Q lam := by
  cases e
  · trivial
  · exact ⟨h.1,h.2.1⟩

theorem regular (hp : FH.U.PotOkM P.ε₀ Φ) (hm : |P.μ| ≤ M) : Regular (state P Φ) M :=
  ⟨DR.potOk_of_M hp.toPotOkM, fun X w => hp.meas X w [],
    ⟨fun h => hp.empty h [],fun X hx v => hp.conn X hx v []⟩,hp.small,hm⟩

open Classical in
theorem unchanged (hp : FH.U.PotOkM P.ε₀ Φ) {m : Marks}
    (he : ∀ p ∈ m, ¬ (p.1 ∈ Q.sites ∧ Q.t0 ≤ p.2 ∧ p.2 ≤ Q.t1))
    (v : History) {X : Finset Cell} (h : Q.meets X) (hx : ¬ ∃ z ∈ bdC Q, z ∈ X) :
    Φ X v [] = Φ X v m := by
  by_cases k : FH.B.Conn X
  swap
  · rw [hp.conn X k,hp.conn X k]
  have hb : ∀ z ∈ X, z ∉ bdC Q := fun z hz h' => hx ⟨z,h',hz⟩
  obtain ⟨z,hz,cm⟩ := cm_iff h
  have st := cm_str (cm_all k hb hz cm) hb
  apply hp.reads _ _ _ _ _ (fun _ _ => ⟨fun _ _ => rfl,rfl⟩)
  rw [List.filter_nil,eq_comm]
  refine List.filter_eq_nil_iff.mpr fun p h' => ?_
  simp only [decide_eq_true_eq]
  intro i
  obtain ⟨a,b⟩ := st _ i
  have t := b p.2 ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
  exact he p h' ⟨a,t.1.le,t.2.le⟩

theorem markers (hp : FH.U.PotOkM P.ε₀ Φ) (he : FH.U.ExtOk e Q lam)
    (size : Sized s Q) (v : History) :
    |PhiOn (state P Φ).Φ Q (erase e) v - PhiOnM Φ Q e [] v| ≤ 144*s^2 := by
  classical
  cases e with
  | open_ => rw [show PhiOn (state P Φ).Φ Q (erase ExtM.open_) v = PhiOnM Φ Q .open_ [] v from rfl,sub_self,abs_zero];positivity
  | cond h m =>
    obtain ⟨β,b1,b2⟩ := hp.norm
    let v' := merge h v
    have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X v' [])
    obtain ⟨t1,t2⟩ := supp_sum b0 b2 (bdC Q)
    let g := fun (l : Marks) (X : Finset Cell) => if Q.meets X then Φ X v' l else 0
    have sm : ∀ l, Summable (g l) := by
      intro l
      refine Summable.of_norm_bounded (supp_sum b0 b2 (cellsOf Q)).1 ?_
      intro X
      simp only [g,Real.norm_eq_abs]
      split
      · rename_i hh
        rw [if_pos (meets_cell hh)]
        exact b1 _ _ _
      · rw [abs_zero];split;exacts [b0 _,le_rfl]
    let f := fun X => g [] X - g m X
    have point : ∀ X, ‖f X‖ ≤ 2 * (if ∃ z ∈ bdC Q, z ∈ X then β X else 0) := by
      intro X
      unfold f g
      rw [Real.norm_eq_abs]
      by_cases k : Q.meets X
      · rw [if_pos k,if_pos k]
        split
        · exact (abs_sub _ _).trans (by linarith [b1 X v' [],b1 X v' m])
        · rename_i n
          rw [unchanged hp he.2.2 v' k n,sub_self,abs_zero,mul_zero]
      · rw [if_neg k,if_neg k,sub_self,abs_zero];split <;> linarith [b0 X]
    have smf := t1.mul_left 2
    have sf : Summable fun X => ‖f X‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) point smf
    simp only [PhiOnM,List.append_nil]
    change |∑' X,g [] X - ∑' X,g m X| ≤ _
    rw [← (sm []).tsum_sub (sm m),← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm sf).trans ((sf.tsum_le_tsum point smf).trans ?_)
    rw [tsum_mul_left]
    have k := t2.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _) hp.small).trans size.border)
    linarith

#print axioms markers
end FH.S8
