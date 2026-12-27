/-
FH.Fp21_Detect. Pass from failed marked pressure to admissible witnesses.
-/
import FH.Fp21_Pave
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

/-- If a claimed density above p fails, it fails on a witness admissible for F.17(c). -/
theorem test (h : Reserve rk X Cs ps c b L) (hx : c.P.p ≤ t)
    (improve : ∀ W, Trial rk c W → W.b = b →
      upper (W.mass rk c fun _ => 1) (t*W.Q.vol)) :
    Cubes rk c b c.D t := by
  intro Q hc hs G hg Fl hf lam E hl he
  rw [fixed_mass rk c E Q (show plain lam from fun a ha => (hl a ha).1)]
  apply FH.K.up_iff.mp
  let V : Wit := ⟨Q,lam,E,G,Fl,b,fun _ => 1,0,false⟩
  change upper (Zw _ _ _ _ _ _ _ _ _ _ _ _) _
  have hm : V.mass rk c (fun _ => 1) =
      Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) := by
    simp [Wit.mass,V]
  rw [← hm]
  by_contra bad
  have ha : n3 b ≤ 1*c.a :=
    (h.tilt.trans (min_le_right _ _)).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_one_of_one_le_of_nonpos h.D (neg_nonpos.mpr h.δ))
      (amp_pos _ _ (zero_lt_one.trans_le h.D)).le)
  have k : FH.U.WitOk rk V c 1 := by
    refine ⟨⟨hc,hs⟩,ha,hg.graph,hg.price,hf,he,fun _ => le_rfl,hl,?_⟩
    simp only [V,Bool.false_eq_true,if_false,add_zero,sub_zero]
    exact le_trans (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_right hx (volume_nn Q)))
      (not_le.1 bad).le
  exact bad (improve V ⟨k,h.tilt,rfl,rfl,fun _ => rfl⟩ rfl)

theorem Fitted.down (h : Fitted rk Y a c) (ht : t ≤ a) : Fitted rk Y t c :=
  {h with prior := ⟨h.prior.old,h.prior.F,ht.trans h.prior.df⟩}

theorem Seat.volume (p : Seat Q R D) : R.vol ≤ Q.vol := by
  obtain ⟨M⟩ := p.division
  have h := Finset.single_le_sum (f:=fun i => (M.V i).vol)
    (fun i _ => volume_nn _) center_mem
  simp only [M.dv.vol,M.mid] at h
  exact h

theorem Seat.share (p : Seat Q R D) : Q.vol ≤ 65536*R.vol := by
  linarith only [p.mass,p.cap]

theorem Seat.floor (p : Seat Q R D) : D^3 ≤ 8*Q.vol := by
  obtain ⟨a,b,h⟩ := (RiskF.cube p.parent p.side (by linarith [p.large])).1
  have hv : (D/2)^3 ≤ Q.vol := by
    have d : 0 ≤ D/2 := by linarith [p.large]
    unfold Box.vol
    rw [pow_succ,sq]
    gcongr
  linarith

#print axioms test
#print axioms Seat.share
#print axioms Seat.floor
end FH.Fp21
