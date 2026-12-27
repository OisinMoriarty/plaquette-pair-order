/-
FH.N8_Final. Lemma F.6 on the actual pressure model. The price drop
absorbs the deterministic net charge before applying Hölder.
-/
import FH.N8_Upper
import FH.N8_Price
import FH.N8_Models
import FH.X_F1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.N8
open FH FH.T FH.T.U
variable [FHGR.U.Item3] {D : FH.HI.Local} {F : FHG.Fix3} {Cs ps : ℝ}

set_option maxHeartbeats 650000 in
theorem f6 (rk : RankRule) (hD : D.Good) (pref) (hf : FHGR.U.Adm3 F)
    (ht : F.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : StdAt (FH.P.modelP D pref) Cs ps) : FH.U.X.F_6 rk (XF F Cs ps) := by
  have hX := XF_ok hf.ok hc hp
  obtain ⟨C,hC,hu⟩ := prior_upper rk hf.ok hc ps (pure_model hD pref hf ht st)
  obtain ⟨R,hR,hw⟩ := wall_cost hX
  have hA : 0 < F.X.Cadm := hf.ok.x.pos.2.2.2.2.2.1
  refine ⟨1, fun _ => ⟨C+F.X.Cadm+R, by positivity, fun c hs hr _ hlow => ?_⟩⟩
  filter_upwards [hs.old.top.eventually hu, hs.old.top.eventually_ge_atTop 1,
    hs.old.top.eventually_ge_atTop (F.X.P₀.B : ℝ)] with n up h1 hb Q lam ext b hq sd ha he hb10
  let w := c n
  have pr := hs.old.pri n
  have same : SameP F.X.P₀ w.P := pr.same
  obtain ⟨H,h,ph,lh,hf',th⟩ := low_price hf.ok same (hr n) (hs.old.rate n) h1
  obtain ⟨e,rfl⟩ : ∃ x, tX x = ext := ⟨_,tX_sX ext⟩
  have hd : 0 < w.P.δ := by rw [same_δ same]; exact FH.F8.del hf.ok
  have hi := up w rfl pr H h ph _ (boosted h1 hd hb10) Q lam e hq sd ha (extOk_iff.mpr he)
  have lo := hlow n Q lam (tX e) hq sd ha he
  unfold FH.Zo at lo ⊢
  rw [zoF_eq] at lo
  rw [zoF_eq,zoF_eq]
  have hnm : h.toReal * |(netCount Q lam : ℝ)| ≤ R * w.T := by
    have hB : (w.P.B : ℝ) ≤ Q.s := by rw [same.2.2.2.2.2.2.2.2.1, sd]; exact hb
    have z := hw w.P w.H Q lam same (by rw [sd];exact h1) hB hq (hs.old.pos n) ha.1
    rw [sd] at z
    exact (mul_le_mul_of_nonneg_right th (abs_nonneg _)).trans z
  have hm : w.Hact = ⊤ → netCount Q lam = 0 :=
    fun hh => ha.1.2.2.1.2.2.2 (top_unique (hh.symm.le.trans (hs.old.rate n).2))
  have h0 : 0 < w.D := zero_lt_one.trans_le h1
  have r := relief (u := w.D^(w.P.δ/2)) (x := b) (e := e) (by positivity)
    (FH.T.U.potOk_iff.mpr pr.c11).toPotOkM (fun a ha' => (ha.1.1 a ha').1) hm lh hf' hnm lo hi
  have eq : (w.P.p*Q.vol+C*w.T-(w.P.p*Q.vol-F.X.Cadm*w.T)+R*w.T)/w.D^(w.P.δ/2) =
      (C+F.X.Cadm+R)*w.D^(-w.P.δ/2)*w.T := by
    rw [neg_div, Real.rpow_neg h0.le]
    ring
  rw [← eq]
  exact r

#print axioms f6
end FH.N8
