/-
FH.Sc7_Item. G.7 in its screened range. All three inequalities with the same microscopic price follow from the model and the positive field part of C.10.
-/
import FH.Sc7_Value
import FH.Sc7_Compare
import FH.Sc7_Stages
import FH.Tm7_Item
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.R5 FH.R6 FH.HI FH.PA FH.P FHGR.U.W FHGR.U.X
open FH.T (pull)

set_option maxHeartbeats 1800000 in
theorem item {T : Tl} {D : Local} (hD : D.Good) (b : SBas D) (cst : CstF)
    {rk₀ : FH.B.RankRule} (hT : T.Ok) (hr : FH.B.RankOk b₀ rk₀)
    (a : @C10T (item3 T) (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))) :
    @Scr7 (item3 T) (pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) := by
  letI := item3 T
  let M := modelP D (prefB D b cst)
  have pp : 0 < floorC M.τ := by
    unfold floorC
    exact add_pos (by norm_num) (cubic_pos (mul_pos (Real.exp_pos _) hD.τpos) _)
  refine ⟨floorC M.τ,pp,?_⟩
  intro F hf ht s₀ C₁₇ Cl
  have good : Itm T F := by have z := hf;unfold FHGR.U.Adm3 at z;exact z
  have big : 8192 ≤ (F.X.P₀.B:ℝ) := by
    have z := hT.cP
    norm_num [b₀] at z
    linarith [good.BcP]
  obtain ⟨tw,w⟩ := HX.Ex.prm_bd hD (prefB D b cst)
  obtain ⟨ts,k⟩ := norm_of_stages hf ht (c10y_of a) Cl C₁₇
  obtain ⟨B,p⟩ := eventually_atTop.mp ((value hf.ok big (S8.item hT good (by norm_num) one_pos) M).and
    (compare hf.ok (BP.often (valid hf.ok) big hr) M))
  obtain ⟨ds,r⟩ := past hf.ok B
  let tl : FHG.Thr := ⟨26,fun _ _ _ _ => 1,1,one_pos⟩
  refine ⟨floorC M.τ,pp,(tw.sup ts).sup tl,?_⟩
  intro Cy hy
  obtain ⟨dn,v⟩ := k Cy hy
  obtain ⟨dy,f⟩ := Tm7.large hf.ok hy
  refine ⟨max ds (max dn dy),?_⟩
  intro q hq CK μ m d g y j u hd h scr Q lam ext hc hs ha he
  simp only [max_le_iff] at hd
  obtain ⟨h1,h2,h3⟩ := f d hd.2.2
  obtain ⟨h0,hb,hm,hv⟩ := w F hf q hq.left.left d μ m h1 h.h_i h.h_sub
  have hu : 0 < u := hs ▸ hc.2.2.2 ▸ Q.hlen
  have g0 : 0 < g := (Real.exp_pos _).trans_le h.h_g11.1
  have g1 := h.h_g11.2.trans_lt h2
  have hY := h.h_y.trans h3
  have n := v q hq.left.right s₀ CK μ m d g y j u hd.2.1 h (fun X x l => R6.prefB_zero _ _ X x l)
  have z : ∀ x l, M.pref F q μ j y g ∅ x l = 0 := fun x l => R6.prefB_empty x l
  obtain ⟨lo,hi⟩ := p u (r d hd.1 g u h.h_g11 hu scr)
  have l := lo q μ m j y g ext Q lam hm hv h0 hb n z g0 g1 hY hc hs scr ha he
  have l' : BP.E (-(floorC M.τ * u^3)) * er g ^ (netCount Q lam).natAbs ≤
      FHGR.Zact M F q μ m j y g ext Q lam := by
    rw [← show F.X.P₀.τ = M.τ from ht]
    exact (mul_le_of_le_one_right' (pow_le_one₀ (zero_le _) (ENNReal.ofReal_le_one.mpr g1.le))).trans l
  refine ⟨?_,fun _ => l',l'⟩
  intro _ G Fl e t
  have df : 26 ≤ q.Df := hq.right.Df.1
  have a₁ : 26 ≤ q.Λ + 1 := by linarith [le_self_pow₀ hq.Df.2 (show (4:ℕ) ≠ 0 by decide),hq.Λ]
  have a₂ : 1 ≤ q.r₀ := (Real.one_le_exp (by positivity)).trans hq.r
  exact hi q μ m j y g ext Q lam G Fl e (by linarith) hv h0 hb n z g0 g1.le hY hc hs
    ha.1.1 ha.1.2.1 scr a₁ a₂ t l

#print axioms item
end FH.Sc7
