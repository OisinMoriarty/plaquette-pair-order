/-
FH.Tm7_Item. G.7 for every terminal side, for the actual prefix. This implication needs no additional field of Assertions8.
-/
import FH.Tm7_Transfer
import FH.R6_Pref
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
open FH.R6 FH.HI FH.PA FH.P

theorem item [FHGR.U.Item3] {D : Local} (hD : D.Good) (b : SBas D) (cst : CstF)
    {rk : FHG.RankRule} : FHGR.U.X.Term7 rk (modelP D (prefB D b cst)) := by
  intro F hf _ s₀ C₁₇ Cl
  obtain ⟨tw,w⟩ := HX.Ex.prm_bd hD (prefB D b cst)
  obtain ⟨ts,k⟩ := stages hf (modelP D (prefB D b cst)) C₁₇
  refine ⟨price F.X.C4 F.X.P₀.τ (3 + 7*F.σ),price_pos _ _ F.X.P₀.hτ,tw.sup ts,?_⟩
  intro Cy hy
  obtain ⟨d0,e⟩ := large hf.ok hy
  refine ⟨d0,?_⟩
  intro q hq CK μ m d g y j u hd h hu Q lam ext hc hs ha he
  obtain ⟨h1,h2,h3⟩ := e d hd
  obtain ⟨h0,hb,hm,hv⟩ := w F hf q hq.left d μ m h1 h.h_i h.h_sub
  have hz : 0 < u := hs ▸ hc.2.2.2 ▸ Q.hlen
  have n := k q hq.right μ u j y g hz hu (fun X x l => R6.prefB_zero _ _ X x l)
    (fun i hi z => (h.h_c17 i hi z).1)
  exact transfer h hf hq.Df.2 hu h0 hb (by linarith) hv (h.h_g11.2.trans_lt h2)
    (h.h_y.trans h3) n (fun x l => R6.prefB_empty x l) hc hs ha he

#print axioms item
end FH.Tm7
