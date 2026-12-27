/-
  Stable hypotheses for recursive application of the marked grid cut.
-/
import FH.SH_PPanel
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

structure Paper (rk : RankRule) (c : Case) : Prop where
  hm : FH.U.MeasOk rk
  pot : FH.U.PotOkM c.P.ε₀ c.Φ
  hk : 1 ≤ c.P.K
  hr : 256 ≤ c.r₀
  hδ : 0 ≤ c.P.δ

structure Safe (c : Case) (G : Graph) (F : Tilt G) (Q : Box) (s : ℝ) : Prop where
  graph : FH.U.GraphOk Q G
  edge : ∀ e, Full Q G e → F.edge e ≤ (G.edge e).charge
  price : ∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge
  mv : ∀ y : Ev, Q.t0 < y.1 → y.1 < Q.t1 → y.2.ok Q.sites → F.mv y ≤ 1

theorem restrict_graph (hG : FH.U.GraphOk Q G) {B : Box}
    (h : B.sites ⊆ Q.sites ∧ Q.t0 ≤ B.t0 ∧ B.t1 ≤ Q.t1) : FH.U.GraphOk B G :=
  ⟨{ hG.toGraphOk with rule := fun _ hv => hG.rule _ (node_mono h hv) },
    hG.noiso,hG.base,hG.hist⟩

theorem restrict_ev {A B : Finset Site} {e : FreeEvent} (h : A ⊆ B) (he : e.ok A) : e.ok B := by
  cases e with
  | pin => exact ⟨h he.1,he.2⟩
  | move => exact ⟨h he.1,h he.2.1,he.2.2⟩

theorem Safe.child (h : Safe c G F Q s) {B : Box} {t : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (hδ : 0 ≤ c.P.δ) (hb : B.sites ⊆ Q.sites ∧ Q.t0 ≤ B.t0 ∧ B.t1 ≤ Q.t1) :
    Safe c G F B t := by
  refine ⟨restrict_graph h.graph hb,fun e he =>
    h.edge e ⟨node_mono hb he.1,node_mono hb he.2⟩,?_,
    fun y hl hu he => h.mv y (hb.2.1.trans_lt hl) (hu.trans_le hb.2.2) (restrict_ev hb.1 he)⟩
  intro e
  exact (sub_le_sub_left (Real.rpow_le_rpow_of_nonpos ht hs (neg_nonpos.mpr hδ)) _).trans (h.price e)

def Bound (rk : RankRule) (c : Case) (G : Graph) (F : Tilt G) (Q : Box) (s x : ℝ) : Prop :=
  Safe c G F Q s → ∀ Fl, FlagsOk c.P c.r₀ s Q Fl → ∀ lam E, Unrestr Q lam →
    FH.U.ExtOk E Q lam → mass Q (cash rk c E Q lam G Fl F) ≤ er (Real.exp x)

theorem Bound.mono {x y : ℝ} (h : Bound rk c G F Q s x) (hxy : x ≤ y) :
    Bound rk c G F Q s y := fun hg Fl hf lam E hw he =>
  (h hg Fl hf lam E hw he).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hxy))

theorem Panel.bound (p : Panel Q u) (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hu : 1 ≤ (u:ℝ)) (hs : (u:ℝ) ≤ s) {x : Ix → ℝ}
    (hx : ∀ i ∈ p.I, Bound rk c G F (p.B i) u (x i)) :
    Bound rk c G F Q s (toll c.P * (Q.vol/u) + ∑ i ∈ p.I, x i) := by
  intro hg Fl hf lam E hw he
  have hp : (0:ℝ) < u := zero_lt_one.trans_le hu
  have hr := packed_division p.dv hc.hk hp p.block hf hc.hr (hu.trans hs) hc.hδ
  have hsub : ∀ i ∈ p.I, ∀ r, Unrestr (p.B i) r →
      mass (p.B i) (cash rk c .open_ (p.B i) r G (saved c.P u p.B Fl i) F) ≤ er (Real.exp (x i)) :=
    fun i hi r hw => hx i hi (hg.child hp hs hc.hδ (p.dv.sub i hi)) _
      (saved_ok hf hs hp hc.hδ p.B i) r .open_ hw trivial
  refine (cut hc.hm p.dv hc.pot he hw hF hmF hg.edge hr hg.mv p.crosses
    (U:=fun i => er (Real.exp (x i))) hsub).trans ?_
  rw [← ex_sum,er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right (p.fee c hc.pot.small) _))

#print axioms Safe.child
#print axioms Panel.bound
end FH.QG.SH.MF
