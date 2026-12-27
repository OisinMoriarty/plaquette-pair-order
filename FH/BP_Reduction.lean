/-
FH.BP_Reduction. B.13 at the exact interface used in Part F, reduced to its deterministic admission assertion. The denominator and all probability and weight estimates are discharged.
-/
import FH.BP_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {rk : RankRule} {X : Fixd}

def Valid (Q : Box) (lam : Record) (G : Graph) (fl : FreeList) : Prop :=
  (∀ i, (fl.2.2 i).ok Q.sites) ∧
    ∃ v, run (allActs (presG Q lam G) fl.2.1 fl.2.2) lam.wlo = some v

def Cheap (Q : Box) (G : Graph) (C : ℝ) (fl : FreeList) : Prop :=
  fl.2.1 ∈ simplex Q fl.1 ∧ (∀ i, fl.2.1 i ∉ slots Q) ∧
    nFull Q G + bill (gap Q.s) Q.t0 (slots Q) fl.2.1 ≤ C*Q.s^3

/-- The remaining deterministic placement assertion, with all clocks constructed
from the actual graph and the actual free path. -/
def Often (rk : RankRule) (X : Fixd) : Prop :=
  ∀ C > 0, ∀ᶠ D : ℝ in atTop,
  ∀ (P : Params) (H : ℝ≥0∞) (Q : Box) (G : Graph) (lam : Record) (e : Flag) (fl : FreeList),
    SameP X.P₀ P → Q.IsCube → Q.s = D → Q.s/ratio P ≤ e.r → Screened P H e.r →
    WellFormed Q lam → lam.added = [] → U.GraphOk Q G → ∑' ph, e.law ph = 1 →
    Q.deep e.x (1.3*e.r+17) → Valid Q lam G fl → Cheap Q G C fl →
    1/2 ≤ e.padm rk P H ⟨Q,lam,G,fl,false⟩

theorem numerator (hX : FixOk X) (ho : Often rk X) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ D : ℝ in atTop, ∀ P : Params, SameP X.P₀ P → Window X.Cst P →
      ∀ (Q : Box) (H : ℝ≥0∞) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (lam : Record)
        (ext : ExtM) (G : Graph) (Fl : List Flag) (Λ r₀ : ℝ) (e : Flag),
      U.PotOkM P.ε₀ Φ → Q.IsCube → Q.s = D → Q.s/ratio P ≤ e.r → Screened P H e.r →
      0 ≤ g → g ≤ 1 → n3 b ≤ 1 → WellFormed Q lam → lam.added = [] → U.GraphOk Q G →
      26 ≤ Λ → 1 ≤ r₀ → (∀ i, Λ - Q.s ^ (-P.δ) ≤ (G.edge i).charge) →
      FlagsOk P r₀ Q.s Q Fl → ∑' ph, e.law ph = 1 → Q.deep e.x (1.3*e.r+17) →
      Zw rk P g b Φ ext Q lam G H Fl (fun fl => e.prob rk P H ⟨Q,lam,G,fl,false⟩) ≤
        E (-(C*Q.s^3)) := by
  let A := C + overhead X.P₀.τ X.Cst
  have a : 0 < A := add_pos hC (overhead_pos X.P₀.hτ _)
  filter_upwards [ho A a,trial_ev hX A,eventually_ge_atTop 256,
    eventually_ge_atTop (1202*speed X.P₀.τ)] with D hAvg hT d0 d1 P p hw Q H g b Φ lam ext G Fl Λ r₀ e
     hp hc hd hr scr g0 g1 hb wf nil gr hΛ r1 ch hf law deep
  subst D
  have light : Light P Q g b Φ ext lam G (gap Q.s) (A*Q.s^3) (slots Q)
      (fun fl => e.prob rk P H ⟨Q,lam,G,fl,false⟩) := by
    intro n ts ev s av ne cheap
    obtain ⟨ok,⟨v,r,_⟩,_⟩ := FH.Fin.weight_ne ne
    apply hT P H e p hr
    exact hAvg P H Q G lam e ⟨n,ts,ev⟩ p hc rfl hr scr wf nil gr law deep
      ⟨ok,v,r⟩ ⟨s,av,cheap⟩
  have d2 : 2 ≤ Q.s := by linarith
  have sp := speed_pos P.hτ
  have k := weighted hw g0 g1 hb hp (gap_pos (by linarith : 0 < Q.s))
    (show 0 < speed P.τ*Q.s^2 by positivity)
    (slot_small hc d2 P.hτ (by rw [p.1]; exact d1)) (damping hc d0 hb P)
    gr.toGraphOk hΛ (delta hX p (by linarith)) ch r1 hf (sized hc d0).lo
    (fun _ => prob_le_oneF _ _ _ _ _) light rk H
  refine k.trans (E_le ?_)
  unfold A
  rw [← p.1]
  linarith only [over hc d0 P X.Cst]

theorem b13_of (hX : FixOk X) (ho : Often rk X) (floor : Floor rk X) : FH.U.X.B13F rk X := by
  obtain ⟨C,hC,d,low⟩ := floor
  obtain ⟨d',high⟩ := eventually_atTop.1 (numerator hX ho (show 0 < C+1 by linarith))
  refine ⟨26,max 1 (max d d'),?_⟩
  intro P p ε0 ε1 μ ν Q H Ha b Φ lam ext G Fl Λ r₀ e hp hc hd nh hr scr hact hb adm perm he gr base hΛ r1 ch hf law deep
  simp only [max_le_iff] at hd
  have hw : Window X.Cst P := ⟨ε0,ε1,μ,ν⟩
  have r : 0 < e.r := by
    have pr : 0 < ratio P := by rw [ratio_same p]; exact ratio_pos hX
    exact lt_of_lt_of_le (div_pos (by linarith : 0 < Q.s) pr) hr
  have sc := screen_up hX p r (by linarith [side_le hc r deep] : e.r ≤ Q.s) scr
  have h1 := low P p hw Q H Ha b Φ lam ext G hp hc hd.2.1 nh sc hact.2 hb adm perm he gr.toGraphOk base
  obtain ⟨g0,g1⟩ := gOf_nn Ha
  have h2 := high _ hd.2.2 P p hw Q H (gOf Ha) b Φ lam ext G Fl Λ r₀ e hp hc rfl hr scr
    g0 g1 hb adm.1 adm.2.1 gr hΛ r1 ch hf law deep
  refine h2.trans (le_trans ?_ (mul_le_mul_left' h1 (E _)))
  rw [← E_add]
  exact E_le (by linarith only [target_price hX p hd.1 H])

#print axioms numerator
#print axioms b13_of
end FH.BP
