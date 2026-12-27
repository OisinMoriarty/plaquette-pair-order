/-
H.8(a). Discharge the boundary premise with the physical pmC/glued
histories, including seams, marks and failed visits. Read any finite
family of time probes after taking the pointwise identity.
-/
import FH.C86Z_Readout
import FH.C86Z_Induction
import FH.C86B_Group

noncomputable section
namespace FH.C86Z.Physical
open Classical MeasureTheory FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C

variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
  (d J : ℕ) [NeZero d] [NeZero J] (κ : ℝ) {T : Type}

abbrev init := famC (F0B b ε P hor d J κ 0)

def profiles (r : Readout J T) : Profiles (init b ε P hor d J κ) T where
  extra p t := ∑ x : Pl d, r.read t (C86B.extra p x)
  proxy Q γ t := ∑ x : Pl d, r.read t (C86B.proxy Q.1 J γ.1 x)
  exterior Q e t := r.read t (C86B.exterior Q.1 e)

variable {b ε P hor d J κ}

theorem proxy_int (Q : Box) (γ : Hs d) (x : Pl d) :
    IntervalIntegrable (C86B.proxy Q J γ x) volume 0 J := by
  convert vl_int γ x (fun t => inS Q x ∧ inT Q J t) (reg_meas Q x) 0 J using 1
  funext t
  by_cases h : inS Q x ∧ inT Q J t <;> simp [C86B.proxy, h]

theorem extra_int (p : C86B.Piece b ε P hor d J κ) (x : Pl d) :
    IntervalIntegrable (C86B.extra p x) volume 0 J :=
  C86B.failed_integrable b ε hor (C86B.config p) x _ _

theorem read_balance (r : Readout J T) (t : T) (Q : CbB d J) (γ : HB d J)
    (I : Finset (C86B.Piece b ε P hor d J κ)) (e : ExB d J)
    (h : ∀ u : ℝ, 0 ≤ u → u ≤ J →
      (∑ x, C86B.proxy Q.1 J γ.1 x u) + (∑ p ∈ I, ∑ x, C86B.extra p x u) =
      C86B.exterior Q.1 e u) :
    (∑ x, r.read t (C86B.proxy Q.1 J γ.1 x)) + (∑ p ∈ I, ∑ x, r.read t (C86B.extra p x)) =
      r.read t (C86B.exterior Q.1 e) := by
  have ha := fun (x : Pl d) (_ : x ∈ Finset.univ) => proxy_int (J := J) Q.1 γ.1 x
  have hb := fun (p : C86B.Piece b ε P hor d J κ) (x : Pl d) (_ : x ∈ Finset.univ) =>
    extra_int p x
  have hc := fun p (_ : p ∈ I) => Readout.sum_int (hb p)
  have hsum := r.congr t (fun u => (∑ x, C86B.proxy Q.1 J γ.1 x u) +
    (∑ p ∈ I, ∑ x, C86B.extra p x u)) (C86B.exterior Q.1 e) h
  rw [r.add _ _ _ (Readout.sum_int ha) (Readout.sum_int hc), r.sum t ha, r.sum t hc] at hsum
  simpa only [r.sum t (hb _)] using hsum

theorem boundary (hD : D.Good) (r : Readout J T) :
    Boundary (profiles b ε P hor d J κ r) := by
  intro Q e S G I deep pack
  have hw : C86B.Witness (b := b) (ε := ε) (hor := hor) (P := P) (κ := κ) Q.1 I G :=
    ⟨fun p hp => (pack.active p hp).2, fun p hp c hc => deep _ (pack.inside p hp hc),
      pack.disjoint, pack.marks⟩
  filter_upwards [C86B.marked_sample hD Q e hw] with γ hγ
  funext t
  rw [Pi.add_apply, Finset.sum_apply]
  exact read_balance r t Q γ I e hγ

#print axioms proxy_int
#print axioms extra_int
#print axioms read_balance
#print axioms boundary
end FH.C86Z.Physical
