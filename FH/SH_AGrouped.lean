/-
  Turn each terminal record into an input of the grouped kernel
  estimate with uniform bounds on moves, groups and volume.
-/
import FH.SH_AMobile
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin Finset
variable {P : Params} {c : DConst} {Pal : Palette}
    {Q W : Box} {lam r : Record} {a R δ M : ℝ} {i : ℕ}
    {I : Finset Face} {u : Face → ℝ}

def dim (R : ℝ) := ⌈4 * R⌉₊
def num (R : ℝ) := dim R * dim R
def pathLen (R : ℝ) := T8.moves (num R) (2 * dim R)

namespace Setup
variable (H : Setup Pal P c Q lam a R δ M) (n : Node Pal P c Q lam a R δ M i W r I u)
include H n

theorem margin : W.t0 + δ ≤ W.t1 ∧ ∀ a ∈ r.acts, W.t0 + δ ≤ a.t ∧ a.t + δ ≤ W.t1 := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  have h0 := H.gap.trans ((lo_ge Pal Pal.N).trans H.fit)
  refine ⟨by unfold Box.t1; linarith [H.side n,(H.dimensions n).2.2.2.2.1],?_⟩
  intro b hb
  have h1 := n.plane b hb 0 (Nat.zero_le _)
  have h2 := n.plane b hb _ le_rfl
  have h3 := (nn.wf b hb).2.1
  have h4 := (nn.wf b hb).2.2.1
  have e1 : tplane W (lastLevel P.B W.s) 0 = W.t0 := by simp [tplane]
  have e2 : tplane W (lastLevel P.B W.s) (2 ^ lastLevel P.B W.s) = W.t1 := by
    unfold tplane Box.t1
    push_cast
    rw [mul_div_cancel_right₀ _ (by positivity)]
  rw [e1,abs_of_pos (sub_pos.2 h3)] at h1
  rw [e2,abs_sub_comm,abs_of_pos (sub_pos.2 h4)] at h2
  constructor <;> linarith

theorem small : 8 * r.acts.length ≤ W.sites.card := by
  exact_mod_cast (show 8 * (r.acts.length:ℝ) ≤ W.sites.card by
    linarith only [H.count_small n,H.card n,sq_nonneg W.s])

theorem grouped {m : ℕ} (hm : r.acts.length ≤ m) :
    ∃ G, List.length G ≤ m ∧ T8.Grouped W r G (stepGap δ m) := by
  obtain ⟨Y,An,em,nn⟩ := n.base
  obtain ⟨h1,h2⟩ := H.margin n
  obtain ⟨G,hp,hg,hgap,hd⟩ := groups H.hδ hm h1 h2 n.site
  refine ⟨G,hg,hp,fun b hb => (nn.wf b hb).1,?_,hd,hgap,H.stock n hp,
    H.mobile n .tlo rfl,H.mobile n .thi rfl,nn.net,nn.par⟩
  intro g h
  have hl := (List.sublist_flatten_of_mem h).length_le.trans_eq hp.length_eq
  exact (Nat.mul_le_mul_left 8 hl).trans (H.small n)

theorem limited (hs : W.s < 2 * R) :
    R7.Rect W.sites (2 * dim R) ∧ T8.moves W.sites.card (2 * dim R) ≤ pathLen R ∧
    r.acts.length ≤ num R ∧ 1 ≤ W.len ∧ W.vol ≤ (dim R : ℝ)^3 := by
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := H.dimensions n
  have hD : 4 * R ≤ (dim R : ℝ) := Nat.le_ceil _
  have hL : W.L1 ≤ dim R := by exact_mod_cast (show (W.L1:ℝ) ≤ dim R by linarith)
  have hM : W.L2 ≤ dim R := by exact_mod_cast (show (W.L2:ℝ) ≤ dim R by linarith)
  have hc : W.sites.card ≤ num R := by
    have : W.sites.card = W.L1 * W.L2 := by simp [Box.sites]
    rw [this]
    exact Nat.mul_le_mul hL hM
  have hA := H.small n
  refine ⟨⟨W.x1,W.x2,W.L1,W.L2,by omega,by omega,by omega,rfl⟩,?_,by omega,
    by linarith [H.size n],?_⟩
  · unfold pathLen T8.moves
    gcongr
  · have h0 := W.hlen
    rw [Box.vol,pow_succ,pow_two]
    gcongr
    linarith

end Setup
#print axioms Setup.grouped
#print axioms Setup.limited
end FH.QG.SH.A
