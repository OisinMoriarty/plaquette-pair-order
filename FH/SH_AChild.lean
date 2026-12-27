/-
  Pass the recursion hypotheses to a child. The geometric ledger Nd
  keeps track of the root tiles and slot indices. For the estimate on
  the anchors use controlled_data afresh at each split.
-/
import FH.SH_ANode
noncomputable section
namespace FH.QG.SH.A
open FH FH.HX.Sh FH.HX.Cu FH.Fin FH.QG.SH.B Finset
variable {I : Finset Face} {P : Params} {c : DConst} {Pal : Palette}
    {Q W : Box} {lam r : Record} {a R δ M Y : ℝ} {u : Face → ℝ} {i : ℕ}
    {J : ℕ} {f : E12 → ℤ} {N : LE → ℕ → ℕ × ℕ → ℤ}
    {Z : Fin 2 × Fin 2 → ℕ → ℕ × ℕ → ℤ} {w : E12 → ℝ}
    {b : E12 → ZMod 2} {s : (mkD J N b).K → ℝ}

theorem spend_child (P : Params) (W : Box) (v : V8) :
    spend P (ch W v) = spend P W / 4 := by
  rw [spend, spend, ch_s]
  ring
theorem spend_nn (P : Params) (W : Box) : 0 ≤ spend P W := by unfold spend; positivity

theorem Setup.child (H : Setup Pal P c Q lam a R δ M)
    (n : Node Pal P c Q lam a R δ M i W r I u) (hs : 2 * R ≤ W.s)
    {m : ℕ} (eq : Fin m ≃ (mkD J N b).K)
    (S : SH.St Pal P W r J f N Z w Y b s (lK W s eq))
    (hsize : (m : ℝ) ≤ spend P W)
    (hy : ∀ v, Anchors (junior I v) (anchorsFor u w v) (rate a (W.s/2)))
    (h2 : ∀ κ, ∀ a ∈ r.acts, δ ≤ |s κ - a.t|)
    (h3 : ∀ κ κ', κ ≠ κ' → δ ≤ |s κ - s κ'|) (v : V8) :
    Node Pal P c Q lam a R δ M (i+1) (ch W v) (rq Pal W r J Z b (lK W s eq) v)
      (junior I v) (anchorsFor u w v) := by
  have hJ := last_half S.hB S.s2
  rw [← S.hJ] at hJ
  have hJ' : lastLevel P.B (ch W v).s = J := by rw [ch_s, S.hJ]
  have hd := n.depth
  rw [hJ] at hd
  have rok : Rok W r := ⟨S.rok.wf, n.half, S.rok.tm⟩
  have hsep := sep_all (D := mkD J N b) S.big rok S.wid S.tim eq (mW' Pal W J Z b) v H.gap
    (fun a ha k hk => by
      have := n.plane a ha k (by rw [hJ]; exact hk)
      rw [hJ] at this
      exact this) n.site h2
  refine ⟨?_, by rw [ch_s]; linarith, by rw [hJ']; omega, by rw [ch_s]; exact hy v, ?_, ?_, hsep.2⟩
  · obtain ⟨Y₀, A₀, em, nn⟩ := n.base
    let Y' := max (max Y Y₀) 0
    let A' := max A₀ ((1 + 24 * Y') / (W.s/2)^2)
    have n' : Nd Pal P c Q lam ∅ δ Y' A' (M - 2 * spend P W) (lastLevel P.B Q.s) i W r I u em :=
      { nn with
        anch := fun g hg => (nn.anch g hg).trans (le_max_left _ _)
        fl := fun T hT hj => (nn.fl T hT hj).trans ((le_max_right _ _).trans (le_max_left _ _)) }
    have D : Dat P W r J f N Z w Y' := { S.dat with
      u := fun e => (S.dat.u e).trans (div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left
         ((le_max_left _ _).trans (le_max_left _ _)) (by norm_num)) _) (sq_nonneg _)) }
    have S' : SH.St Pal P W r J f N Z w Y' b s (lK W s eq) := { S with dat := D }
    have nc := nd_child H.hd H.hk n' eq S' (by omega) (le_max_right _ _) (le_max_right _ _)
      H.fit0 H.hδ H.gap (by simp) h2 h3 v
    have he : anchorsFor u w v = fun g => if g ∈ IF v then u g else uF w v g := by
      funext g; simp [anchorsFor,mem_IF]
    rw [junior, inter_comm, he]
    exact ⟨_,_,_,nc.mono (by rw [spend_child]; linarith only [hsize, spend_nn P W])⟩
  · intro x hx
    rw [rq, rc_acts] at hx
    rcases List.mem_append.1 hx with ho | hm
    · exact n.half _ (mem_inh.1 ho).1
    · obtain ⟨κ,j,-,rfl⟩ := new_face S.big S.wid S.tim S.isL hm
      rfl
  · rw [hJ']
    exact hsep.1

#print axioms Setup.child
end FH.QG.SH.A
