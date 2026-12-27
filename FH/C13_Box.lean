/-
The C.13 comparison on any legal history with arbitrary exterior and arbitrary visible graph. The bound counts each pin once.
-/
import FH.C13_Sources
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

variable {X T : Finset Cell} {H : History} {marks : FHG.Marks}
    {Φ Ψ Υ : FHG.MPot} {ε δ a b r : ℝ}
    {lam : Record} {ext : FHG.ExtM} {G : FHG.Graph}
    {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres : List Timed}

open FH.RiskC

variable {P : Params} {U : ℝ≥0∞} {f : Face} {t : ℝ}

theorem Sources.inner (s : Sources Q pres marks) (ht : ts ∈ simplex Q n)
    (he : ∀ i, (ev i).ok Q.sites) (ex : FHGR.U.ExtOk ext Q lam)
    (run : ∃ v, FH.run (allActs pres ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) :
    Inner Q ext ⟨lam.wlo,allActs pres ts ev⟩ := by
  obtain ⟨v,hr,hv⟩ := run
  have ins : ∀ a ∈ allActs pres ts ev, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites := by
    intro a ha
    rcases List.mem_append.mp ((R4.chron_perm _).mem_iff.mp ha) with h|h
    · obtain ⟨u,p,x,c,d,_⟩ := s a h
      exact ⟨c,d,fun y hy => by rw [p,List.mem_singleton] at hy;rwa [hy]⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact ⟨(ht.2 i).1,(ht.2 i).2,(FH.Fin.free_units _ (he i)).2.2.1⟩
  exact ⟨(ext_agree ex (chron_so _) ins hr hv).1,(ext_agree ex (chron_so _) ins hr hv).2⟩

theorem cell_cost (h : Q.IsCube) (hl : 128 ≤ Q.s) :
    ((cellsOf Q).card:ℝ) * Q.s⁻¹ ≤ 12*Q.s^2 := by
  have g : 0 < Q.s := by linarith
  have e : |(Q.L1:ℝ)-Q.s| ≤ 128 := h.2.2.1.trans (by norm_num [b₀])
  have a : (Q.L1:ℝ) ≤ 2*Q.s := by linarith [(abs_le.mp e).2]
  have p : 1 ≤ Q.len := by rw [h.2.2.2];linarith
  rw [←div_eq_mul_inv,div_le_iff₀ g]
  refine (cells_card p).trans ?_
  rw [Box.vol,h.2.2.2,← h.2.1]
  have z := mul_le_mul a a (Nat.cast_nonneg _) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right z g.le]

theorem comparison_box (s : Sources Q pres marks) (ht : ts ∈ simplex Q n)
    (fresh : ∀ i, ∀ a ∈ pres, ts i ≠ a.t) (he : ∀ i, (ev i).ok Q.sites)
    (ex : FHGR.U.ExtOk ext Q lam)
    (run : ∃ v, FH.run (allActs pres ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x)
    (cq : Q.IsCube) (hl : 128 ≤ Q.s) (hε : ε ≤ 1/2)
    (p : Weak ε Φ) (q : Weak ε Ψ) (r : Delta Q.s⁻¹ Φ Ψ) :
    let H : History := ⟨lam.wlo,allActs pres ts ev⟩
    |FHG.PhiOnM Φ Q ext marks H - FHG.PhiOnM Ψ Q ext marks H| ≤
      ((FHG.nPins ⟨n,ts,ev⟩ + (pres.filter Timed.pin).length : ℕ) : ℝ) + 240012*(Q.s^2+1) := by
  let T := bd Q ∪ mask pres ts ev
  have a := s.inner ht he ex run
  obtain ⟨v,hr,_⟩ := run
  have b : bdC Q ⊆ T := fun _ hz => Finset.mem_union_left _ (covered hz)
  refine (r.box p q a b (fun _ _ o => s.clean ht he fresh hr o)).trans ?_
  have h1 : T.card ≤ (bd Q).card + (FHG.nPins ⟨n,ts,ev⟩ + (pres.filter Timed.pin).length) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left mask_size _)
  have h2 : (T.card:ℝ) ≤ (bd Q).card + ((FHG.nPins ⟨n,ts,ev⟩ + (pres.filter Timed.pin).length : ℕ):ℝ) := by
    exact_mod_cast h1
  have h3 := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) T.card) (show ε+ε ≤ 1 by linarith)
  linarith only [h3,h2,bd_cost cq hl,cell_cost cq hl]

#print axioms comparison_box
end FH.C13
