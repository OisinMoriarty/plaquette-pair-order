/-
  Charge a raw tile by a function of its data. Levels below j are
  omitted. A child sum can only decrease when moved to the parent
  by the dyadic embedding. Its image avoids the parent's top level.
-/
import FH.SH_RStart
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset
abbrev Cost := Box → Record → Tile → ℝ

def ledger (P : Params) (j : ℕ) (g : Cost) (W : Box) (r : Record) (I : Finset Face) :=
  RS P.B j 0 (g W r) W I id

structure LocalCost (P : Params) (g : Cost) : Prop where
  nn : ∀ {W : Box}, 0 ≤ W.s → ∀ r T, 0 ≤ g W r T
  same : ∀ {W r I v r'}, Link P W r I v r' → ∀ T ∈ allTiles P.B (ch W v),
    T.f ∈ A.junior I v → g (ch W v) r' T = g W r (emb v T)

namespace LocalCost
variable {g : Cost} (G : LocalCost P g)
include G

theorem nonneg (h0 : 0 ≤ W.s) (j : ℕ) (r : Record) (I : Finset Face) :
    0 ≤ ledger P j g W r I := sum_nonneg fun T _ => G.nn h0 r T

theorem pull {r'} (L : Link P W r I v r') {j k : ℕ} (h : ∀ i : ℕ, j ≤ i ↔ k ≤ i + 1) :
    ledger P j g (ch W v) r' (A.junior I v) =
      RS P.B k 1 (g W r) (ch W v) (IF v ∩ I) (emb v) := by
  classical
  unfold ledger RS
  rw [inter_comm (IF v) I]
  have eq : ((allTiles P.B (ch W v)).filter fun T => T.f ∈ A.junior I v ∧ j ≤ T.j + 0) =
      ((allTiles P.B (ch W v)).filter fun T => T.f ∈ I ∩ IF v ∧ k ≤ T.j + 1) := by
    ext T; simp only [mem_filter,h, A.junior,add_zero]
  refine sum_congr eq fun T hT => ?_
  obtain ⟨ht,hf,_⟩ := mem_filter.1 hT
  exact G.same L T ht hf

theorem congr {r' r''} (L : Link P W r I v r') (L' : Link P W r I v r'') (j : ℕ) :
    ledger P j g (ch W v) r' (A.junior I v) = ledger P j g (ch W v) r'' (A.junior I v) := by
  rw [G.pull L (k := j+1) (by intro i;omega),G.pull L' (k := j+1) (by intro i;omega)]

theorem distribute (hb : Big W) (hB : 0 < P.B) (hs : 2 * (P.B:ℝ) ≤ W.s)
    {z : V8 → Record} (L : ∀ v, Link P W r I v (z v)) {j k : ℕ}
    (h : ∀ i : ℕ, j ≤ i ↔ k ≤ i + 1) :
    ∑ v, ledger P j g (ch W v) (z v) (A.junior I v) ≤ ledger P k g W r I := by
  simp_rw [fun v => G.pull (L v) h]
  exact rs_ch (e := k) (i := 0) (I := I) (em := id) hb hB hs
    (G.nn (by linarith [Nat.cast_nonneg (α := ℝ) P.B]) r)

theorem charge (h0 : 0 ≤ W.s) {T : Tile} (hm : T ∈ allTiles P.B W) (hf : T.f ∈ I)
    {j : ℕ} (hj : j ≤ T.j) (r : Record) : g W r T ≤ ledger P j g W r I :=
  single_le_sum (f := g W r) (fun _ _ => G.nn h0 _ _) (mem_filter.2 ⟨hm,hf,hj⟩)

theorem take (h0 : 0 ≤ W.s) {T : Tile} (hm : T ∈ allTiles P.B W) (hf : T.f ∈ I)
    {j : ℕ} (hj : T.j = j) (r : Record) :
    g W r T ≤ ledger P j g W r I - ledger P (j+1) g W r I := by
  classical
  let s := (allTiles P.B W).filter fun T => T.f ∈ I ∧ j+1 ≤ T.j+0
  have he : T ∉ s := by simp [s,hj]
  rw [le_sub_iff_add_le]
  unfold ledger RS
  change g W r T + ∑ t ∈ s, g W r t ≤ _
  rw [← sum_insert he]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => G.nn h0 _ _)
  intro t ht
  rcases mem_insert.1 ht with rfl|ht
  · exact mem_filter.2 ⟨hm,hf,by omega⟩
  obtain ⟨hg,hh,hj'⟩ := mem_filter.1 ht
  exact mem_filter.2 ⟨hg,hh,by omega⟩

end LocalCost
#print axioms LocalCost.distribute
#print axioms LocalCost.take
end FH.QG.SH.R
