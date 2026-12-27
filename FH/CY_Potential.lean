/-
The same budget pays for the change in any subseries, including sums over trial cubes.
-/
import FH.CY_Pair
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

theorem series {α β : Type} [NormedAddCommGroup β] [CompleteSpace β]
    {f h : α → β} {b : α → ℝ} (sb : Summable b)
    (p : ∀ x, ‖f x - h x‖ ≤ b x) :
    ‖(∑' x, f x) - ∑' x, h x‖ ≤ ∑' x, b x := by
  have v : Summable (fun x => f x - h x) := sb.of_norm_bounded p
  by_cases a : Summable h
  · have r : Summable f := (v.add a).congr fun _ => sub_add_cancel _ _
    rw [←r.tsum_sub a]
    have s : Summable fun x => ‖f x - h x‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) p sb
    exact (norm_tsum_le_tsum_norm s).trans (s.tsum_le_tsum p sb)
  have z : ¬Summable f := fun w => a ((w.sub v).congr fun _ => sub_sub_cancel _ _)
  rw [tsum_eq_zero_of_not_summable a,tsum_eq_zero_of_not_summable z,sub_zero,norm_zero]
  exact tsum_nonneg fun x => (norm_nonneg _).trans (p x)

structure PairP (D : Domain M) (δ : ℝ) (y : Fld) (U V : Pot M) where
  e : U.ι ≃ V.ι
  S : ∀ i, U.sup i = V.sup (e i)
  b : U.ι → ℝ
  nonneg : ∀ i, 0 ≤ b i
  sum : Summable b
  bound : ∑' i, b i ≤ δ
  val : ∀ i ω G, (¬ M.has (U.sup i) G → D.good (U.sup i) ω G) →
    ‖U.val i ω G y - V.val (e i) ω G y‖ ≤ b i

def PairP.grow (h : PairP D δ y U V) (p : δ ≤ E) : PairP D E y U V :=
  { h with bound := h.bound.trans p }

def PairP.zero (D : Domain M) (h : 0 ≤ δ) (y : Fld) : PairP D δ y (Pot.zero M) (Pot.zero M) :=
  ⟨Equiv.refl _,fun _ => rfl,fun _ => 0,fun _ => le_rfl,summable_zero,by simpa,fun i => Empty.elim i⟩

def PairP.plus {U' V' : Pot M} (p : PairP D δ y U V) (q : PairP D E y U' V') :
    PairP D (δ+E) y (U.add U') (V.add V') where
  e := Equiv.sumCongr p.e q.e
  S := Sum.rec p.S q.S
  b := Sum.elim p.b q.b
  nonneg := Sum.rec p.nonneg q.nonneg
  sum := (HasSum.sum (f := Sum.elim p.b q.b) p.sum.hasSum q.sum.hasSum).summable
  bound := (HasSum.sum (f := Sum.elim p.b q.b) p.sum.hasSum q.sum.hasSum).tsum_eq.trans_le
    (add_le_add p.bound q.bound)
  val := Sum.rec p.val q.val

theorem PairP.on (p : PairP D δ y U V)
    (sub : ∀ i, ¬Disjoint (U.sup i) X → U.sup i ⊆ Y) (k : D.good Y ω G) :
    ‖U.on X y ω G - V.on X y ω G‖ ≤ δ := by
  unfold Pot.on
  rw [←p.e.tsum_eq]
  refine (series p.sum fun i => ?_).trans p.bound
  rw [←p.S i]
  split
  · simpa using p.nonneg i
  next h => exact p.val i _ _ fun _ => D.sub (sub i h) k

#print axioms PairP.plus
end FH.CY
