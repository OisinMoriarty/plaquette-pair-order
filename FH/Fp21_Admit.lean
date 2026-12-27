/-
FH.Fp21_Admit. Uniform admission independent of the sequence, marked wall, or placement.
-/
import FH.Fp21_Shrink
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

open FH.U

structure Fitted (rk : RankRule) (Y : Fixd) (a : ℝ) (c : Case) : Prop where
  prior : FH.U.SPriorv rk Y a c
  ran : Range c
  rate : B9 c.P c.D c.H c.Hact
  nz : c.H ≠ 0
  one : 1 ≤ c.D

def Arrives (rk : RankRule) (d : ℝ) (c : Case) :=
  ∀ W, Trial rk c W → ∀ r : RCand, r.Ok c.P c.D (5/2*d) d W.Q → Hit rk c W r

theorem admission (hX : FixOk Y) (h17 : FH.U.F_17cv rk Y) :
    ∃ a, ∀ cs : ℕ → Case, Tendsto (fun n => (cs n).D) atTop atTop →
    ∀ᶠ n in atTop, Fitted rk Y a (cs n) → Arrives rk Y.d (cs n) := by
  obtain ⟨a,T⟩ := h17 1 2 (5/2*Y.d) Y.d (by have := hX.dd.1; positivity) hX.dd.1
  refine ⟨a,fun c top => ev_of_sub fun f hf hfail => ?_⟩
  simp only [Arrives, not_forall] at hfail
  choose ready w trial r ok no using hfail
  obtain ⟨ℓ, -, i, hi, lim⟩ := isCompact_univ.tendsto_subseq (x := fun n => (c (f n)).lam)
    (fun _ => Set.mem_univ _)
  let d := c ∘ f ∘ i
  let ws := w ∘ i
  have h : FH.U.Sq rk Y d :=
    ⟨top.comp (hf.comp hi).tendsto_atTop,fun n => (ready (i n)).prior.old,
     fun n => (ready (i n)).rate,fun n => (ready (i n)).nz⟩
  obtain ⟨cost,small⟩ := shrink hX h (fun n => (ready (i n)).one)
    (ws:=ws) (fun n => trial (i n))
  have kg : FH.U.WSqv rk Y a 1 2 1 ℓ .free d ws (fun _ => 0) := by
    refine ⟨⟨h,fun n => (ready (i n)).prior⟩,fun n => (ready (i n)).ran,
     fun n => (trial (i n)).ok,fun n => (trial (i n)).ok.graph.base,?_,lim,
     fun n => ⟨(trial (i n)).no,rfl⟩,cost⟩
    intro n k ev
    simp only [ws,Function.comp_apply,(trial (i n)).all]
    exact measurable_const
  obtain ⟨n,hn⟩ := (T 1 one_pos ℓ _ _ _ _ kg small (1/10) (by norm_num)).exists
  have v := hn (r (i n)).cnd (ok (i n)).cnd
  rw [RCand.EC_cnd] at v
  exact no (i n) ((ENNReal.ofReal_le_ofReal (by norm_num)).trans v)

#print axioms admission
end FH.Fp21
