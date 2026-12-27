/-
The C.8 numerator and denominator read an inset 3R window even if
one of the two agreeing histories has remote coincident clocks.
-/
import FH.Clip_NP_Inset_Context
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

variable (r : Context mG Ki ok agree c C₅ R₀ S j U F)
include r
local notation "RR" => c.Rj R₀ j
local notation "WW" => (2 ^ j : ℕ)

variable {i : F.ι} {n : ℕ} {q : Tr M n} {ω ν : M.Hist}

theorem Context.on_eq {Q : M.Cb} {x : M.Pt} (h : TC M x RR Q)
    (hn : ν ∈ S) (ha : agree (M.B x (3*RR)) ω ν) (G : ML M) (y : Fld) :
    U.on (M.cells Q) y ω G = U.on (M.cells Q) y ν G := by
  unfold Pot.on
  refine tsum_congr fun a => ?_
  split_ifs with z
  · rfl
  exact r.ih.1 a _ _ hn (r.mono (r.near h a z) ha) G y

theorem Context.den {Q : M.Cb} {x : M.Pt} (h : TC M x RR Q)
    (hn : ν ∈ S) (ha : agree (M.B x (3*RR)) ω ν) (G : ML M) (y : Fld) :
    Dint (g:=g) U y Q (M.ext Q ω G) = Dint (g:=g) U y Q (M.ext Q ν G) := by
  have hp := cells_in r.raw r.hc r.h1 h
  unfold Dint
  refine local_int r.trim r.raw.lx hp (fun z hz => absurd hz (Finset.notMem_empty _))
    G hn ha ?_ ?_
  · have m1 := (r.kept.ms.mwi y).comp
      (measurable_const (a:=Q) |>.prodMk (measurable_id (α:=S)))
    have m2 := Complex.measurable_exp.comp ((on_meas r.kept r.pre.pot (M.cells Q) y).comp
      ((measurable_id (α:=S)).prodMk (measurable_const (a:=(∅ : ML M)))))
    exact m1.mul m2
  · intro w u hu hw
    rw [r.raw.lx.wiloc Q _ y w u hp hw, r.on_eq h hu hw]

theorem Context.num (hi : Elig WW (F.lab i)) (hq : TCl (F.lab i).anchor RR q) (l : Fin n)
    (hn : ν ∈ S) (ha : agree (M.B (F.lab i).anchor (3*RR)) ω ν) (G : ML M) (y : Fld) :
    Nint U (F.lab i) y q l (M.ext (q.2 l) ω G) =
      Nint U (F.lab i) y q l (M.ext (q.2 l) ν G) := by
  have hl := (r.pre.lab i).1
  obtain ⟨gd,h1,h2,_⟩ := hl.gd
  obtain ⟨H,mH,eh⟩ := h2 y
  obtain ⟨t,ht,hf⟩ := r.ih.2 i
  have hS := r.sml hi
  have hp := fun l => cells_in r.raw r.hc r.h1 (hq l)
  unfold Nint
  apply integral_congr_ae
  filter_upwards [r.ind i ht,r.ind i h1] with θ hθ bθ
  refine local_int r.trim r.raw.lx (hp l) (fun z hz => ?_) G hn ha ?_ ?_
  · have m := hl.inside θ.1 z hz
    have hd := ((hq l).deep (M.mcell z) (hS m)).2
    linarith [r.pos,(hq l).s1]
  · have m := (NIm r.kept r.pre.pot hl mH y l).comp
      (measurable_const (a:=((q,M.ext (q.2 l) ω G),θ)) |>.prodMk (measurable_id (α:=S)))
    refine (congrArg Measurable (funext fun u => ?_)).mp m
    change NIh (pot S U) (lab S (F.lab i)) H y q l θ u = _
    unfold NIh
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl
      (eh _ bθ.1 _ (fun a => (tr S).mpr (bθ.2 a)) u ((F.lab i).marks θ.1)).symm) rfl
  · intro w u hu hw
    have e1 := r.raw.lx.wiloc _ _ y w u (hp l) hw
    have e2 := r.on_eq (hq l) hu hw ((F.lab i).marks θ.1) y
    have e3 := hf θ.1 hθ.1 θ.2 hθ.2 w u hu (r.mono (S_sub r.raw r.hc r.h1 hS) hw)
      ((F.lab i).marks θ.1) y
    have e4 : ∀ k, M.I g (q.2 k) w ((F.lab i).marks θ.1) =
        M.I g (q.2 k) u ((F.lab i).marks θ.1) := by
      intro k
      unfold PM.I
      rw [r.raw.loc _ _ (w,(F.lab i).marks θ.1) (u,(F.lab i).marks θ.1) (hp k) ⟨hw,rfl⟩]
    rw [e1,e2,e3]
    simp only [e4]

theorem Context.ratio (hi : Elig WW (F.lab i)) (hq : TCl (F.lab i).anchor RR q) (l : Fin n)
    (hn : ν ∈ S) (ha : agree (M.B (F.lab i).anchor (3*RR)) ω ν) (G : ML M) (y : Fld) :
    GAi U (F.lab i) y q l ω G = GAi U (F.lab i) y q l ν G := by
  have hm := r.raw.loc _ _ (ω,G) (ν,G) (cells_in r.raw r.hc r.h1 (hq l)) ⟨ha,rfl⟩
  dsimp only at hm
  unfold GAi
  dsimp only
  rw [hm,r.num hi hq l hn ha,r.den (hq l) hn ha]

theorem Context.term (hi : Elig WW (F.lab i)) (hn : ν ∈ S)
    (ha : agree (M.B (F.lab i).anchor (3*RR)) ω ν) (G : ML M) (y : Fld) :
    GA U (F.lab i) RR y ω G = GA U (F.lab i) RR y ν G := by
  apply congrArg (excl (F.lab i) RR ω G)
  refine integral_congr_ae ((r.tcl _ _).2.mono fun q hq => ?_)
  exact Finset.sum_congr rfl fun l _ => r.ratio hi hq l hn ha G y

theorem Context.vlocal : ULocal S agree (Vpot U F RR WW j) :=
  fun a _ _ hn ha => r.term a.2 hn (r.ball (by linarith [r.pos]) ha)

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.Context.vlocal
