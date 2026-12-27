/-
FH.W13L_Live. The chain W13_Cube, Ready, List, Label with the weight estimate asked only at auxiliary data whose
marked coefficient is not identically zero. The number of units of a mark list is controlled by its edges only
for lists of disjoint primitives, so the original field `marked`, asked at every auxiliary variable, is too strong.
(Copy of FH.W13_Live for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Legal
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L.Live
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M 0} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

open FH.C86Z (InnerJ PotJ LabelJ FamJ StateJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ
  correctionJ newPotJ resJ earlier)
open FH.B86A (liftA)
variable {W : InnerJ α M} {P : PotJ α U} {H : LabelJ α L} {F : Fam M 0}

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok)
  (hE : FH.R6.CN.El mG ok agree c R₀ j L)
local notation "R" => c.Rj R₀ j
open FH.C86Z (CubeReady ListReady TrialReady StepReady)

structure CubeInput (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L)
    (q : Tr M n) (i : Fin n) (e : M.Ext) : Prop where
  md : Jet.Coord (insideJ W P (q.2 i) ∅)
  mn : Jet.Coord fun p : L.Θ × M.Hist => markedJ W P H q i p.1 p.2
  unmarked : Weighted C r Ki W P (q.2 i) e ∅
  marked : ∀ᵐ θ ∂L.π₀, (∃ t ω G, H.val ω G θ t ≠ 0) → Weighted C r Ki W P (q.2 i) e (L.marks θ)


theorem marked_estimate {δ s : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hL : Ok5 mG agree c.κ δ L)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : ∀ᵐ θ ∂L.π₀, (∃ t ω G, H.val ω G θ t ≠ 0) → Weighted C r Ki W P (q.2 i) e (L.marks θ)) :
    ∀ᵐ θ ∂L.π₀, MarkedBound (growth C) r c ok U Ki (q.2 i) e (liftA s L) θ
      (fun t => markedJ W P H q i (θ,t)) := by
  haveI := fun i => (hL.tri i).1
  have good : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
      ∀ i, TCl (L.x i) (L.r i) (t i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i =>
      M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hL.tri i).2
  refine (hw.and hh.2).mono fun θ hθ => ⟨fun hn => marked_legal hl hn,?_⟩
  by_cases hz : ∃ t ω G, H.val ω G θ t ≠ 0
  · exact good.mono fun t ht => (hθ.1 hz).mono fun ω hω =>
      marked_mass hC hr hh.1 hω (hθ.2 t ht ω (L.marks θ))
  · push_neg at hz
    refine ae_of_all _ fun t => ae_of_all _ fun ω => ?_
    simp [markedJ,hz]

include hM st in
theorem build_cube {δ s : ℝ} (hC : 1 ≤ C) (hr : 0 ≤ r)
    (hL : Ok5 mG agree c.κ δ L)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (h : CubeInput C r Ki W P H q i e) :
    ∃ T : LocalData α (growth C) r c ok U Ki (q.2 i) e (liftA s L),
      T.d = insideJ W P (q.2 i) ∅ ∧
      T.N = markedJ W P H q i ∧ Match q i T := by
  have den : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e,
      insideJ W P (q.2 i) ∅ ω vacant = ((Real.exp (U.on (M.cells (q.2 i)) 0 ω ∅).re : ℝ) : ℂ) := by
    refine h.unmarked.mono fun ω hω => ?_
    rw [Load.const hω,Complex.ofReal_exp]
    have hz := FH.R6.on_real st.pot (M.cells (q.2 i)) ω ∅ 0
    simp only [Pi.zero_apply, Complex.ofReal_zero] at hz
    exact congrArg Complex.exp (Complex.ext rfl hz)
  have hd : ∀ᵐ ω ∂M.ker 0 (q.2 i) ∅ e, er (insideJ W P (q.2 i) ∅ ω).nm ≤
      FH.R6.E0 U (q.2 i) ∅ ω * er (growth C * (1+r^3+Ki (q.2 i) ω)^4) := by
    refine h.unmarked.mono fun ω hω => ?_
    simpa only [hM.balg.k0,Nat.cast_zero,add_zero] using hω.er hC hr
  refine ⟨⟨_,_,h.md,h.mn,den,hd,marked_estimate hC hr hL hl hh h.marked⟩,rfl,rfl,?_⟩
  refine ae_of_all _ fun θ => ae_of_all _ fun ω => ?_
  change Jet.zeroProbe (markedJ W P H q i θ ω) = FH.R6.NI U L 0 q i θ ω
  rw [markedJ,map_mul,map_mul,FH.C86Z.proj_inside hw hu,hk,Jet.zeroProbe_base]
  rfl


open FH.C86Z (CubeReady ListReady TrialReady StepReady)


include hM hc th st hok hE
set_option maxHeartbeats 1000000 in
theorem solve_cube {s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hq : TCl L.anchor R q) (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G))
    (hd : CubeInput C R Ki W P H q i (M.ext (q.2 i) ω G)) :
    CubeReady W P H q i (M.ext (q.2 i) ω G) ∧
      LocalTrial q i ω G (growth C) R c ok U Ki (liftA s L) (trialJ W P H q i ω G) := by
  let e := M.ext (q.2 i) ω G
  have hp := FH.R6.CN.plainQ hM hc th (hq i) h ω
  have he : Realized M (q.2 i) e := ⟨ω,G,rfl⟩
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  obtain ⟨T,dt,nt,hmt⟩ := build_cube hM st hC hR hE.o hl hh hw hu hk hd
  obtain ⟨di,_,dn,_⟩ := denom_total hM hc th st (hq i) ha hp he hok
    (growth_nn C) T.md T.const T.hd
  have hL := allowance_el hE hs
  obtain ⟨hi,ho,_⟩ := num_total hM hc th st (hq i) ha hp he hok
    hL.o hL.S hL.r (growth_nn C) T.mn T.hn
  rw [dt] at di dn
  rw [nt] at hi ho
  refine ⟨⟨di,hi,ho,dn⟩,?_⟩
  unfold LocalTrial
  dsimp only
  rw [if_pos ha]
  refine ⟨T,hmt,?_⟩
  unfold trialJ FH.C86Z.ratioJ LocalData.jet
  dsimp only
  rw [if_pos ha,dt,nt,Jet.inv_eq (A:=denJ W P (q.2 i) e) dn]
  rfl

/-- The bound is conditional only on admitted trial data. -/
theorem solve_trial {s : ℝ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hq : TCl L.anchor R q) (h : ¬ M.has (M.B L.anchor (4*R)) G)
    (hd : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      CubeInput C R Ki W P H q i (M.ext (q.2 i) ω G)) :
    LocalTrial q i ω G (growth C) R c ok U Ki (liftA s L) (trialJ W P H q i ω G) := by
  by_cases ha : M.adm 0 (q.2 i) (M.ext (q.2 i) ω G)
  · exact (solve_cube hM hc th st hok hE hC hs hl hh hw hu hk hq h ha (hd ha)).2
  · simp [LocalTrial,trialJ,FH.C86Z.ratioJ,ha]



/-- All the geometric and measurable inputs still needed at a label.
The inner conclusion is required only off the exclusion and on acceptance. -/
structure LabelInput (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ)
    (W : InnerJ α M) (P : PotJ α U) (H : LabelJ α L) : Prop where
  coord : ∀ ω G, ¬ M.has (M.B L.anchor (4*r)) G →
    Jet.Coord (triesJ W P H ω G (n := M.nT 0 r))
  lists : ∀ᵐ q ∂M.trLaw L.anchor r (M.nT 0 r), ∀ i ω G,
    ¬ M.has (M.B L.anchor (4*r)) G → M.adm 0 (q.2 i) (M.ext (q.2 i) ω G) →
      CubeInput C r Ki W P H q i (M.ext (q.2 i) ω G)

set_option maxHeartbeats 1000000 in
theorem list_bound {s : ℝ} {D : ℕ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hB : absorb c (growth C) ≤ R₀) (hD : 67 ≤ D)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hi : LabelInput C R Ki W P H) :
    ∀ᵐ q ∂M.trLaw L.anchor R (M.nT 0 R), ListReady W P H R q ∧
      ∀ ω G, ¬ M.has (M.B L.anchor (4*R)) G →
      ∑ i, (trialJ W P H q i ω G).nm ≤ R^D * (liftA s L).book c.c₀ := by
  have hr := FH.R6.Rj_ge0 hc th.h1 j
  have ht := (FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)).2
  have hE' := allowance_el hE hs
  have b : 0 ≤ (liftA s L).book c.c₀ := mul_nonneg hh.1 (Real.exp_pos _).le
  have hn := hM.geo.nT 0 _ hr
  filter_upwards [ht,hi.lists] with q hq hiq
  refine ⟨fun i ω G he ha =>
    (solve_cube hM hc th st hok hE hC hs hl hh hw hu hk hq he ha (hiq i ω G he ha)).1, ?_⟩
  intro ω G he
  let p := capRatio c (growth C) R
  have hp : 0 ≤ p := cap_nn _ _ _
  have each (i : Fin (M.nT 0 R)) :
      (trialJ W P H q i ω G).nm ≤ p * (liftA s L).book c.c₀ := by
    have h := solve_trial hM hc th st hok hE hC hs hl hh hw hu hk hq he (hiq i ω G he)
    unfold LocalTrial at h
    dsimp only at h
    split_ifs at h with ha
    · obtain ⟨T,hm,eq⟩ := h
      rw [eq]
      exact (ratio_at_trial hM hc th st hok hE' (growth_nn C) hq he ha T hm).2
    · rw [h,Jet.nm_zero]; exact mul_nonneg hp b
  refine (Finset.sum_le_sum (fun i _ => each i)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hn hp).trans
    (cap_power c (growth_nn C) (th.h1.trans hr) (hB.trans hr) hD)) b

theorem label_total {s : ℝ} {D : ℕ} (hC : 1 ≤ C) (hs : 0 ≤ s)
    (hB : absorb c (growth C) ≤ R₀) (hD : 67 ≤ D)
    (hl : Legal ok H) (hh : Bound c.κ (liftA s L).A H)
    (hw : W.Proj 0) (hu : P.Proj 0) (hk : H.Proj 0)
    (hi : LabelInput C R Ki W P H) :
    LabelOutput R c.c₀ s D W P H := by
  have ha := list_bound hM hc th st hok hE hC hs hB hD hl hh hw hu hk hi
  haveI := (FH.R6.CN.tr_ok hM hc th st L.anchor (M.nT 0 R)).1
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  have b : 0 ≤ R^D * (liftA s L).book c.c₀ :=
    mul_nonneg (pow_nonneg hR _) (mul_nonneg hh.1 (Real.exp_pos _).le)
  have hb (ω : M.Hist) (G : ML M) (he : ¬ M.has (M.B L.anchor (4*R)) G) :
      IntJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G) ∧
      (intJ (M.trLaw L.anchor R (M.nT 0 R)) (triesJ W P H ω G)).nm ≤
        R^D * (liftA s L).book c.c₀ := by
    refine Jet.expect (hi.coord ω G he) b ?_
    exact ha.mono fun _ hq => (Jet.nm_sum _ _).trans (hq.2 ω G he)
  refine ⟨⟨ha.mono fun _ t => t.1,fun ω G he => (hb ω G he).1⟩,?_,ha.mono fun _ t => t.2⟩
  intro ω G
  unfold correctionJ FH.C86Z.excludeJ
  split_ifs with he
  · rwa [Jet.nm_zero]
  · exact (hb ω G he).2


#print axioms label_total
end FH.W13.L.Live
