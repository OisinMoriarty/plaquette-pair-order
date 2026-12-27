/-
Read the comparison of rates g and 0 on the original prefixes. The
rate 0 estimates enter on the histories without free pins only.
-/
import FH.Clip_Two_Rate
import FH.Clip_NP_Inset_Induct
import FH.Cycle_Rep
import FH.CY_Common
import FH.Clip_BareRep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.C Classical FH.CY FH.RiskH.NP.Part
open FH.RiskH.Cycle (regular)
open FH.HI FH.PA FH.PB FH.R6 FH.C13
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
  {U V : Pot (pmC d J P hor)} {δ g ε μ m B : ℝ} {y : Fld}
  {X : Finset Cell} {A : FHG.Marks} {H : History}
  {D₀ : Local} {b : SBas D₀} {cst : CstF} {F : FHG.Fix3} {q : FHG.Par} {k : ℕ}

theorem fine_zero {ω : Hs d} (h : General.Fine 0 ω) (g : ℝ) : General.Fine g ω :=
  ⟨h.1,fun _ => h.2 rfl⟩

/-- For g ≠ 0 the class is that of simple free clocks, preserved at every rate. -/
theorem cover_at (hg : g ≠ 0) (r : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) :
    Cover (pmC d J P hor) r (General.chosen g d J) (General.good g) := by
  have h := FH.RiskH.General.cover d J P hor
  refine ⟨(General.cover g d J P hor).ms,fun G => ?_,(General.cover g d J P hor).take,
    fun Q G e => ?_⟩
  · exact (h.mu r G).mono fun ω w => (General.fine_pos hg).mpr w
  · exact (h.ker r Q G e).mono fun ω w =>
      (General.fine_pos hg).trans (w.trans (General.fine_pos hg).symm)

def dom {M : PM} (T : Set M.Hist) (D : Domain M) : Domain (keep M T) where
  good X ω G := D.good X ω.1 G
  balanced := D.balanced
  empty := D.empty
  sub b u := D.sub b u

abbrev Free (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] : General.chosen g d J → Prop :=
  fun z => z.1 ∈ General.chosen 0 d J

abbrev base (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) :=
  dom (General.chosen g d J) (model d J P hor)

abbrev work (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) :=
  CYK.narrow (base g d J P hor) (Free g d J)

theorem stable (hg : g ≠ 0) {R : ℝ} (u : Stable (model d J P hor) g R) :
    Stable (base g d J P hor) g R := by
  have h := cover_at hg 1 d J P hor
  refine ⟨u.nT,?_,?_⟩
  · intro x Q ω G A q w o a b
    exact u.tests (ω:=ω.1) ⟨q.s1,q.s2,q.sub,q.deep⟩ w o a b
  intro x Q ω G A q w o a
  exact FH.RiskH.Cycle.coupled h.ms (h.ker_ae (h.take Q ω.1 G ω.2) _ _)
    (u.couple (ω:=ω.1) ⟨q.s1,q.s2,q.sub,q.deep⟩ w o a)

theorem stay (hg : g ≠ 0) (Q : (pmC d J P hor).Cb) (ω : General.chosen g d J)
    (h : Free g d J ω) (G A : ML (pmC d J P hor)) :
    ∀ᵐ z ∂(keep (pmC d J P hor) (General.chosen g d J)).ker 0 Q A
      ((keep (pmC d J P hor) (General.chosen g d J)).ext Q ω G), Free g d J z :=
  CYK.stays (cover_at hg 0 d J P hor) (General.cover 0 d J P hor) (fun _ h => fine_zero h g) Q ω h G A

variable (p : PairP (work g d J P hor) δ y (pot (General.chosen g d J) U) (pot (General.chosen g d J) V))

def bill (X : Finset Cell) (i : U.ι) : ℝ :=
  if fits d J X ∧ hul (U.sup i) = img d J X then p.b i else 0

theorem bill_le (X : Finset Cell) (i : U.ι) :
    0 ≤ bill p X i ∧ bill p X i ≤ p.b i := by
  unfold bill;split <;> exact ⟨by first | exact p.nonneg i | exact le_rfl,
    by first | exact p.nonneg i | exact le_rfl⟩

theorem bills (X : Finset Cell) : Summable (bill p X) :=
  Summable.of_nonneg_of_le (fun i => (bill_le p X i).1) (fun i => (bill_le p X i).2) p.sum

theorem localBound :
    LocalBound ((d:ℝ)*d*J*δ) (fun X => ∑' i, bill p X i) := by
  refine ⟨fun X => tsum_nonneg fun i => (bill_le p X i).1,?_⟩
  intro z S e
  have a : ∀ i, ∑ X ∈ S, bill p X i ≤ (d:ℝ)*d*J*p.b i := by
    intro i
    unfold bill
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast fib_card S z e (hul (U.sup i))) (p.nonneg i)
  have h := summable_sum (f := fun X => bill p X) (s:=S) (fun X _ => bills p X)
  rw [←Summable.tsum_finsetSum (fun X _ => bills p X)]
  refine (h.tsum_le_tsum a (p.sum.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left p.bound (by positivity)


local notation "S" => General.chosen g d J

theorem read (p : PairP (work g d J P hor) δ y (pot S U) (pot S V))
    (lu : Inset.ULocal S agB U) (lv : Inset.ULocal (General.chosen 0 d J) agB V)
    (hd : 16 ≤ d) (hJ : 16 ≤ J) (k : fits d J X) (r : Clean X H A)
    {h : HB d J} (sh : Shw (chartCells d J X) (H.shift (sA d X) (sT J X)) h) :
    |(∑' i, evalTerm U X A y h i) - ∑' i, evalTerm V X A y h i| ≤ ∑' i, bill p X i := by
  let e : U.ι ≃ V.ι := p.e
  rw [←e.tsum_eq (evalTerm V X A y h),←Real.norm_eq_abs]
  refine series (bills p X) fun i => ?_
  have he : U.sup i = V.sup (e i) := p.S i
  unfold evalTerm bill
  simp only [←he,k,true_and]
  split
  next q =>
    let ν := Inset.rep (U.sup i) h
    have h0 : ν ∈ General.chosen 0 d J := General.fine_rep (General.fineOn_show
      (fun z hz => (k.2 z hz).2) (fun p => r.1 (General.pin_shift _ _ p.2)) sh
      (show hul (U.sup i) ⊆ img d J X from q.le))
    have hs : ν ∈ S := fine_zero h0 g
    have ha : agB (U.sup i) h ν := Inset.agree _ _
    rw [Real.norm_eq_abs,←Complex.sub_re,lu i h ν hs ha,
      lv (e i) h ν h0 (he ▸ ha)]
    exact (Complex.abs_re_le_norm _).trans
      (p.val i ⟨ν,hs⟩ _ (fun off => ⟨regular (regular_view r k q hd hJ sh off),h0⟩))
  rw [sub_zero,norm_zero]

local notation "P₁" => Pm' D₀ F q μ m
theorem read_prefix (p : PairP (work g d J P₁ hor) δ y
      (pot S (R6.stB D₀ b cst F q μ m d J hor g k).1)
      (pot S (R6.stB D₀ b cst F q μ m d J hor 0 k).1))
    (lu : Inset.ULocal S agB (R6.stB D₀ b cst F q μ m d J hor g k).1)
    (lv : Inset.ULocal (General.chosen 0 d J) agB (R6.stB D₀ b cst F q μ m d J hor 0 k).1)
    (hd : 16 ≤ d) (hJ : 16 ≤ J) (f : FHG.Fld) (hf : f.hor = hor) (hy : FH.W.cx f = y) :
    Delta ((d:ℝ)*d*J*δ) (R6.prefTB D₀ b cst F q μ m d J k f g)
      (R6.prefTB D₀ b cst F q μ m d J k f 0) := by
  refine ⟨_,localBound p,?_⟩
  intro X H A r
  have z : 0 ≤ ∑' i, bill p X i := tsum_nonneg fun i => (bill_le p X i).1
  simp only [R6.prefTB,r.1,and_false,↓reduceIte,hf,hy]
  split
  next u =>
    unfold R6.valB
    split
    next sh => exact read p lu lv hd hJ u r sh.choose_spec
    simpa using z
  simpa using z


def initial {D₀ : Local} (b : SBas D₀) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (κ g : ℝ) (y : Fld) (h : 0 ≤ g) :
    PairF (work g d J P hor) g y (fam (General.chosen g d J) (famC (F0B b ε P hor d J κ g)))
      (fam (General.chosen g d J) (famC (F0B b ε P hor d J κ 0))) where
  e := Equiv.refl _
  lab i := by
    haveI : IsProbabilityMeasure ((fam (General.chosen g d J) (famC (F0B b ε P hor d J κ g))).lab i).π₀ :=
      F0B_prob b ε P hor d J κ g i
    refine ⟨rfl,rfl,rfl,ENNReal.toReal_nonneg,Eq,Equiv.refl Empty,?_,
      ⟨fun k => Empty.elim k,fun k => Empty.elim k,fun k => Empty.elim k⟩,?_⟩
    · exact law_diag (ae_of_all _ fun _ => rfl)
    rintro θ _ rfl
    refine ⟨rfl,fun s _ _ ω G _ _ => ?_⟩
    let v := ((famC (F0B b ε P hor d J κ g)).lab i).f ω.1 G θ s y
    change ‖v-v‖ ≤ _
    rw [sub_self,norm_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) h)



local notation "c" => cq cst F q
local notation "Ω" => work g d J P₁ hor
local notation "Fg" => famC (F0B b q.ε P₁ hor d J (Cst.κ c) g)
local notation "Fz" => famC (F0B b q.ε P₁ hor d J (Cst.κ c) 0)


local notation "S₀" => General.chosen 0 d J
local notation "Ωg" => base g d J P₁ hor
local notation "Ωz" => base 0 d J P₁ hor

theorem finite (hg : g ≠ 0) (hd : 16 ≤ d) (hJ : 16 ≤ J) (g0 : 0 ≤ g)
    (f : FHG.Fld) (hf : f.hor = hor)
    (fr : ∀ i < k, Frame Ωg g g B (Cst.Rj c q.R₀ i) (Cst.eps c q.R₀ i) (FH.W.cx f))
    (s : ∀ i < k, Ready Ωg c q.R₀ B (FH.W.cx f) (fam S Fg) i)
    (z : ∀ i < k, Ready Ωz c q.R₀ B (FH.W.cx f) (fam S₀ Fz) i)
    (lu : Inset.ULocal S agB (R6.stB D₀ b cst F q μ m d J hor g k).1)
    (lv : Inset.ULocal S₀ agB (R6.stB D₀ b cst F q μ m d J hor 0 k).1) :
    Delta ((d:ℝ)*d*J*fee B g (16*k)) (R6.prefTB D₀ b cst F q μ m d J k f g)
      (R6.prefTB D₀ b cst F q μ m d J k f 0) := by
  have cT := cover_at hg 0 d J P₁ hor
  have cS := General.cover 0 d J P₁ hor
  have z₀ : ∀ i < k, CYK.Ready₀ (Free g d J) Ω c q.R₀ B (FH.W.cx f) (fam S Fz) i := by
    intro i hi
    have h := z i hi
    unfold Ready at h
    rw [cS.stage] at h
    unfold CYK.Ready₀
    rw [cT.stage]
    exact CYK.lift cT cS (fun _ h => fine_zero h g) (fun _ h => h) h
  have z' := CYK.iteration g0 (initial b q.ε P₁ hor d J (Cst.κ c) g (FH.W.cx f) g0)
    (fun i hi => CYK.Frame.narrow (fr i hi) fun _ h G A => stay hg _ _ h G A)
    (fun i hi => CYK.Side.narrow (s i hi)) z₀ (fun h => h.2)
    (fun i hi => fun _ h G A => stay hg _ _ h G A)
  have h := General.cover g d J P₁ hor
  unfold StagePair at z'
  rw [h.stage,cT.stage] at z'
  obtain ⟨⟨p⟩,_⟩ := z'
  exact read_prefix (D₀:=D₀) (b:=b) (cst:=cst) (F:=F) (q:=q) (μ:=μ) (m:=m)
    (k:=k) p lu lv hd hJ f hf rfl

/-- At g = 0 both prefixes are the same. -/
theorem same (Φ : FHG.MPot) {δ : ℝ} (h : 0 ≤ δ) : Delta δ Φ Φ :=
  ⟨fun _ => 0,⟨fun _ => le_rfl,fun _ _ _ => by simpa using h⟩,fun _ _ _ _ => by simp⟩

end FH.RiskH.NP.Cycle
#print axioms FH.RiskH.NP.Cycle.finite
