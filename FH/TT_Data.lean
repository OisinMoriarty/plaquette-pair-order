/-
TT: the form of FH/Clip_NeedShift (NeedAt) for general data. RiskH.Clip.NeedShift as defined there has
no hypothesis D.Good and asks for both axes (see FH/RQ_Shift). Proved here: NeedAt from D.Good, a lower
bound of the first radius and the structural invariants of the stages; for the other axis also Axis.Ready.
-/
import FH.TT_Stage
import FH.RQ_Shift
open MeasureTheory FH.C FH.PA FH.PB
noncomputable section
namespace FH.TT
open FH.R6 FH.CN FH.RiskH Classical
open FH.R6.CN (Data cx_zero)
open FH.CY.GT (Tiny projection flat classValue)

/-- structural invariants of the earlier stages (FH.CN.sinvC gives them for large first radius) -/
def Inv (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  ∀ i < k, SInv (s.S d J hor i).1 (s.S d J hor i).2 (s.R i) (2^i)

theorem need_at {s : Data} (hD : s.D.Good) (r0 : 3000 ≤ s.q.R₀) (hv : s.Valid) {k d J : ℕ} [NeZero d] [NeZero J]
    (hp : s.Period k d J) (inv : Inv s k d J true) : Clip.NeedAt s k d J true := by
  intro X h ω tiny hf pin ex cl L
  rw [← hv.rep k d J hp]
  have v : s.ΦT d J k X h [] = classValue (s.S d J true k).1 ex.choose ∅ 0 (img d J X) := by
    unfold Data.ΦT FH.R6.prefTB FH.R6.valB
    rw [if_neg pin,if_pos hf]
    erw [dif_pos ex]
    rw [Edge.no_marks,cx_zero]
    rfl
  rw [v]
  change _ = classValue (s.S d J true k).1 ω ∅ 0 (projection d J X)
  have mo : ∀ i j, i ≤ j → s.R i ≤ s.R j := fun i j => Rj_mon hv.hc hv.h1
  have z0 : s.R 0 = s.q.R₀ := by simp [Data.R,Cst.Rj]
  have low : ∀ i, 3000 ≤ s.R i := fun i => r0.trans (z0 ▸ mo 0 i (Nat.zero_le _))
  have hd := hp.hd
  have hJ := hp.hJ
  have lk := low k
  rcases k with _ | k
  · haveI : IsEmpty (s.S d J true 0).1.ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty.trans tsum_empty.symm
  have rk := low k
  have mk := mo k (k+1) (Nat.le_succ k)
  have big : ∀ u, ∃ i, i < k+1 ∧ ∃ b', (s.S d J true (k+1)).1.sup u = Bl b' (4*s.R i) := by
    intro u
    obtain ⟨i,hi,b',e⟩ := FH.CN.sup_ball s.c s.q.R₀ (s.initial d J true) (k+1) u
    exact ⟨i,hi,b',e⟩
  by_cases small : (cdiam X:ℝ) ≤ 9*s.R k
  · exact (core (b:=s.b) (ε:=s.q.ε) (P:=s.P) (hor:=true) (κ:=s.c.κ) (g:=s.g) (R₁:=3000) (R₂:=s.R k)
      (R₀:=s.q.R₀) (C:=s.c) (k:=k+1) hD le_rfl (le_min (by linarith) (by linarith))
      (fun i hi => ⟨low i,mo i k (by omega),by have := low i; linarith⟩) inv 0
      (by exact_mod_cast (show (4:ℝ) ≤ J by linarith)) hf (by linarith) (by linarith) cl L ex.choose_spec).symm
  · have a : classValue (s.S d J true (k+1)).1 ω ∅ 0 (projection d J X) = 0 := by
      refine (tsum_congr fun u => if_neg fun hu => small ?_).trans tsum_zero
      obtain ⟨i,hi,b',e⟩ := big u
      rw [e] at hu
      have a1 := low i
      have a2 := mo i (k+1) hi.le
      exact (flat tiny hu (by linarith) (by linarith)).trans (by linarith [mo i k (by omega)])
    have c : classValue (s.S d J true (k+1)).1 ex.choose ∅ 0 (img d J X) = 0 := by
      refine (tsum_congr fun u => if_neg fun hu => small ?_).trans tsum_zero
      obtain ⟨i,hi,b',e⟩ := big u
      rw [e] at hu
      have a1 := low i
      have a2 := mo i (k+1) hi.le
      exact (FH.CN.wid hf hu (by linarith) (by linarith) (by linarith)).trans (by linarith [mo i k (by omega)])
    rw [a,c]

/-- the invariants hold when the first radius is above a threshold that depends only on the constants -/
theorem inv_of (c : Cst) (ok : c.Ok) (cv : 256 ≤ c.Cv) : ∃ R₁ : ℝ, ∀ s : Data, s.c = c → s.D.Good →
    0 < s.q.ε → R₁ ≤ s.q.R₀ → ∀ (k d J : ℕ) [NeZero d] [NeZero J], s.Period k d J → Inv s k d J true := by
  obtain ⟨R₁,_,h⟩ := FH.CN.sinvC c ok cv
  refine ⟨max 2800 R₁,?_⟩
  rintro s rfl hD e0 hr k d J _ _ hp i _
  have r28 := (le_max_left _ _).trans hr
  have a : (2800:ℝ) ≤ s.R k := by
    have := Rj_mon ok (by linarith : 1 ≤ s.q.R₀) (Nat.zero_le k)
    refine r28.trans (le_trans ?_ this)
    simp [Cst.Rj]
  have hd := hp.hd
  have κ0 : 0 ≤ s.c.κ := by have := ok.k; have := le_max_right s.c.Ccl 0; linarith
  have F := fun a => FH.CN.fam0 (J:=J) hD s.b e0 s.P true hp.ed (by exact_mod_cast (show (4:ℝ) ≤ d by linarith)) s.c κ0 s.g r28 a
  exact h s.q.R₀ ((le_max_right _ _).trans hr) d J s.P true s.g _ (fun a => (F a).1) (fun a => (F a).2) i

/-- both axes -/
theorem need_data {s : Data} (hD : s.D.Good) (r0 : 3000 ≤ s.q.R₀) (r : Axis.Ready s.b s.cst s.F s.q s.μ s.m)
    (inv : ∀ (k d J : ℕ) [NeZero d] [NeZero J], s.Period k d J → Inv s k d J true) : Clip.NeedShift s := by
  intro k d J _ _ hor hv hp
  have a : (3000:ℝ) ≤ s.R k := by
    have := Rj_mon hv.hc hv.h1 (Nat.zero_le k)
    refine r0.trans (le_trans ?_ this)
    simp [Cst.Rj]
  have := hp.hd
  exact RQ.need_axis r hp.ed (by exact_mod_cast (show (4:ℝ) ≤ d by linarith)) true hor
    (need_at hD r0 hv hp (inv k d J hp))
end FH.TT
#print axioms FH.TT.need_at
#print axioms FH.TT.need_data
