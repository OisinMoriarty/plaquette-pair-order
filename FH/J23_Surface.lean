/- The exceptional probabilities for coarse tiles and Test 6. -/
import FH.J23_Split
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J23
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.J22
open FH.J21 (levels)
open FH.J14 (Sample)
variable {Φ : MPot}

variable {q : Slot} {U : ℝ}

open FH.HX.Sh (ind_t ind_f ind_le ind_meas)
variable {G : ℕ → V3_D → ℝ} {Y : V3_D → ℝ} {L : ℕ}


def Coarse (R : Run A P₀ c) (cp : ℕ) (z v : V3_D) (k : ℕ) (hk : 5 ≤ k) (ω : ℝ) :=
  ∀ L : ℕ, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (over S.P a ω v Q k hk cp lam o
        (Finset.range L)) (er (1/64))

def Test6 (R : Run A P₀ c) (cp : ℕ) (z : V3_D) (k : ℕ) (hk : 5 ≤ k) :=
  ∀ᶠ j in atTop, ∀ᶠ n in atTop,
    let S := R.S n; let D := R.D n; let Q := Qj D j; let a := aR S.P D
    ∀ lam, Best S c.str Q (a • z) lam → ∀ o : Site,
      J12.Cost S (a • z) Q lam (fail6 S.P a Q k hk lam cp o) (er (1/32))

lemma tails [FHGR.U.Item3] {C₁ C₂ : ℝ}
    (hμ : 0 ≤ c.cμ) (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16)
    (p4 : FH.KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (lim : Density R G Y) (cp' : (cp:ℝ) = c.cP) (hk : 5 ≤ k)
    (free : FH.QG.SH.Avg.FreeTrace P₀ c) (z v : V3_D) (hw : 0 < ω) :
    ∃ L, Tail R cp z v k hk ω L := by
  obtain ⟨U,u,r⟩ := uniform hμ h0 h16 p4 sn lim cp' hk free z
  obtain ⟨L,l⟩ := tail_ev R k (show 0 ≤ factor U v by unfold factor;positivity)
    (show 0 < ω/128 by positivity)
  refine ⟨L,?_⟩
  filter_upwards [r] with j x
  filter_upwards [x,l j] with n x y
  intro S D Q a lam h o
  exact half (x lam h) hw o v y

lemma surf (sn : ∀ᶠ n in atTop, ∃ Φ, FH.KQ.Sup (R.S n) Φ)
    (hw : 0 < ω) (e : Coarse R cp z v k hk ω)
    (t : Test6 R cp z k hk) (p : Tail R cp z v k hk ω L) : J21.Surf R cp z v k hk ω := by
  filter_upwards [e L,t,p] with j c₁ c₂ c₃
  filter_upwards [sn,c₁,c₂,c₃,(J16.side_growth R j).eventually (eventually_gt_atTop (0:ℝ))]
    with n sup g h r d
  intro S D Q a lam m o
  obtain ⟨Φ,y⟩ := sup
  refine (((g lam m o).add (r lam m o) y (fun i t _ => over_meas _ _ _ _ _ _ _ _ _ _ _ i t)).add
    (h lam m o) y (fun i t _ n ev => (over_meas _ _ _ _ _ _ _ _ _ _ _ i t n ev).add
      (over_meas _ _ _ _ _ _ _ _ _ _ _ i t n ev))).mono (fun _ _ _ =>
      J11.hist_mono fun _ => pt S.P a ω v Q k hk cp lam o L _ _ _ d hw) ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

end FH.J23
#print axioms FH.J23.tails
#print axioms FH.J23.surf
