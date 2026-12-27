/-
Lift the closed reserved boxes and their depth into the actual parent chart.
-/
import FH.Trials_Center
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}

variable {Q : Box}
def near (Q : Box) (u : V3) :=
  |u.1 - (mid Q).1| ≤ Q.L1 / 2 ∧
  |u.2.1 - (mid Q).2.1| ≤ Q.L2 / 2 ∧
  |u.2.2 - (mid Q).2.2| ≤ Q.len / 2

theorem near_in {u : V3} (h : near Q u) : u ∈ Q.gset := by
  unfold near mid at h
  simp only [abs_le] at h
  unfold Box.gset
  simp only [Set.mem_setOf_eq,Box.t1]
  rcases h with ⟨⟨_,_⟩,⟨_,_⟩,⟨_,_⟩⟩
  constructor <;> [linarith; constructor <;> [linarith; constructor <;> [linarith;
    constructor <;> [linarith; constructor <;> linarith]]]]

theorem axis_deep {x z m L p r : ℝ} (h : |cdf p (x-m)| + L ≤ r)
    (hz : |z - (m + cdf p (x-m))| ≤ L) : |z-m| ≤ r := by
  have h1 := le_abs_self (cdf p (x-m))
  have h2 := neg_le_abs (cdf p (x-m))
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp hz]

omit [NeZero d] [NeZero J] in
theorem deep (h : Within Q d J a (Q.s/6)) : Q.gdeep (center Q d J a) (Q.s/6) := by
  intro u hu
  exact near_in ⟨axis_deep h.1 hu.1,axis_deep h.2.1 hu.2.1,axis_deep h.2.2 hu.2.2⟩

theorem axis_unwrap {x z m L R : ℝ} {p : ℕ} [NeZero p] (hL : 2*L ≤ p) (hR : 2*R < p)
    (hx : |cdf p (x-m)| ≤ L/2) (hz : |z - (m + cdf p (x-m))| ≤ R)
    (hc : |cdf p (z-m)| ≤ L/2) : |z-m| ≤ L/2 := by
  have he : z-m = cdf p (z-m) := by
    refine period_unique (J:=p) (x:=z-m) (i:=0) (j:=-round ((z-m)/p)) ?_ ?_ ?_ ?_
    · simp
    · unfold cdf; push_cast; ring
    all_goals linarith [abs_le.mp hx,abs_le.mp hz,abs_le.mp hc]
  exact (congrArg abs he).le.trans hc

theorem inside (hr : 0 ≤ r) (hp : 200 * r ≤ min (d:ℝ) J)
    (hb : ∀ z ∈ Bl (d:=d) (J:=J) a (16*r), V.1.s / 6 ≤ dep V.1 z) :
    FHG.Q3 (center V.1 d J a) (16*r) ⊆ V.1.gset := by
  intro u hu
  have ha := base (by positivity) hb
  have hm := within hu hb
  have drop {x L : ℝ} (h : |x| + V.1.s/6 ≤ L/2) : |x| ≤ L/2 := by linarith [V.2.2.1]
  have hl : 2 * (V.1.L1 : ℝ) ≤ d := by exact_mod_cast V.2.2.2.2.2
  have hl' : 2 * (V.1.L2 : ℝ) ≤ d := by rw [← V.2.1.2.1]; exact hl
  have ht : 2 * V.1.len ≤ J := by rw [V.2.1.2.2.2]; linarith [V.2.2.1,V.2.2.2.2.1]
  have hd : 2 * (16*r) < d := by linarith [(le_min_iff.mp hp).1,dpos (d:=d)]
  have hJ : 2 * (16*r) < J := by linarith [(le_min_iff.mp hp).2,dpos (d:=J)]
  exact near_in ⟨axis_unwrap hl hd (drop ha.1) hu.1 (drop hm.1),
    axis_unwrap hl' hd (drop ha.2.1) hu.2.1 (drop hm.2.1),
    axis_unwrap ht hJ (drop ha.2.2) hu.2.2 (drop hm.2.2)⟩

theorem allowed (h : Input s k hor V e G x ρ) (hc : Scales s) (hp : s.Period k d J) :
    Allowed s V.1 (center V.1 d J ∘ x) ρ := by
  refine ⟨h.rad_ok hc,fun i => ?_,fun i j ne => disj V.1 (h.disj i j ne),fun i => ?_⟩
  · exact inside (by linarith [h.radius hc i]) (h.period hc hp i) (fun z hz => (h.bound i z hz).2)
  · exact deep (base (r:=16*ρ i) (by linarith [h.radius hc i]) (fun z hz => (h.bound i z hz).2))

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.allowed

