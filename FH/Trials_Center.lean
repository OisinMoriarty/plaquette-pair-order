/-
Continuous geometry of the flag centres. The 1/2 in Bl is exactly enough to
pass between a continuous reserved ball and its nearest refined cells.
-/
import FH.Trials_Reduce
import FH.R6_Bc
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
def mid (Q : Box) : V3 :=
  (Q.x1 + ((Q.L1 : ℝ) - 1) / 2,Q.x2 + ((Q.L2 : ℝ) - 1) / 2,Q.t0 + Q.len / 2)

def center (Q : Box) (d J : ℕ) (a : V3) : V3 := mid Q + rlc Q d J a

theorem nearest (d J : ℕ) [NeZero d] [NeZero J] (a : V3) :
    ∃ z : RC d J, dP d J (pos z) a ≤ 1/2 := by
  let m : Fin 3 → ℤ := fun i => ⌊co a i - hf none i + 1/2⌋
  refine ⟨Lcc d J m none,near_L fun i => ?_⟩
  unfold m
  rw [abs_le]
  have h1 := Int.floor_le (co a i - hf none i + 1/2)
  have h2 := Int.lt_floor_add_one (co a i - hf none i + 1/2)
  constructor <;> linarith

theorem axis_zero {p : ℝ} (hp : 0 < p) (x c : ℝ) :
    |cdf p (c + cdf p (x - c) - x)| ≤ 0 := by
  refine (cdf_min hp _ (-round ((x-c)/p))).trans ?_
  rw [show c + cdf p (x - c) - x - p * (-round ((x - c) / p) : ℤ) = 0 by
    unfold cdf; push_cast; ring,abs_zero]

theorem center_zero (Q : Box) (d J : ℕ) [NeZero d] [NeZero J] (a : V3) :
    dP d J (center Q d J a) a ≤ 0 :=
  max_le (axis_zero dpos _ _) (max_le (axis_zero dpos _ _) (axis_zero dpos _ _))

theorem in_bl {u : V3} (h : u ∈ FHG.Q3 (center Q d J a) r) {z : RC d J}
    (hz : dP d J (pos z) u ≤ 1/2) : z ∈ Bl a r := by
  have hm : dP d J u (center Q d J a) ≤ r :=
    max_le ((cdf_le dpos _).trans h.1)
      (max_le ((cdf_le dpos _).trans h.2.1) ((cdf_le dpos _).trans h.2.2))
  have h1 := dP_tri (d:=d) (J:=J) (pos z) u (center Q d J a)
  have h2 := dP_tri (d:=d) (J:=J) (pos z) (center Q d J a) a
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith [center_zero Q d J a]⟩

theorem disj {t : ℝ} (Q : Box) (h : Disjoint (Bl (d:=d) (J:=J) a r) (Bl b t)) :
    Disjoint (FHG.Q3 (center Q d J a) r) (FHG.Q3 (center Q d J b) t) := by
  refine Set.disjoint_left.mpr fun u hu hv => ?_
  obtain ⟨z,hz⟩ := nearest d J u
  exact Finset.disjoint_left.mp h (in_bl hu hz) (in_bl hv hz)

def Within (Q : Box) (d J : ℕ) (u : V3) (L : ℝ) :=
  |(rlc Q d J u).1| + L ≤ Q.L1 / 2 ∧
  |(rlc Q d J u).2.1| + L ≤ Q.L2 / 2 ∧
  |(rlc Q d J u).2.2| + L ≤ Q.len / 2

theorem of_near {u : V3} {z : RC d J} (hz : dP d J (pos z) u ≤ 1/2)
    (he : Q.s / 6 ≤ dep Q z) : Within Q d J u (Q.s / 6) := by
  unfold dep at he
  simp only [rlc] at he
  rw [le_sub_iff_add_le,le_min_iff,le_min_iff] at he
  have hh := hz
  unfold dP at hh
  rw [max_le_iff,max_le_iff] at hh
  have pass {p : ℝ} (hp : 0 < p) {v w t B : ℝ}
      (h1 : |cdf p (v - w)| ≤ 1/2) (h2 : Q.s/6 + 1/2 ≤ B - |cdf p (v-t)|) :
      |cdf p (w - t)| + Q.s / 6 ≤ B := by
    have hn := cdf_tri hp (w-v) (v-t)
    rw [sub_add_sub_cancel] at hn
    have hl : |cdf p (w-v)| = |cdf p (v-w)| := by rw [← cdf_symm hp,neg_sub]
    linarith
  exact ⟨pass dpos hh.1 he.1,pass dpos hh.2.1 he.2.1,pass dpos hh.2.2 he.2.2⟩

theorem within {u : V3} (h : u ∈ FHG.Q3 (center Q d J a) r)
    (hb : ∀ z ∈ Bl (d:=d) (J:=J) a r, Q.s / 6 ≤ dep Q z) :
    Within Q d J u (Q.s / 6) := by
  obtain ⟨z,hz⟩ := nearest d J u
  exact of_near hz (hb z (in_bl h hz))

theorem base (hr : 0 ≤ r) (hb : ∀ z ∈ Bl (d:=d) (J:=J) a r, Q.s / 6 ≤ dep Q z) :
    Within Q d J a (Q.s/6) := by
  obtain ⟨z,hz⟩ := nearest d J a
  exact of_near hz (hb z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by linarith⟩))

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.within

