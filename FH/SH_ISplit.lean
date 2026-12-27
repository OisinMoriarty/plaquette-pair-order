/-
  Factoring the constant charges from the path integral while retaining the conditional flag probabilities.
-/
import FH.SH_IDensity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

open Classical in
def fee (w : Wit) := er (Real.exp (-(∑ e, if Full w.Q w.G e then (w.G.edge e).charge else 0) +
  (w.Fl.map fun F => F.rho * F.r ^ (3/2:ℝ)).sum))

def votes (rk : RankRule) (c : Case) (w : Wit) (H : ℝ≥0∞) (fl : FreeList) :=
  (w.Fl.map fun F => F.prob rk c.P H (w.h fl)).prod

def bill (Q : Box) (f : FreeList → ℝ≥0∞) :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, f ⟨n,ts,ev⟩

theorem bill_mul (Q : Box) (f : FreeList → ℝ≥0∞) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    bill Q (fun fl => a * f fl) = a * bill Q f := by
  unfold bill
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ev => lintegral_const_mul' _ _ ha

theorem bill_mono {f g : FreeList → ℝ≥0∞} (Q : Box) (h : ∀ fl, f fl ≤ g fl) :
    bill Q f ≤ bill Q g :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => h _

theorem zw_split (rk : RankRule) (c : Case) (w : Wit) (H : ℝ≥0∞) (g : ℝ)
    (f : FreeList → ℝ≥0∞) :
    Zw rk c.P g w.b c.Φ w.ext w.Q w.wall w.G H w.Fl f =
      fee w * bill w.Q (fun fl => value c w g fl * (votes rk c w H fl * f fl)) := by
  simp only [value,mul_assoc,bill_mul _ _ (front_ne_top _ _)]
  rfl

theorem zw_strip (rk : RankRule) (c : Case) (w : Wit) (H : ℝ≥0∞) (g : ℝ)
    (f : FreeList → ℝ≥0∞) :
    Zw rk c.P g w.b c.Φ w.ext w.Q (strip w.wall) w.G H w.Fl f =
      Zw rk c.P g w.b c.Φ w.ext w.Q w.wall w.G H w.Fl f := by
  have hv (F : Flag) (fl : FreeList) :
      F.prob rk c.P H ⟨w.Q,strip w.wall,w.G,fl,false⟩ =
      F.prob rk c.P H ⟨w.Q,w.wall,w.G,fl,false⟩ := by
    have e : candRec rk ⟨w.Q,strip w.wall,w.G,fl,false⟩ =
        candRec rk ⟨w.Q,w.wall,w.G,fl,false⟩ := funext (strip_rec _ _ _ _ _)
    unfold Flag.prob Flag.padm
    rw [e]
  simp only [Zw,ZG,strip_pres,hv]
  rfl

theorem mass_eq (rk : RankRule) (c : Case) (w : Wit) (f : FreeList → ℝ≥0∞) :
    w.mass rk c f =
      fee w * bill w.Q (fun fl => value c w c.g fl * (votes rk c w c.H fl * (w.ev fl * f fl))) :=
  zw_split _ _ _ _ _ _

#print axioms zw_strip
#print axioms mass_eq
end FH.QG.SH.Gauge
