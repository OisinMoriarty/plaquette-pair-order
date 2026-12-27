/-
A completion consists of two ordered classes of new events. The lateral class lies in the complementary region. The final class lies wholly in the temporal seam.
-/
import FH.RS16_Peel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

def cost (P : Params) (D Cq Ce h : ℝ) (d n : ℕ) : ℝ :=
  ((5*n:ℕ)*h + sideCharge P D Cq Ce) +
  ((5*(grid d).card:ℕ)*h + (5*(grid d).card:ℕ)*Rate P (5*(grid d).card))

structure Active (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent) (w v : Word) : Prop
    extends Cross Q ts ev where
  time : ct ∈ simplex Q m
  inside : ∀ i, (ce i).ok Q.sites
  fresh : ∀ i, ct i ∉ Set.range ts
  live : run (allActs ((demands Q true ts ev).map tm) ct ce) w = some v

structure Complete (Q : Box) (d : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent)
    (ot : Fin l → ℝ) (oe : Fin l → FreeEvent)
    (st : Fin k → ℝ) (se : Fin k → FreeEvent) (w v : Word) : Prop
    extends Active Q ts ev ct ce w v, Frame Q d where
  side : ot ∈ Sx 0 Q.t1 l
  sep : ∀ i, ot i ∉ Set.range ts ∪ Set.range ct
  sideOk : ∀ i, (oe i).ok (outside Q d)
  sideLen : l ≤ 5*n
  seam : st ∈ Sx Q.t1 d k
  seamOk : ∀ i, (se i).ok (grid d)
  seamLen : k ≤ 5*(grid d).card
  cycle : run (combined ts ev ct ce ot oe ++ allActs [] st se) w = some w

def finish (G : Config → ℝ≥0∞) (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent)
    (ct : Fin m → ℝ) (ce : Fin m → FreeEvent) :=
  remainder (interior Q) (remainder (lateral Q) G ts ev) ct ce

theorem mm_finish (h : MM G) : MM (finish G Q ts ev ct ce) :=
  mm_rest (mm_rest h (lat_meas _)) (int_meas _)

theorem Complete.payment (h : Complete Q d ts ev ct ce ot oe st se w v)
    (G : Config → ℝ≥0∞) :
    finish G Q ts ev ct ce (ms ot oe + ms st se) =
      G (ms ts ev + (ms ct ce + (ms ot oe + ms st se))) := by
  have oc : ∀ x ∈ ms ot oe, ¬lateral Q x.1 x.2 ∧ ¬interior Q x.1 x.2 :=
    (ms_forall (p := fun t e => ¬lateral Q t e ∧ ¬interior Q t e)).mpr
      (fun i => outer_clean (h.sideOk i))
  have sc : ∀ x ∈ ms st se, Q.t1 < x.1 :=
    (ms_forall (p := fun t _ => Q.t1 < t)).mpr (fun i => (h.seam.2 i).1)
  have ac : ∀ x ∈ ms ot oe + ms st se, ¬lateral Q x.1 x.2 ∧ ¬interior Q x.1 x.2 := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a|a
    · exact oc x a
    exact ⟨fun q => (not_lt_of_ge (sc x a).le) q.1.2,fun q => (not_lt_of_ge (sc x a).le) q.1.2⟩
  have bc : ∀ x ∈ ms ct ce + (ms ot oe + ms st se), ¬lateral Q x.1 x.2 := by
    intro x hx
    rcases Multiset.mem_add.mp hx with a|a
    · exact (ms_forall (ts:=ct) (ev:=ce) (p:=fun t e => ¬lateral Q t e)).mpr
        (fun i => off_lat (h.inside i)) x a
    exact (ac _ a).1
  simp only [finish,remainder,ind_t (fun x hx => (ac x hx).2),ind_t bc,one_mul]

def massA (P : Params) (g : ℝ) (ev : Fin n → FreeEvent) : ℝ≥0∞ :=
  er (∏ i, amplitude P g (ev i))

#print axioms Complete.payment
end FH.RS16
