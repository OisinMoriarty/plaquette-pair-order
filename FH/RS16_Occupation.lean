/-
Particle and vacancy bounds imply that the slope and centering cost only a surface term.
-/
import FH.RS16_Observable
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

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

variable {i : ℕ} {bt : Fin i → ℝ} {be : Fin i → FreeEvent}

open FHG

theorem Frame.vol (f : Frame Q d) :
    |(tbox d d).vol - Q.vol| ≤ 1536*(d:ℝ)^2 := by
  have hd : 0 < d := lt_of_lt_of_le (by decide) f.hd
  have h : (tbox d d).vol = (d:ℝ)^3 := by simp [tbox,Box.vol,hd];ring
  rw [h,Box.vol,f.cube,← f.square,f.width,abs_le]
  push_cast
  constructor <;> nlinarith [sq_nonneg (Q.L1:ℝ)]

theorem Complete.occupation (c : Complete Q d ts ev ct ce ot oe st se w v)
    (mono : StrictMono bt) (j : ms bt be = allEv ts ev ct ce ot oe st se) :
    |(FH.P.TH d d (perW (pick d w)) bt be).occ - FH.occupation Q w (insideList Q ts ev ct ce)| ≤
      3072*(d:ℝ)^2 := by
  have hd := c.toFrame.hd
  have e := (read_grid hd (c.periodic mono j) (c.in_grid j).1).2.1
  have lo : (tbox d d).t0 ≤ Q.t0 := by change 0 ≤ Q.t0;rw [c.t];norm_num
  have hi : Q.t1 ≤ (tbox d d).t1 := by
    rw [show (tbox d d).t1 = d by simp [tbox,Box.t1,show 0 < d by omega]]
    linarith [c.toFrame.hi]
  have m : ∀ a b : ℝ, (∀ α : Letter, 0 ≤ a+b*α.n) →
      a * Q.vol + b * FH.occupation Q w (insideList Q ts ev ct ce) ≤
      a * (tbox d d).vol + b * FH.occupation (tbox d d) (perW (pick d w)) (b0 bt be) :=
    fun _ _ pos => obs_restrict pos c.toFrame.sub lo hi (fun _ ht _ hx => (c.letter mono j hx ht.2.le).symm)
  have u := m 0 1 (fun α => by cases α <;> norm_num [Letter.n])
  have t := m 2 (-1) (fun α => by cases α <;> norm_num [Letter.n])
  have l := (abs_le.mp c.toFrame.vol).2
  rw [←e,abs_le]
  constructor <;> linarith [sq_nonneg (d:ℝ)]

#print axioms Complete.occupation
end FH.RS16
