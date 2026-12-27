/-
Candidate corners lie on the exact lattice. Integer foot registration follows from the half-open tile convention.
-/
import FH.AE_Strip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

structure AtPhase (ph : Phase) (u : ℝ) (Q : Box) : Prop where
  phase : Q.ph = ph
  l1 : Q.L1 = Lof u
  l2 : Q.L2 = Lof u
  time : Q.len = u
  x1 : (b₀:ℤ) ∣ Q.x1-ph.o.1
  x2 : (b₀:ℤ) ∣ Q.x2-ph.o.2

theorem phase_box (ph : Phase) (x : V3) (hu : 0 < u) (v : V3) :
    AtPhase ph u (cand ph x u v) := by
  have rd : ∀ o b a, (b₀:ℤ) ∣ rndR o b a - o := by
    intro o b a;unfold rndR;split <;> rw [add_sub_cancel_left] <;> exact dvd_mul_right _ _
  exact ⟨rfl,rfl,rfl,if_pos hu,rd _ _ _,rd _ _ _⟩

theorem grid_half (x a b : ℤ) :
    (x:ℝ) ∈ Set.Ico (a:ℝ) (b:ℝ) ↔ (x:ℝ)+1/2 ∈ Set.Ico (a:ℝ) (b:ℝ) := by
  simp only [Set.mem_Ico]
  constructor
  · rintro ⟨l,h⟩
    have i : x < b := by exact_mod_cast h
    have j : (x:ℝ)+1 ≤ b := by exact_mod_cast (show x+1 ≤ b by omega)
    constructor <;> linarith
  rintro ⟨l,h⟩
  have i : a < x+1 := by exact_mod_cast (show (a:ℝ) < x+1 by linarith)
  exact ⟨by exact_mod_cast (show a ≤ x by omega),by linarith⟩

theorem foot_from_geo {W : Panel}
    (geo : ∀ z, tang T.f z ∈ T.region Q ↔ hit W Q z) :
    ∀ x t, faceFoot T.f x t ∈ T.region Q ↔ hit W Q (st x t) := by
  intro x t
  rw [← geo]
  have h1 (i : ℤ) (j k : ℕ) : (i:ℝ) ∈ ivl1 Q j k ↔ (i:ℝ)+1/2 ∈ ivl1 Q j k :=
    grid_half i _ _
  have h2 (i : ℤ) (j k : ℕ) : (i:ℝ) ∈ ivl2 Q j k ↔ (i:ℝ)+1/2 ∈ ivl2 Q j k :=
    grid_half i _ _
  obtain ⟨f,j,k,l⟩ := T
  cases f <;> simp only [st,faceFoot,tang,Tile.region,Set.mem_prod,h1,h2]

theorem at_time (a : AtPhase ph u Q) (j k : ℕ)
    (t : W.t = u * k / 2^j) (dt : W.dt = u / 2^j) (s : ℝ) :
    s ∈ ivlt Q j k ↔ rt W Q s := by
  rw [ivlt,rt,t,dt,Set.mem_Ico,tplane,tplane,a.time]
  push_cast
  rw [mul_add,add_div,mul_one,add_assoc]
#print axioms phase_box
#print axioms foot_from_geo
end FH.QG.SH.MF.Tr.R12
