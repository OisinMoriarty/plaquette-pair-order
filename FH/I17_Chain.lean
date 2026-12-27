/- Localization on square neighborhoods. An ordinary action cannot start on an immobile word. -/
import FH.DT_Checker
import FH.I17_Region
import FH.Cn17_Prefix
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}

def Near (x y : Site) (n : ℕ) : Prop :=
  (x.1 - y.1).natAbs ≤ n ∧ (x.2 - y.2).natAbs ≤ n

theorem Near.self (x : Site) (n : ℕ) : Near x x n := by simp [Near]

theorem Near.symm (h : Near x y n) : Near y x n := by
  unfold Near at *
  omega

theorem Near.mono (h : Near x y n) (e : n ≤ m) : Near x y m :=
  ⟨h.1.trans e,h.2.trans e⟩

theorem Near.trans (h : Near x y n) (h' : Near y z m) : Near x z (n+m) := by
  unfold Near at *
  omega

theorem Near.zero (h : Near x y 0) : x = y := by
  unfold Near at h
  exact Prod.ext (by omega) (by omega)

theorem Near.adj (h : adjacent x y) : Near x y 1 := by
  unfold Near adjacent at *
  omega

def touches (x : Site) (r : ℕ) (e : Timed) := ∃ u ∈ e.us, Near x u.x r

theorem touches.mono (h : touches x r e) (a : r ≤ m) : touches x m e := by
  obtain ⟨u,p,a'⟩ := h
  exact ⟨u,p,a'.mono a⟩

def Move (e : Timed) := ∃ (x y : Site) (a b a' b' : Letter),
  adjacent x y ∧ ordMove a b a' b' = true ∧ e.us = [⟨x,a,a'⟩,⟨y,b,b'⟩]

def locked (w₀ : Word) (x : Site) (r : ℕ) : Prop :=
  ∀ y z, Near x y r → Near x z r → adjacent y z → ∀ a b, ordMove (w₀ y) (w₀ z) a b = false

theorem lock (h : ¬ Mobile R₀ w₀) (hs : ∀ y, Near x y r → y ∈ R₀) : locked w₀ x r :=
  fun y z u v hz => DT.Squares.blocked (DT.Squares.alt.mpr h) (hs y u) (hs z v) hz

theorem lock_stop (h : Move e) (v : runUnits e.us w₀ = some w₁)
    (s : locked w₀ x (r+1)) : ¬ touches x r e := by
  obtain ⟨y,z,a,b,a',b',had,m,o⟩ := h
  have ne : z ≠ y := by
    rintro rfl
    simp [adjacent] at had
  rw [o] at v
  simp only [runUnits,Unit1.app] at v
  split_ifs at v with u
  swap
  · contradiction
  simp only [Option.bind_some,Function.update_of_ne ne] at v
  split_ifs at v with f
  swap
  · contradiction
  rintro ⟨p,hp,hn⟩
  have t := Near.adj had
  rw [o] at hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  have h₂ : Near x y (r+1) ∧ Near x z (r+1) := by
    rcases hp with rfl|rfl
    · exact ⟨hn.mono (Nat.le_succ _),hn.trans t⟩
    · exact ⟨hn.trans t.symm,hn.mono (Nat.le_succ _)⟩
  have k := s y z h₂.1 h₂.2 had a' b'
  rw [u,f,m] at k
  contradiction

#print axioms lock_stop
end FH.I17
