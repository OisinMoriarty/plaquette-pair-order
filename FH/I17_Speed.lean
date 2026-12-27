/- Finite propagation for the actual sequence of time-ordered matrix units, including ties. -/
import FH.I17_Tick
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

variable {f : ℝ → ℤ}

def Quiet (x : Site) (r d : ℕ) (f : ℝ → ℤ) (l : List Timed) :=
  ∀ y, Near x y r →
    (∀ e ∈ l, touches y d e → Move e) ∧
    ∀ l' : List Timed, l'.Sublist l → ∀ j, (∀ a ∈ l', f a.t = j) → nearCount y d l' ≤ d

theorem Quiet.sub (h : Quiet x r d f l) (p : l'.Sublist l) (b : Near x y n)
    (z₀ : n+m ≤ r) : Quiet y m d f l' := by
  intro z hy
  obtain ⟨v,t⟩ := h z ((b.trans hy).mono z₀)
  exact ⟨fun e he => v e (p.subset he),fun l k => t l (k.trans p)⟩

theorem locked.sub (h : locked w₀ x r) (b : Near x y n)
    (z₀ : n+m ≤ r) : locked w₀ y m :=
  fun _ _ a a' => h _ _ ((b.trans a).mono z₀) ((b.trans a').mono z₀)

theorem pulse_split (h : l.Pairwise fun a b => f a.t ≤ f b.t) (j : ℤ) :
    ∃ A B : List Timed, l = A ++ B ∧ (∀ e ∈ A, f e.t < j) ∧ (∀ e ∈ B, j ≤ f e.t) := by
  induction l with
  | nil => exact ⟨[],[],by simp⟩
  | cons e l ih =>
    rw [List.pairwise_cons] at h
    by_cases k : f e.t < j
    · obtain ⟨A,B,u,v,z⟩ := ih h.2
      exact ⟨e::A,B,by rw [u,List.cons_append],List.forall_mem_cons.mpr ⟨k,v⟩,z⟩
    exact ⟨[],e::l,rfl,by simp,List.forall_mem_cons.mpr
      ⟨le_of_not_gt k,fun a ha => (le_of_not_gt k).trans (h.1 a ha)⟩⟩

theorem pulse (h : l.Pairwise fun a b => f a.t ≤ f b.t)
    (span : ∀ a ∈ l, j ≤ f a.t ∧ f a.t < j+m)
    (v : run l w₀ = some w₁)
    (q : Quiet x (m*d) d f l) (hk : locked w₀ x (m*d)) :
    ∀ e ∈ l, ¬ touches x 0 e := by
  induction m generalizing l w₁ x with
  | zero =>
    intro a ha
    have := span a ha
    omega
  | succ m ih =>
    obtain ⟨A,B,rfl,hA,hB⟩ := pulse_split h (j+m)
    rw [FH.Fin.run_append,Option.bind_eq_some_iff] at v
    obtain ⟨w₂,a,b⟩ := v
    have sub : A.Sublist (A ++ B) := List.sublist_append_left ..
    have sub' : B.Sublist (A ++ B) := List.sublist_append_right ..
    have span₁ := fun e he => And.intro (span e (sub.subset he)).1 (hA e he)
    have span₂ : ∀ e ∈ B, f e.t = j+m := by
      intro e he
      have := span e (sub'.subset he)
      have := hB e he
      omega
    have step : d + m*d ≤ m.succ*d := by rw [Nat.succ_mul,Nat.add_comm]
    have u := fun y (hy : Near x y d) =>
      ih (h.sublist sub) span₁ a (q.sub sub hy step) (hk.sub hy step)
    have keep (y : Site) (hy : Near x y d) : w₂ y = w₀ y :=
      R3.run_off A _ _ (fun e he t ht e' => u y hy e he ⟨t,ht,e'.symm ▸ Near.self y 0⟩) a
    obtain ⟨mv,r⟩ := q x (Near.self x _)
    rw [List.forall_mem_append]
    exact ⟨u x (Near.self x _),tick b (fun e he => mv e (sub'.subset he)) (r B sub' _ span₂)
      le_rfl (hk.shrink ((Nat.le_add_right _ _).trans step) keep)⟩

#print axioms pulse
end FH.I17
