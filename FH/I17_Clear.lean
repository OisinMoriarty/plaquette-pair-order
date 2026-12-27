/- Uncrowded ordinary events in the relevant strip certify the one-tick bound. -/
import FH.I17_Window
import FH.I17_Neighbors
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
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}

def normal (n : ℕ) (fl : FreeList) (i : Fin fl.1) :=
  (fl.2.2 i).isPin = false ∧
    Short17.count n fl (Short17.block n (anchor (fl.2.2 i)) (fl.2.1 i)) ≤ n/64

structure Clear (n : ℕ) (x : Site) (r : ℕ) (t u : ℝ) (l : List Timed) (fl : FreeList) : Prop where
  pres : ∀ e ∈ l, t < e.t → e.t ≤ u → ¬ touches x r e
  free : ∀ i, t < fl.2.1 i → fl.2.1 i ≤ u → Near x (anchor (fl.2.2 i)) r → normal n fl i

theorem adj_nbr (x : Site) (o : Bool) : adjacent x (nbr x o) := by
  cases o <;> simp [nbr,adjacent]

theorem nearAnchor {i : Fin fl.1} (h : touches x d (freeAt fl i)) :
    Near x (anchor (fl.2.2 i)) (d+1) := by
  obtain ⟨a,ha,h⟩ := h
  simp only [freeAt] at ha
  cases he : fl.2.2 i with
  | pin => rw [he,FreeEvent.units,List.mem_singleton] at ha;subst a;exact h.mono (by omega)
  | move y o =>
    simp only [he,FreeEvent.units,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl
    · exact h.trans (Near.adj (adj_nbr y o))
    exact h.mono (by omega)

theorem voluntary {i : Fin fl.1} (h : (fl.2.2 i).ok R₀)
    (o : normal n fl i) : Move (freeAt fl i) := by
  obtain ⟨k,-⟩ := o
  unfold Move freeAt
  cases he : fl.2.2 i with
  | pin => simp [he,FreeEvent.isPin] at k
  | move y o a b a' b' =>
    rw [he] at h
    exact ⟨y,nbr y o,a,b,a',b',adj_nbr y o,h.2.2,rfl⟩

theorem Clear.quiet (h : Clear n x r t u l fl) (a : d+n+1 ≤ r) (hn : 0 < n)
    (legal : ∀ i, (fl.2.2 i).ok R₀) : Quiet x d n (clock n) (window (path l fl) t u) := by
  intro y hy
  have pre : ∀ e ∈ l, t < e.t → e.t ≤ u → ¬ touches y n e := by
    rintro e he t₁ t₂ ⟨p,hp,k⟩
    exact h.pres e he t₁ t₂ ⟨p,hp,(hy.trans k).mono (by omega)⟩
  have ok (i : Fin fl.1) (h₁ : t < (freeAt fl i).t) (h₂ : (freeAt fl i).t ≤ u)
      (v : touches y n (freeAt fl i)) :=
    h.free i h₁ h₂ ((hy.trans (nearAnchor v)).mono (by omega))
  refine ⟨?_,?_⟩
  · intro e he p
    obtain ⟨he,t₁,t₂⟩ := mem_window.mp he
    rcases path_mem.mp he with z|⟨i,rfl⟩
    · exact (pre e z t₁ t₂ p).elim
    exact voluntary (legal i) (ok i t₁ t₂ p)
  intro L v j hv
  refine (window_count v hv pre).trans (block_count (x:=y) (j:=j) hn ?_)
  intro i hi
  obtain ⟨t₁,t₂,b,s⟩ := (Finset.mem_filter.mp hi).2
  exact ⟨(ok i t₁ t₂ s).1,nearAnchor s,b,(ok i t₁ t₂ s).2⟩

#print axioms Clear.quiet
end FH.I17
