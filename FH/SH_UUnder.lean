/-
  Absolute domination by a common envelope, stable under translations and rectangular sums.
-/
import FH.SH_ULayer
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

variable {H : Observer} {o : Fin 3} {Q : Box} {c : ℝ}

open FH.HX.Cu
variable {p : Pos} {fl : FreeList} {j : Jump} {R : Box} {x₀ : Site} {κ ψ : ℝ → ℝ}
variable {u₀ v₀ : Node} {G : Graph}

variable {k₀ : ℤ} {θ : ℝ} {g₀ : Bool}

def Under (f e : Sheet) := ∀ fl p, |f fl p| ≤ e fl p

theorem Under.sub {d : Sheet} (hf : Under f e) (hg : Under g d) : Under (f-g) (e+d) :=
  fun fl p => (abs_sub _ _).trans (add_le_add (hf fl p) (hg fl p))

theorem Under.add {d : Sheet} (hf : Under f e) (hg : Under g d) : Under (f+g) (e+d) :=
  fun fl p => (abs_add_le _ _).trans (add_le_add (hf fl p) (hg fl p))

theorem Under.tr (h : Under f e) (x : Pos) : Under (slide x f) (slide x e) :=
  fun fl p => h fl (p+x)

theorem Under.turn (h : Under f e) (o : Fin 3) : Under (Tr.turn o f) (Tr.turn o e) :=
  fun fl p => h fl (rot o p)

theorem Under.interval (h : Under f e) (x : Pos) (n : ℕ) :
    Under (roll x n f) (roll x n e) := by
  intro fl p
  rw [roll_apply,roll_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => h _ _)

theorem carry_sub (H : Observer) (o : Fin 3) (fl : FreeList) (x : Site) (κ ψ : ℝ → ℝ) :
    carry H o fl κ x - carry H o fl ψ x = carry H o fl (fun t => κ t - ψ t) x := by
  simp only [carry,stock,add_sub_add_comm,←Finset.sum_sub_distrib,mul_sub]

def trigger (g : Bool) (s : ℝ) (H : Observer) (o : Fin 3) : Sheet :=
  fun fl p => carry H o fl (gate g ((p.2.2:ℝ)+s)) (xy p)

def blend (H : Observer) (o : Fin 3) : Sheet :=
  fun fl p => carry H o fl (ramp ((p.2.2:ℝ)-1)) (xy p)

def delta (g : Bool) (s : ℝ) (H : Observer) (o : Fin 3) :=
  trigger g s H o - blend H o

theorem delta_eq (g : Bool) (s : ℝ) (H : Observer) (o : Fin 3) (fl : FreeList) (p : Pos) :
    delta g s H o fl p = carry H o fl (pulse g ((p.2.2:ℝ)+s) p.2.2) (xy p) := by
  simp only [delta,trigger,blend,Pi.sub_apply,carry_sub]
  rfl

theorem under_layer (g : Bool) (H : Observer) (o : Fin 3) (hl : 0 ≤ s) (hu : s < 2) :
    Under (delta g s H o) (layer H o) := by
  intro fl p
  rw [delta_eq]
  exact (pulse_band g (by linarith : (p.2.2:ℝ) ≤ p.2.2+s) (by linarith)).carry_le _ _ _

#print axioms under_layer
end FH.QG.SH.MF.Tr
