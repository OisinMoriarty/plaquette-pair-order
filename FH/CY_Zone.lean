/-
Trim consistency to the interior of each footprint, preserving a full radius of slack inside trial supports.
-/
import FH.CY_Balance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {Q : Box}
  {hor : Bool} {g g' u χ t R : ℝ} {G : Finset (MkB d J)} {e : ExB d J}
  {ω : Hs d} {h : HB d J}

variable {Ω Ω' : Pl d → ℝ → Prop} {A : Finset (MkB d J)}
  {h' : HB d J} {X Y : Finset (RC d J)} {a : ℝ × Ac d}

def zone (X : Finset (RC d J)) (x : Pl d) (t : ℝ) : Prop :=
  ∀ z : RC d J, dP d J (pos z) (pos (cellR (J:=J) (x,t))) ≤ 4 → z ∈ X

theorem zone_self {x : Pl d} {t : ℝ} (p : zone X x t) :
    cellR (x,t) ∈ X := p _ (by rw [dP_self];norm_num)

omit [NeZero d] in
theorem zone_mono (b : X ⊆ Y) {x : Pl d} {t : ℝ} (p : zone X x t) : zone Y x t :=
  fun z h => b (p z h)

def Regular (X : Finset (RC d J)) (h : HB d J) (G : Finset (MkB d J)) : Prop :=
  Normal (zone X) h G

theorem Regular.mono (b : X ⊆ Y) (p : Regular Y h G) : Regular X h G :=
  Normal.sub p (fun _ _ e => zone_mono b e) fun _ _ _ _ => Iff.rfl

theorem Regular.restrict (p : Regular X h G) (e : G.filter (fun z => z.cell ∈ X) = A) :
    Regular X h A := by
  subst A
  refine Normal.sub p (fun _ _ e => e) ?_
  intro a v hv t
  constructor
  · intro ha
    obtain ⟨z,hz,m⟩ := mem_unB.mp ha
    obtain ⟨_,v',hv',w⟩ := act_some m
    have k : v = v' := by
      cases z <;> simp only [MkB.act,reduceCtorEq] at m
      have c := Option.some.inj m
      rw [←c] at hv hv'
      exact (List.mem_singleton.mp hv).trans (List.mem_singleton.mp hv').symm
    exact mem_unB.mpr ⟨z,Finset.mem_filter.mpr ⟨hz,by rw [w,←k];exact zone_self t⟩,m⟩
  intro ha
  obtain ⟨z,hz,m⟩ := mem_unB.mp ha
  exact mem_unB.mpr ⟨z,(Finset.mem_filter.mp hz).1,m⟩

theorem trial_zone {b : ℝ × ℝ × ℝ} {U : CbB d J}
    (q : FH.R5.TC (pmC d J P hor) b R U) (r : 2 ≤ R) :
    Around (zone (Bl b (4*R) : Finset (RC d J))) U.1 J := by
  intro x t t0 t1 hx ht z hz
  have y : cellR (x,t) ∈ (Bl b (2*R) : Finset (RC d J)) :=
    q.sub (cell_cl t0 t1 hx (le_of_lt ht))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  have m : dP d J (pos (cellR (J:=J) (x,t))) b ≤ 2*R+1/2 := (Finset.mem_filter.mp y).2
  exact (dP_tri _ _ _).trans ((add_le_add hz m).trans (by linarith))

#print axioms trial_zone
end FH.CY
