import FH.RF_Geometry

/-
A twenty-site inset removes all unrestricted wall actions. New caps cause no obstruction on a surrounding time face, and do not meet a distant core.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
theorem Inset.depth (h : Inset Q V 20) {i : Site} (a : i ∈ V.sites)
    (b : V.t0 ≤ t) (d : t ≤ V.t1) (f : Face) : 16 < faceDepth Q f i t := by
  obtain ⟨w,x,y,z,j,k⟩ := h
  obtain ⟨l,g,L,G,_,_⟩ := inside_set a b d
  dsimp only at l g L G
  cases f <;> simp only [faceDepth] <;> linarith

theorem Inset.wall (h : Inset Q V 20) (l : Unrestr Q lam)
    (p : ∀ i, (G.node i).time ≠ V.t1) : Clear V lam G := by
  refine ⟨?_,fun i _ => p i⟩
  intro a m z y
  obtain ⟨f,g⟩ := (l _ m).2.2.2.2
  exact (h.depth z y.1.le y.2 f).not_ge g

theorem Surgery.outside (h : S.Valid) (p : Inset V S.V 9) (g : Inset S.Q V 9)
    (a : Clear V lam S.G) : Clear V lam S.graph := by
  refine ⟨a.bare,?_⟩
  intro j x
  have n : S.graph.node j ≠ S.sink := fun e => S.sink_out (e ▸ g.sub.1 x)
  rcases S.real n with ⟨i,_,_,e⟩|⟨i,_,c,e⟩
  · rw [e] at x ⊢
    exact a.gone _ x
  rw [e]
  exact ((h.inside i c).2.2.trans p.nest.t1).ne

theorem Surgery.silent (h : S.Valid) (p : Inset S.V R 20) :
    ∀ j, ¬Here R (S.graph.node j) := by
  intro j x
  have n : S.graph.node j ≠ S.sink := fun e =>
    S.sink_out (e ▸ h.sub.1 ((p.weak (by norm_num : (9:ℝ) ≤ 20)).sub.1 x.1))
  rcases S.real n with ⟨i,_,m,e⟩|⟨i,_,c,e⟩
  · rw [e] at x
    exact m ((p.weak (by norm_num : (9:ℝ) ≤ 20)).neighbor x
      (show Close (S.G.node i) (S.G.node i) by constructor <;> simp))
  rw [e] at x
  exact (p.depth x.1 x.2.1 x.2.2 _).not_ge
    ((h.depth _ c).trans (by norm_num))

theorem quiet_far (h : Inset V R 20) (p : 0 ≤ F.r) (a : ¬Near V F) :
    ¬ R.deep F.x (16*F.r) := by
  intro z
  have y := (margin_iff (by norm_num : (0:ℝ) ≤ 20)).1 h _
    (z (center_mem3 F.x (by positivity)))
  exact a ⟨F.x,y (center_mem3 _ (by norm_num)),center_mem3 _ (by positivity)⟩

#print axioms Inset.wall
#print axioms Surgery.outside
#print axioms Surgery.silent
end FH.RiskF
end

/-
The common core is at least twenty margins from every allowed outer candidate. No mean-centering of the random placements is needed.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
structure Panel (Q A R : Box) (D d s : ℝ) : Prop where
  wide : 1024 ≤ d*D
  tiny : 20*(d*D) ≤ D
  top : s = (1-8*d)*D
  cube : A.IsCube
  side : A.s = s
  visit : Visit A
  gap : Inset Q A (d*D)
  core : Inset A R (3*(d*D))

theorem panel_of (p : Nucleus Q R D (d*D)) (h : s = (1-8*d)*D)
    (v : Visit A) (k : A.IsCube) (z : A.s = s) (m : Inset Q A (d*D)) :
    Panel Q A R D d s := by
  refine ⟨p.width,by linarith [p.small,p.width],h,k,z,v,m,?_⟩
  obtain ⟨_,he,hv,ht⟩ := p.parent
  rw [p.side] at hv ht
  obtain ⟨_,e,a,b⟩ := k
  rw [z] at a b
  norm_num [b₀,abs_le] at a hv
  obtain ⟨i,j,l,n,o,q⟩ := m
  obtain ⟨I,J,L,N,O,T⟩ := p.margin
  have w := p.width
  simp only [Box.t1,← he,← e] at n q N T
  constructor
  · linarith
  · linarith
  · linarith
  · rw [← e];linarith
  · linarith
  · unfold Box.t1;linarith

theorem candidate_box (ph : Phase) (x : V3) {κ : ℝ} (h : v ∈ cubeS κ u)
    (hu : 1024 ≤ u) (k : κ ≤ 1/8) : (cand ph x u v).IsCube := by
  have m := mul_le_mul_of_nonneg_right k (show 0 ≤ u by linarith)
  obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,h₅,h₆⟩ := h
  exact (fits ph x hu (v:=v) ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,
    by linarith,by linarith⟩).cube

namespace Panel
variable (p : Panel Q A R D d s)
include p
theorem one : 1024 ≤ s := by linarith [p.wide,p.tiny,p.top]
theorem mid : D/2 ≤ s := by linarith [p.wide,p.tiny,p.top]
theorem high : s ≤ D := by linarith [p.wide,p.top]
theorem pad : Inset Q A 20 := p.gap.weak (by linarith [p.wide])
theorem frame : Inset A R 20 := p.core.weak (by linarith [p.wide])
theorem test_band (k : 0 ≤ d) : 3*(d*D) ≥ 3*(d*s) :=
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p.high k) (by norm_num)
#print axioms frame
end Panel

#print axioms panel_of
#print axioms candidate_box
end FH.RiskF
end

/-
One fixed outer gate and the decreasing measure for clearing. The proof is uniform in the graph and in the surviving list.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
structure Scope (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) (c : Case)
    (W : Wit) (A R : Box) (s t : ℝ) : Prop where
  tools : Tools rk
  funds : Reserve rk X Cs ps c W.b (shield X.X.P₀)
  wall : Unrestr W.Q W.wall
  where_ : Panel W.Q A R c.D X.X.d s
  lo : 3/2*c.Df ≤ s
  cap : Cap rk c W R t

def priceMin (c : Case) := c.Λ-c.D^(-c.P.δ)
structure Current (c : Case) (W : Wit) (A : Box) (s : ℝ) (G : Graph) (Fl : List Flag) : Prop where
  graph : FH.U.GraphOk W.Q G
  charge : ∀ i, priceMin c ≤ (G.edge i).charge
  fresh : Clear A W.wall G
  flags : FlagsOk c.P c.r₀ c.D W.Q Fl
  clean : Clean c.P A s Fl

def level (Q : Box) (G : Graph) (Fl : List Flag) := nFull Q G + Fl.length

def Below (rk : RankRule) (c : Case) (W : Wit) (A : Box) (s t : ℝ) (n : ℕ) :=
  ∀ G Fl, Current c W A s G Fl → level W.Q G Fl ≤ n →
    tally rk c W.b W.Q W.wall G Fl (some A) none ≤ expE t

theorem Current.sub (a : Current c W A s G Fl) (j : Fa.Sublist Fl) : Current c W A s G Fa :=
  ⟨a.graph,a.charge,a.fresh,subflags a.flags j,a.clean.sub j⟩

namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h
theorem high : s ≤ (1-X.X.cgap)*c.D := by
  rw [h.where_.top]
  exact mul_le_mul_of_nonneg_right
    (sub_le_sub_left (h.funds.ok.x.gap.2.trans (min_le_left _ _)) _)
    (zero_le_one.trans h.funds.D)
theorem desk : Inset W.Q A 9 := h.where_.pad.weak (by norm_num)
theorem plain_ : plain W.wall := fun _ m => (h.wall _ m).1
theorem gate_visit : ∀ V ∈ some A,Visit V := by simpa using h.where_.visit
theorem large : 1024 ≤ c.r₀ := by linarith [h.funds.start,h.funds.floor_le,h.funds.cheap]
theorem radius : s/(c.P.K:ℝ) ≤ X.X.d*s/8 := by
  have a := h.funds.kd
  have b := h.where_.one
  rw [div_le_iff₀ (show (0:ℝ) < c.P.K by linarith [h.funds.K₀])]
  linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ s by linarith)]
theorem reserve_length : 1024 ≤ s/c.P.K := by
  exact h.funds.start.trans (div_le_div_of_nonneg_right h.lo (Nat.cast_nonneg _))
theorem low : 1024 ≤ X.X.d*s := by linarith [h.radius,h.reserve_length]
theorem paid (g : FH.U.GraphOk W.Q G) (j : ∀ i, priceMin c ≤ (G.edge i).charge)
    (l : FlagsOk c.P c.r₀ c.D W.Q Fl) (q : Quiet R G Fl) :
    tally rk c W.b W.Q W.wall G Fl none none ≤ expE t := by
  rw [tally_eq h.plain_]
  exact FH.K.up_iff.mp (h.cap G g j Fl l q W.wall .open_ h.wall trivial)
theorem quiet (a : Current c W A s G Fl) (q : Quiet R G Fl) :
    tally rk c W.b W.Q W.wall G Fl (some A) none ≤ expE t := by
  refine le_trans ?_ (h.paid a.graph a.charge a.flags q)
  apply mass_mono
  intro ℓ
  simp only [density,gate,test,mul_one]
  split_ifs <;> simp
#print axioms quiet
#print axioms radius
end Scope
end FH.RiskF
end

/-
The exit through the fixed outer candidate clears the central box even on its closed time faces.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
variable {n : ℕ}
namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h
theorem top_exit (a : Current c W A s G Fl) (w : Trigger A c X.X.d s F)
    (m : 1024 ≤ F.r) :
    tally rk c W.b W.Q W.wall G Fl (some A) (some F) ≤ cheap s * expE t := by
  let S : Surgery := ⟨W.Q,A,G,rk,priceMin c⟩
  have p := h.where_.one
  have hO : Omit Fl Fl (shield X.X.P₀*s^2) :=
    ⟨fun _ _ => le_rfl,le_add_of_nonneg_left (mul_nonneg (shield_nn _) (sq_nonneg _))⟩
  have d : 2*F.r + 9 ≤ X.X.d*s := by
    have l := mul_le_mul_of_nonneg_left w.short h.funds.ok.x.dd.1.le
    linarith only [m,l,mul_le_mul_of_nonneg_right h.funds.kd (show 0 ≤ F.r by linarith)]
  have i : ∀ e ∈ some F, Interior A e := by simpa using (housed m w.deep d)
  have y := clean_assign h.funds a.flags a.clean hO i (o:=none) (by simp)
  have x : Exit c X.X.d s A G (enters A Fl) (some F) :=
    ⟨enter_ok h.funds a.flags a.clean (by linarith) h.where_.high,h.lo,w⟩
  have q : S.Valid → tally rk c W.b W.Q W.wall S.graph (stays A Fl) none none ≤ expE t := by
    intro z
    refine h.paid (S.graph_ok z) (fun j => (S.legal z j).charge)
      (subflags a.flags List.filter_sublist) ⟨S.silent z h.where_.frame,?_⟩
    intro g j
    exact quiet_far h.where_.frame (by linarith [h.large,(a.flags.scale g (List.mem_of_mem_filter j)).1])
      (stays_far j)
  have b := rebate (S:=S) h.funds h.tools h.where_.cube h.where_.side
    (h.funds.floor_le.trans h.lo) h.high h.plain_ (by simp) h.where_.visit a.fresh a.graph
    h.desk.sub rfl a.charge y x q
  have k : density rk c W.b W.Q W.wall G Fl (some A) (some F) =
      S.input c W.b W.wall Fl none (some F) := by
    funext ℓ
    simp only [S,Surgery.input,density,gate,mul_one]
    ac_rfl
  rw [tally,k]
  exact b

#print axioms top_exit
end Scope
end FH.RiskF
end

/-
The chosen point has no other reserve over it. In the edge case every eligible small candidate contains a full edge.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
variable {n : ℕ}
def Target (x : V3) (G : Graph) := ∀ V u, Fit x u V → ∃ i, Full V G i
def Sparse (x : V3) (Fl : List Flag) := ∀ F ∈ Fl, x ∉ Q3 F.x (16*F.r)
def Progress (W : Wit) (G : Graph) (Fl : List Flag) (x : V3) (n : ℕ) :=
  level W.Q G Fl ≤ n ∨ level W.Q G Fl ≤ n+1 ∧ Target x G

theorem Sparse.width (p : Sparse x Fl) (j : Fit x u V) (F) (m : F ∈ Fl) (h : Near V F) :
    F.r ≤ u := by
  obtain ⟨z,hz,k⟩ := h
  by_contra! a
  exact p F m (spot_add (spot_swap (j.close hz)) k (by linarith [j.low]))

theorem Fit.loc {i : Node} (h : Fit x u V) (d : markAt i ∈ Q3 x 8) : i.In V := by
  have u₀ := h.low
  have a : V.deep (markAt i) 1 := fun _ z => h.deep (spot_add z d (by linarith))
  let y := markAt i
  have m := a (show (y.1-1,y.2.1-1,y.2.2-1) ∈ Q3 y 1 by simp [Q3])
  have w := a (show (y.1+1,y.2.1+1,y.2.2+1) ∈ Q3 y 1 by simp [Q3])
  simp only [Box.set,Set.mem_setOf_eq,y,markAt] at m w
  refine ⟨mem_s.mpr ⟨⟨?_,?_⟩,?_,?_⟩,by linarith,by linarith⟩
  · exact_mod_cast (show (V.x1:ℝ) ≤ i.site.1 by linarith)
  · exact_mod_cast (show (i.site.1:ℝ) < V.x1+V.L1 by linarith)
  · exact_mod_cast (show (V.x2:ℝ) ≤ i.site.2 by linarith)
  · exact_mod_cast (show (i.site.2:ℝ) < V.x2+V.L2 by linarith)

theorem node_target (a : FH.U.GraphOk Q G) (j : Fin G.N) : Target (markAt (G.node j)) G := by
  intro V u h
  obtain ⟨i,e⟩ := a.noiso j
  have p := incident a.toGraphOk i
  refine ⟨i,?_⟩
  rcases e with rfl | rfl
  · exact ⟨h.loc (center_mem3 _ (by norm_num)),h.loc p.point⟩
  exact ⟨h.loc p.symm.point,h.loc (center_mem3 _ (by norm_num))⟩

theorem Progress.step (p : Progress W G Fl x n) (j : Fit x u V)
    (a : nFull W.Q G = nFull W.Q S.graph + nFull V G) (l : Fo.Sublist Fl) :
    level W.Q S.graph Fo ≤ n := by
  have k := l.length_le
  unfold level
  rcases p with i | ⟨i,z⟩
  · unfold level at i
    omega
  obtain ⟨e,f⟩ := z V u j
  have m : 0 < nFull V G := Finset.card_pos.2 ⟨e,Finset.mem_filter.2 ⟨Finset.mem_univ _,f⟩⟩
  unfold level at i
  omega
#print axioms node_target
#print axioms Progress.step
end FH.RiskF
end

/-
The small exit preserves the external gate and strictly reduces the level, either by prior removal of the chosen flag or by deleting a full edge.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
variable {n : ℕ}
def Eligible (c : Case) (x : V3) (G : Graph) (u : ℝ) : Option Flag → Prop
  | none => u ≤ 3/2*c.Df ∧ Target x G
  | some F => 3/2*c.Df ≤ u ∧ x = F.x ∧ (∑' ph, F.law ph) = 1 ∧
    1024 ≤ F.r ∧ (c.P.B:ℝ) ≤ F.r ∧ (c.P.K:ℝ)*F.r = u
namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h

theorem eligible (a : Eligible c x G u f) (j : Fit x u V)
    (w : FlagsOk c.P c.r₀ u V Fi) :
    (∀ g ∈ f, Interior V g) ∧ Exit c X.X.d u V G Fi f := by
  cases f with
  | none =>
    obtain ⟨s₀,p⟩ := a
    refine ⟨by simp,?_,s₀,p V u j⟩
    apply List.eq_nil_iff_forall_not_mem.2
    intro F m
    have k := (w.scale F m).2.trans (div_le_self (by linarith [j.low]) (by linarith [h.funds.K₀]))
    linarith [(w.scale F m).1,h.funds.cheap,h.funds.prior.par.1]
  | some F =>
    obtain ⟨l,rfl,k,i,b,g⟩ := a
    have q := mul_le_mul_of_nonneg_right h.funds.K₀ (show 0 ≤ F.r by linarith)
    have d : X.X.d*u ≤ u/20 := by
      linarith only [mul_le_mul_of_nonneg_right h.funds.ok.x.dd.2 (show 0 ≤ u by linarith [j.low])]
    have v : u ≤ 2*(c.P.K:ℝ)^2 * F.r := by
      linarith only [g,mul_le_mul_of_nonneg_right h.funds.K₀ (show 0 ≤ c.P.K*F.r by linarith),q,i]
    exact ⟨by simpa using housed i j.deep (by linarith),
      w,l,k,(spot_mono d).trans j.deep,b,g.le,v⟩

set_option maxHeartbeats 950000 in
theorem inner_exit (a : Current c W A s G Fl) (z : Below rk c W A s t n)
    (i : A.deep x (X.X.d*s)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (lo : floorSide c ≤ u) (hi : u ≤ s/c.P.K) (y : Eligible c x G u f)
    (j : Fit x u V) (v : ∀ m, (G.node m).time ≠ V.t1) :
    mass W.Q (fun ℓ => density rk c W.b W.Q W.wall G Fl (some A) f ℓ *
      gate rk c W.Q W.wall G (some V) ℓ) ≤ cheap u * expE t := by
  let S : Surgery := ⟨W.Q,V,G,rk,priceMin c⟩
  have w := j.margin i (by linarith [h.radius,j.low])
  have M := h.desk.trans w (by norm_num : (9:ℝ) ≤ 9+9)
  have N := h.where_.pad.trans w (by norm_num : (20:ℝ) ≤ 20+9)
  have m := N.wall h.wall v
  have u₀ := j.low
  have u₁ : u ≤ s := hi.trans (div_le_self (by linarith [h.where_.one]) (by linarith [h.funds.K₀]))
  let Fa := cool c.P V u Fl
  have b : Fa.Sublist Fl := List.filter_sublist
  have l : (stays V Fa).Sublist Fl := List.filter_sublist.trans b
  have c₀ := cool_clean c.P V u Fl
  have gone := cool_omit (burn_paid a.flags h.funds j.cube j.side u₀ (sp.width j))
  have fl := subflags a.flags b
  have fi := enter_ok h.funds fl c₀ (by linarith) (u₁.trans h.where_.high)
  obtain ⟨ex,xx⟩ := h.eligible y j fi
  have all := clean_assign h.funds fl c₀ gone ex (o:=some A) (by simpa using w.watch)
  refine rebate (S:=S) h.funds h.tools j.cube j.side lo (u₁.trans h.high)
    h.plain_ h.gate_visit j.visit m a.graph M.sub rfl a.charge all xx ?_
  intro ok
  exact z S.graph (stays V Fa)
    ⟨S.graph_ok ok,fun i => (S.legal ok i).charge,
      Surgery.outside ok w h.desk a.fresh,subflags a.flags l,a.clean.sub l⟩
    (pr.step (S:=S) j (S.full_count ok) l)

#print axioms inner_exit
end Scope
end FH.RiskF
end
