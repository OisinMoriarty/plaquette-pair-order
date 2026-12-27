/-
The density of one marked slab at one history: at most e^{19 d²} times the rates of
the seam moves times the density of the open cube with these moves in its wall.
-/
import FH.P84L_Wall
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Temporal Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose Soft)
local notation "er" => ENNReal.ofReal
variable {d J u : ℕ} {a b : ℤ} {δ ε : ℝ} {G G' : FHG.Graph} {N : List Timed} {p : Site}
  {Q : Box} {L Ls Lr : List Ev} {i k : PA.KT d} {P : Params} {Φ : FHG.MPot}
  {ω : Word → List Timed → ℝ≥0∞}

/-- density of the open cube for the interior moves I, with the seam moves Ls in the wall -/
def cubeD (P : Params) (Φ : FHG.MPot) (d : ℕ) (p : Site) (Q : Box) (G' : FHG.Graph)
    (i k : PA.KT d) (Ls I : List Ev) : ℝ≥0∞ :=
  wL P 0 0 (FHG.PhiOnM Φ Q .open_ G'.marks) Q (perW i) (perW k)
    (FHG.presG Q (wall d p i k Ls) G') I

/-- everything the comparison asks of the slab, the cube and the two graphs -/
structure Setting (d J u : ℕ) (a : ℤ) (δ ε : ℝ) (p : Site) (Q : Box) (Φ : FHG.MPot)
    (G G' : FHG.Graph) (N : List Timed) : Prop where
  pot : FHGR.U.PotOkM ε Φ
  loose : Loose Φ
  even : Even d
  hd : 2 ≤ d
  hJ : 0 < J
  low : -2*(J:ℤ) ≤ a
  high : a+u ≤ 3*(J:ℤ)
  δ0 : 0 < δ
  δ1 : δ < 1
  box : Q.x1 = p.1 ∧ Q.x2 = p.2 ∧ Q.L1 = d ∧ Q.L2 = d
  domain : Domain d p a (a+u) δ Q
  based : Based d J G
  nodes : NodesMatch d p Q G' N
  marks : ∀ X, Q.inside X → MarksSame X (liftM d J G.marks) G'.marks

theorem moves_of (h : legal d L) (f : factor P L ≠ 0) : ∀ y ∈ L, Mv d y.2 := by
  intro y hy
  have o := h y hy
  have ne : ampL P 0 0 y ≠ 0 := fun z => f (List.prod_eq_zero (List.mem_map.mpr ⟨y,hy,z⟩))
  rcases y with ⟨t,(⟨x,h,a,b,a',b'⟩|⟨x,a,a'⟩)⟩
  · exact ⟨x,h,a,b,a',b',rfl,o.1,o.2⟩
  · exact absurd (by simp [ampL,amplitude]) ne

theorem factor_fill (P : Params) (p : Site) (L : List Ev) : ((fill d p L).map (ampL P 0 0)).prod = factor P L := by
  unfold factor fill
  rw [List.map_map]
  refine congrArg List.prod (List.map_congr_left fun y _ => ?_)
  rcases y with ⟨t,_|_⟩ <;> simp [ampL,lfE,amplitude,BR.mvE]

theorem Setting.point (S : Setting d J u a δ ε p Q Φ G G' N) (o : Srt L) (q : L.Perm (Ls ++ Lr))
    (cr : ∀ y ∈ Ls, Crs d p y.2) (nc : ∀ y ∈ Lr, ¬ Crs d p y.2)
    (fr : ∀ y ∈ L, ∀ c ∈ N, y.1 ≠ c.t) :
    loaded P (marked Φ fun _ => liftM d J G.marks) d a (a+u) δ N ω i k L ≤
      er (Real.exp (19*(d:ℝ)*u)) * er (factor P Ls) *
        (cubeD P Φ d p Q G' i k Ls (fill d p Lr) * ω (canonicalWord i) (slabT d N L)) := by
  have h0 : 0 < d := by have := S.hd; omega
  unfold loaded
  split
  swap
  · exact zero_le _
  next h =>
  by_cases f : factor P L = 0
  · rw [f]; simp
  have s : Sorted d p N L Ls Lr := ⟨o,q,moves_of h.1 f,cr,nc,fr⟩
  have sh := s.shown S.hd S.domain.sites S.nodes h.2
  have cl := s.closes S.hd S.domain.sites S.nodes h.2
  have en := lateral_energy S.pot S.domain S.δ0 S.δ1 S.loose S.even h0 S.hJ S.based sh S.low S.high S.marks
  have size : (rim d p a (a+u)).card + 1/(d:ℝ)*(cells d p a (a+u)).card ≤ 19*(d:ℝ)*u := by
    have d0 : (0:ℝ) < d := by exact_mod_cast h0
    have c := mul_le_mul_of_nonneg_left (cells_card d p a u) (show 0 ≤ 1/(d:ℝ) by positivity)
    have e : 1/(d:ℝ)*((d:ℝ)^2*u) = d*u := by field_simp
    rw [e] at c
    linarith [rim_card d p a u]
  have en' := (abs_le.mp (en.trans size)).2
  have oc : occOffset d a (a+u) δ (canonicalWord i) (slabT d N L) =
      occupation Q (perW i) (shownActs d p i k Q G' Ls Lr) := by
    unfold occOffset occupation
    rw [S.domain.low,S.domain.high]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [← sh.count h0 S.domain.sites t]
  have inQ : ∀ y ∈ fill d p Lr, y.2.ok Q.sites := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    rw [S.domain.sites]
    exact lfE_ok h0 (s.moves z (s.right hz)) (nc z hz)
  have cd : cubeD P Φ d p Q G' i k Ls (fill d p Lr) = er (factor P Lr) *
      er (Real.exp (P.τ*P.μ*occupation Q (perW i) (shownActs d p i k Q G' Ls Lr) +
        FHG.PhiOnM Φ Q .open_ G'.marks ⟨perW i,shownActs d p i k Q G' Ls Lr⟩)) := by
    unfold cubeD wL
    dsimp only
    refine (if_pos ⟨inQ,cl⟩).trans ?_
    rw [factor_fill,ENNReal.ofReal_mul (factor_nn _ _)]
    simp only [Pi.zero_apply,zero_mul,add_zero]
    rfl
  have fa : factor P L = factor P Ls * factor P Lr := by
    unfold factor
    rw [(q.map _).prod_eq,List.map_append,List.prod_append]
  have ex : er (Real.exp (priceOffset P (marked Φ fun _ => liftM d J G.marks) d a (a+u) δ
      (canonicalWord i) (slabT d N L))) ≤ er (Real.exp (19*(d:ℝ)*u)) *
      er (Real.exp (P.τ*P.μ*occupation Q (perW i) (shownActs d p i k Q G' Ls Lr) +
        FHG.PhiOnM Φ Q .open_ G'.marks ⟨perW i,shownActs d p i k Q G' Ls Lr⟩)) := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    unfold priceOffset
    rw [oc]
    linarith only [en']
  rw [cd,fa,ENNReal.ofReal_mul (factor_nn _ _)]
  refine (mul_le_mul_right' (mul_le_mul_left' ex _) _).trans_eq ?_
  ac_rfl

#print axioms moves_of
#print axioms Setting.point
end FH.P84L
