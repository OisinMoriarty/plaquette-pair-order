/-
The actual span density at a terminal state. Seam cut, bare spans and the opening
of the time circle are proved for it; what is left concerns one marked slab.
-/
import FH.P84R_Final
import FH.P84A_OpenMass
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fld)
open P84T (Loose Soft)
open FH.P84A (seamAt seamBox openNodes spanV spanLoad TM' LM)
attribute [local irreducible] FHG.cps
variable {q : World} {ℓ : ℕ} {δ C ε : ℝ}

namespace Stage
variable (a : Stage q)

/-- Every node lies within 8 of its edge tail in time, modulo the period. -/
theorem node_time (v : Fin a.G.N) : ∃ (e : Fin a.G.E) (k : ℤ),
    |(a.G.node v).time - ((a.G.node (a.G.edge e).tl).time + k*q.J)| ≤ 8 := by
  obtain ⟨e,h⟩ := a.A.live v
  rcases h with rfl|rfl
  · exact ⟨e,0,by simp⟩
  have t (b) := (a.A.ends e b).2.1
  have t0 := abs_le.mp (t false)
  have t1 := abs_le.mp (t true)
  have g (b) : (P84T.image q.L q.J (a.A.wind e b) (P84T.tip a.G e b)).time =
      (P84T.tip a.G e b).time + ((a.A.wind e b).2.2:ℝ)*q.J := by
    rw [P84T.image_time]
    simp [P84T.clock]
  rw [g] at t0 t1
  have near : |(a.G.edge e).tl₀.2-(a.G.edge e).hd₀.2| ≤ 1 := by
    rcases a.A.kind e with ⟨_,h,_⟩|⟨_,j,⟨h,k⟩|⟨h,k⟩⟩|⟨_,(h|h)|(h|h)⟩
    · rw [h]; simp
    · rw [h,k]; simp
    · rw [h,k]; simp
    all_goals
      rw [h,abs_le]
      constructor <;>
        linarith [Int.floor_le (a.G.edge e).tl₀.2,Int.lt_floor_add_one (a.G.edge e).tl₀.2,
          Int.le_ceil (a.G.edge e).tl₀.2,Int.ceil_lt_add_one (a.G.edge e).tl₀.2,
          Int.floor_le (a.G.edge e).hd₀.2,Int.lt_floor_add_one (a.G.edge e).hd₀.2,
          Int.le_ceil (a.G.edge e).hd₀.2,Int.ceil_lt_add_one (a.G.edge e).hd₀.2]
  have n := abs_le.mp near
  have eta : η ≤ 1 := by norm_num [η]
  refine ⟨e,(a.A.wind e false).2.2-(a.A.wind e true).2.2,?_⟩
  simp only [P84T.tip,P84T.orig,if_true,Bool.false_eq_true,if_false] at t0 t1
  rw [abs_le]
  push_cast
  constructor <;> linarith [t0.1,t0.2,t1.1,t1.2,n.1,n.2]

/-- At a terminal state every slab that meets a node copy is marked. -/
theorem node_marked (p : Pick q.P q.L q.J ℓ q.ρ a.R) (h : a.state.Terminal)
    (v : Fin a.G.N) (k : ℤ) {j : ℕ} (hj : j < q.J/q.L)
    (s : inSlab q.L (originTime p.A δ) j ((a.G.node v).time+k*q.J)) : j ∈ p.marks δ := by
  obtain ⟨e,m,b⟩ := a.node_time v
  have t := h.2 e
  unfold Far at t
  push_neg at t
  obtain ⟨F,hF,w,z⟩ := t
  change F ∈ a.R at hF
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hF
  have y := abs_le.mp z.2.2
  have x := abs_le.mp b
  change -(60*q.ρ) ≤ (a.G.node (a.G.edge e).tl).time - ((a.R.get i).x.2.2+(w.2.2:ℝ)*q.J) ∧
    (a.G.node (a.G.edge e).tl).time - ((a.R.get i).x.2.2+(w.2.2:ℝ)*q.J) ≤ 60*q.ρ at y
  refine p.grid.mark_of hj s i (w.2.2+m+k) ?_
  have l := p.grid.long
  rw [abs_le]
  push_cast
  constructor <;> linarith [y.1,y.2,x.1,x.2]

/-- A point of the cover inside a span lies in one of its slabs. -/
theorem slab_of {A : Shift} {i u : ℕ} {t : ℝ} (hL : 0 < q.L)
    (lo : seamAt A.2.2 q.L δ i ≤ t) (hi : t < seamAt A.2.2 q.L δ (i+u)) :
    ∃ j, i ≤ j ∧ j < i+u ∧ inSlab q.L (originTime A δ) j t := by
  have l : (0:ℝ) < q.L := by exact_mod_cast hL
  have e (r : ℕ) : seamAt A.2.2 q.L δ r = originTime A δ+r*q.L := by
    unfold seamAt P84A.offset P84A.level originTime
    push_cast
    ring
  rw [e] at lo hi
  have s0 : 0 ≤ t-originTime A δ := by
    have : 0 ≤ (i:ℝ)*q.L := by positivity
    linarith
  refine ⟨⌊(t-originTime A δ)/q.L⌋₊,?_,?_,?_⟩
  · exact Nat.le_floor ((le_div_iff₀ l).mpr (by linarith))
  · exact (Nat.floor_lt (div_nonneg s0 l.le)).mpr ((div_lt_iff₀ l).mpr (by linarith))
  · have x := (le_div_iff₀ l).mp (Nat.floor_le (div_nonneg s0 l.le))
    have y := (div_lt_iff₀ l).mp (Nat.lt_floor_add_one ((t-originTime A δ)/q.L))
    constructor <;> linarith

def nodes (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ) : List Timed :=
  openNodes q.L q.J p.A.2.2 δ a.G
def Ψ : FHG.MPot := P84A.marked q.Φ fun _ => FHG.liftM q.L q.J a.G.marks

/-- The span function V of `Stage.Cores` with one test for each slab. -/
def V (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ : ℝ)
    (τ : ℕ → PA.KT q.L → List Timed → ℝ≥0∞) : ℕ → ℕ → ℝ≥0∞ :=
  spanV q.P a.Ψ q.L p.A.2.2 δ (a.nodes p δ) τ

theorem node_copy (p : Pick q.P q.L q.J ℓ q.ρ a.R) {y : Timed} (hy : y ∈ a.nodes p δ) :
    (∃ (v : Fin a.G.N) (k : ℤ), y.t = (a.G.node v).time+k*q.J) ∧
      P84A.offset p.A.2.2 δ < y.t ∧ y.t ≤ P84A.offset p.A.2.2 δ+q.J := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
  have r := ((P84T.based a.A).info hz).1
  obtain ⟨v,_,e⟩ := List.mem_filterMap.mp hz
  obtain ⟨k,h⟩ := P84A.cycleTime_translate p.grid.Jpos (P84A.offset p.A.2.2 δ) z.t
  exact ⟨⟨v,k,h.trans (by rw [(P84A.physical_info e).2.1])⟩,
    P84A.cycleTime_fits p.grid.Jpos _ r⟩

theorem node_seam (p : Pick q.P q.L q.J ℓ q.ρ a.R) (sf : Safe a.G δ) {y : Timed}
    (hy : y ∈ a.nodes p δ) (z : ℤ) : y.t ≠ (z:ℝ)+δ := by
  obtain ⟨⟨v,k,e⟩,_⟩ := a.node_copy p hy
  intro h
  refine sf v (z-k*q.J) ?_
  push_cast
  linarith

theorem node_region (p : Pick q.P q.L q.J ℓ q.ρ a.R) (hL : 0 < q.L) :
    FH.DT.Temporal.InRegion (P84A.sites q.L) (a.nodes p δ) := by
  intro y hy u hu
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hy
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp hu
  change P84A.readSite q.L (seamBox p.A.2.2 δ) w.x ∈ _
  rw [P84A.seam_site hL]
  exact FH.R4.red_bx hL _

/-- What is left at one terminal state. Everything is about single slabs: the
tests on the opened path, and the lateral opening of one marked slab. -/
structure Local (p : Pick q.P q.L q.J ℓ q.ρ a.R) (δ C : ℝ) (G : FHG.Graph)
    (τ : ℕ → PA.KT q.L → List Timed → ℝ≥0∞) : Prop where
  charge : ∀ i, q.Λ ≤ (G.edge i).charge
  valid : ∀ Q, FHG.Anchor.Inner q.L q.J Q → FHGR.U.GraphOk Q G
  meas : ∀ j, TM' (τ j)
  one : ∀ j m l, τ j m l ≤ 1
  load : ∀ ℓ i j, FH.HX.Cu.Srt ℓ → P84A.Generic q.J (seamBox p.A.2.2 δ) a.G ℓ →
    P84A.Regular q.L q.J (P84A.base a.G ℓ) →
    P84A.Indexed q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G ℓ) i j →
    expW (-(q.Λ*a.G.E)) *
        P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R) (P84T.path q.L q.J a.G i ℓ) ≤
      spanLoad τ (seamAt p.A.2.2 q.L δ) 0 (q.J/q.L) (P84A.canonicalWord j)
        (P84A.opening q.L q.J (seamBox p.A.2.2 δ) (P84A.base a.G ℓ))
  mark : ∀ j ∈ p.marks δ, a.V p δ τ j (j+1) ≤ expW (C*(q.L:ℝ)^2) * a.block p δ G j

theorem Local.cores {a : Stage q} {p : Pick q.P q.L q.J ℓ q.ρ a.R}
    {G : FHG.Graph} {τ : ℕ → PA.KT q.L → List Timed → ℝ≥0∞}
    (h : a.Local p δ C G τ) (hC : 0 ≤ C) (ter : a.state.Terminal)
    (hΦ : FHGR.U.PotOkM ε q.Φ) (loose : Loose q.Φ) (even : Even q.L)
    (δ0 : 0 < δ) (δ1 : δ < 1) (sf : Safe a.G δ) :
    a.Cores p δ (C+18) G (a.V p δ τ) := by
  have L8 : 8 ≤ q.L := by have := p.grid.Lpos; omega
  have L0 : 0 < q.L := by omega
  have JL : q.J/q.L*q.L = q.J := p.grid.cyc
  have sq : 0 ≤ (q.L:ℝ)^2 := sq_nonneg _
  have quiet := P84A.quiet hΦ fun _ => FHG.liftM q.L q.J a.G.marks
  have ends : P84A.level p.A.2.2 q.L (q.J/q.L) = p.A.2.2+q.J := by
    unfold P84A.level
    rw [← Nat.cast_mul,JL]
  have nN : ∀ y ∈ a.nodes p δ, ∀ j, y.t ≠ seamAt p.A.2.2 q.L δ j :=
    fun y hy j => a.node_seam p sf hy _
  refine ⟨h.charge,h.valid,?_,?_,?_,?_⟩
  · have m := P84A.open_mass hΦ loose even L8 p.grid.jge p.inside.2.2.1 p.inside.2.2.2
      δ0 δ1 (P84T.based a.A) q.P (P84A.spanLoad_meas h.meas (seamAt p.A.2.2 q.L δ) 0 (q.J/q.L))
      (f:=fun x => expW (-(q.Λ*a.G.E)) * P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R) x) h.load
    have pull : expW (-(q.Λ*a.G.E)) * FHG.ZT q.P 0 Fld.zero q.Φ q.L q.J a.G
        (P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R)) ≤ FHG.ZT q.P 0 Fld.zero q.Φ q.L q.J a.G
        (fun x => expW (-(q.Λ*a.G.E)) * P84T.probes a.A a.N q.P ⊤ (a.Fl++a.R) x) := by
      unfold FHG.ZT
      rw [mul_left_comm]
      refine mul_le_mul_left' ?_ _
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun n => ?_
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun ev => ?_
      rw [← lintegral_const_mul' (expW (-(q.Λ*a.G.E))) _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun ts => (mul_left_comm _ _ _).le
    refine pull.trans (m.trans (mul_le_mul' (expW_le (by nlinarith)) ?_))
    have all : P84A.between (seamAt p.A.2.2 q.L δ 0) (seamAt p.A.2.2 q.L δ (q.J/q.L))
        (a.nodes p δ) = a.nodes p δ := by
      unfold P84A.between FH.DT.Temporal.before FH.DT.Temporal.after
      rw [List.filter_filter,List.filter_eq_self]
      intro y hy
      have r := (a.node_copy p hy).2
      have s0 : seamAt p.A.2.2 q.L δ 0 = P84A.offset p.A.2.2 δ := by simp [seamAt,P84A.level]
      have s1 : seamAt p.A.2.2 q.L δ (q.J/q.L) = P84A.offset p.A.2.2 δ+q.J := by
        unfold seamAt
        rw [ends]
        unfold P84A.offset
        push_cast; ring
      have z := nN y hy (q.J/q.L)
      rw [s1] at z
      simp only [Bool.and_eq_true,decide_eq_true_eq,s0,s1]
      exact ⟨r.1,lt_of_le_of_ne r.2 z⟩
    unfold V spanV
    rw [all,ends,show P84A.level p.A.2.2 q.L 0 = p.A.2.2 by simp [P84A.level]]
    exact Finset.sum_le_sum fun j _ => Finset.single_le_sum
      (f:=fun m => P84A.loadedW q.P a.Ψ q.L p.A.2.2 (p.A.2.2+q.J) δ (a.nodes p δ)
        (spanLoad τ (seamAt p.A.2.2 q.L δ) 0 (q.J/q.L)) j m)
      (fun _ _ => zero_le _) (Finset.mem_univ j)
  · intro i j k ij jk _
    exact (P84A.spanV_cut L0 quiet δ0 δ1 (a.node_region p L0) nN h.meas q.P ij jk).trans
      (mul_le_mul_right' (expW_le (by nlinarith)) _)
  · intro i u hu top free
    have clear (v : Fin a.G.N) (k : ℤ) (lo : seamAt p.A.2.2 q.L δ i ≤ (a.G.node v).time+k*q.J)
        (hi : (a.G.node v).time+k*q.J < seamAt p.A.2.2 q.L δ (i+u)) : False := by
      obtain ⟨j,x,y,s⟩ := slab_of L0 lo hi
      exact free j x y (a.node_marked p ter v k (y.trans_le top) s)
    have b := P84A.spanV_bare (N:=a.nodes p δ) (a:=p.A.2.2) (δ:=δ) hΦ.toPotOkM
      (f:=fun _ => FHG.liftM q.L q.J a.G.marks) (τ:=τ) q.P i u
      (fun j _ _ m l => h.one j m l) (by
        refine List.eq_nil_iff_forall_not_mem.mpr fun y hy => ?_
        have m := List.mem_filter.1 hy
        have n := List.mem_filter.1 m.1
        obtain ⟨⟨v,k,e⟩,_⟩ := a.node_copy p n.1
        exact clear v k (e ▸ (of_decide_eq_true m.2).le) (e ▸ of_decide_eq_true n.2)) (by
        intro X c z hz m
        obtain ⟨k,_,hz⟩ := List.mem_flatMap.mp hz
        obtain ⟨⟨s,t⟩,ht,rfl⟩ := List.mem_map.mp hz
        rw [← FH.T.marks_eq] at ht
        obtain ⟨v,hv⟩ := FH.RiskF.marker_origin ht
        have e : t = (a.G.node v).time := by
          have := congrArg Prod.snd hv
          simpa only [FH.T.tG,FH.T.tN_time] using this
        obtain ⟨lo,hi⟩ := c.2.2 _ m
        dsimp only at lo hi
        refine clear v k.2.2 ?_ ?_
        · rw [← e]
          have x : ((P84A.level p.A.2.2 q.L i:ℤ):ℝ)+1 ≤ ⌊t+(k.2.2:ℝ)*q.J⌋ := by exact_mod_cast lo
          unfold seamAt P84A.offset
          linarith [Int.floor_le (t+(k.2.2:ℝ)*q.J)]
        · rw [← e]
          have x : ((⌊t+(k.2.2:ℝ)*q.J⌋:ℤ):ℝ)+1 ≤ P84A.level p.A.2.2 q.L (i+u) := by
            exact_mod_cast hi
          unfold seamAt P84A.offset
          linarith [Int.lt_floor_add_one (t+(k.2.2:ℝ)*q.J)])
    refine b.trans (le_mul_of_one_le_left' ?_)
    rw [← expW_zero]
    exact expW_le (by positivity)
  · exact fun j m => (h.mark j m).trans (mul_le_mul_right' (expW_le (by nlinarith)) _)

#print axioms node_time
#print axioms node_marked
#print axioms Local.cores
end Stage
end FH.P84R
