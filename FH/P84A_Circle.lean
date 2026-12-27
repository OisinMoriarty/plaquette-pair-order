/-
A regular period of the marked history. Coincidences at different sites are retained, including at zero.
-/
import FH.P84A_Frame
import FH.P84A_Slab
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {a b c t s u : ℝ}
  {k m : ℤ} {p q : Timed}

open FH.DT

def base (G : FHG.Graph) (ℓ : List Ev) := physical G ++ ℓ.map tmE

def normT (d : ℕ) (p : Timed) : Timed := ⟨p.t,p.us.map (reduceUnit d),p.pin⟩

def primary (d : ℕ) (T : List Timed) := chron (T.map (normT d))

def opening (d J : ℕ) (V : Box) (T : List Timed) := chron (T.map (alignTimed d J V))

def Different (d : ℕ) (p q : Timed) :=
  ∀ r ∈ p.us, ∀ z ∈ q.us, redT d r.x = redT d z.x → p.t ≠ q.t

structure Regular (d J : ℕ) (T : List Timed) : Prop where
  time : ∀ p ∈ T, 0 ≤ p.t ∧ p.t < J
  range : ∀ p ∈ T, ∀ r ∈ p.us, (0 ≤ r.x.1 ∧ r.x.1 ≤ d) ∧ 0 ≤ r.x.2 ∧ r.x.2 ≤ d
  unit : ∀ p ∈ T, p.us.Pairwise (fun r z => redT d r.x ≠ redT d z.x)
  sep : T.Pairwise (Different d)

structure Separate (T : List Timed) : Prop where
  one : ∀ x, One T x
  dst : ∀ x, Dst T x

theorem Separate.perm (g : Separate T) (p : T.Perm U) : Separate U :=
  ⟨fun x a ha => g.one x a (p.mem_iff.mpr ha),
    fun x => p.pairwise (g.dst x) (fun h v u => (h u v).symm)⟩

theorem Separate.chr (g : Separate T) : Separate (chron T) :=
  g.perm (chron_perm T).symm

theorem Separate.srt (g : Separate T) (x : Site) : R4.Srt (TV (chron T) x) :=
  srt_chron (g.one x) (g.dst x)

theorem Separate.nice {w y : Word} (g : Separate T) (r : run (chron T) w = some y) :
    Nice ⟨w,chron T⟩ :=
  ⟨g.chr.one,g.chr.dst,g.srt,fun x => ⟨_,(run_iff _ _ _).mp r x⟩⟩

theorem physical_info {v : Fin G.N} (h : (G.node v).timed? = some p) :
    (G.node v).isPhys = true ∧ (G.node v).time = p.t ∧
    (∀ r ∈ p.us, r.x = (G.node v).site) ∧ ∃ r, p.us = [r] := by
  cases e : G.node v with
  | station => simp [e,FHG.Node.timed?] at h
  | phys =>
    rw [e,FHG.Node.timed?,Option.some.injEq] at h
    subst p
    exact ⟨rfl,rfl,fun r hr => by rw [List.mem_singleton.mp hr]; rfl,_,rfl⟩

theorem Based.info (h : Based d J G) (hp : p ∈ physical G) :
    (0 ≤ p.t ∧ p.t < J) ∧ (∀ r ∈ p.us, r.x ∈ sites d) ∧ ∃ r, p.us = [r] := by
  obtain ⟨v,_,e⟩ := List.mem_filterMap.mp hp
  obtain ⟨_,f,g,k⟩ := physical_info e
  exact ⟨f ▸ (h.dom v).2,fun r hr => (g r hr).symm ▸ (h.dom v).1,k⟩

theorem Based.regular (h : Based d J G) : Regular d J (physical G) := by
  refine ⟨fun _ hp => (h.info hp).1,?_,?_,?_⟩
  · intro p hp r hr
    have a := PA.mem_dom.mp ((h.info hp).2.1 r hr)
    omega
  · intro p hp
    obtain ⟨r,e⟩ := (h.info hp).2.2
    rw [e]
    exact List.pairwise_singleton _ _
  · refine List.pairwise_filterMap.mpr ((List.nodup_finRange _).imp
      (fun {v w} ne p ep q eq r hr z hz u => ?_))
    obtain ⟨a,b,c,_⟩ := physical_info ep
    obtain ⟨f,g,k,_⟩ := physical_info eq
    rw [c r hr,k z hz,bx_red (h.dom v).1,bx_red (h.dom w).1] at u
    rw [← b,← g]
    exact h.dist _ _ ne a f u

theorem Based.norm (h : Based d J G) : (physical G).map (normT d) = physical G := by
  conv_rhs => rw [← List.map_id (physical G)]
  refine List.map_congr_left fun p hp => ?_
  have e : p.us.map (reduceUnit d) = p.us := by
    conv_rhs => rw [← List.map_id p.us]
    exact List.map_congr_left fun r hr => by simp [reduceUnit,bx_red ((h.info hp).2.1 r hr)]
  simp [normT,e]

theorem Based.primary (h : Based d J G) (ℓ : List Ev) :
    primary d (base G ℓ) = chron (physical G ++ acts d ℓ) := by
  rw [FH.P84A.primary,base,List.map_append,h.norm,List.map_map]
  rfl

theorem regular (hd : 2 ≤ d) (g : Based d J G) (r : Generic J V G ℓ)
    (s : Srt ℓ) (ok : legal d ℓ) : Regular d J (base G ℓ) := by
  have n := g.regular
  refine ⟨?_,?_,?_,List.pairwise_append.mpr ⟨n.sep,?_,?_⟩⟩
  · intro p hp
    rcases List.mem_append.mp hp with t|t
    · exact n.time _ t
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
    exact ⟨(r.range _ hy).1.le,(r.range _ hy).2⟩
  · intro p hp
    rcases List.mem_append.mp hp with t|t
    · exact n.range _ t
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
    exact fun _ hu => ok_rng (ok _ hy) hu
  · intro p hp
    rcases List.mem_append.mp hp with t|t
    · exact n.unit _ t
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp t
    change y.2.units.Pairwise (fun r z => redT d r.x ≠ redT d z.x)
    cases y.2 with
    | pin => exact List.pairwise_singleton _ _
    | move x o =>
      refine List.pairwise_cons.mpr ⟨fun _ hu => ?_,List.pairwise_singleton _ _⟩
      rw [List.mem_singleton.mp hu]
      exact nbr_red hd x o
  · exact List.pairwise_map.mpr (s.imp (fun z _ _ _ _ _ => z.ne))
  · intro a ha b hb _ _ _ _ _
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    exact (r.node y hy a ha).symm

#print axioms Separate.nice
#print axioms Based.regular
#print axioms Based.norm
#print axioms Based.primary
#print axioms regular
end FH.P84A
