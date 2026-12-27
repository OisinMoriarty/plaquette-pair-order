/- Uniform geometry of every tile at every virtual subcube. -/
import FH.J20_Cost
import FH.DT_Hits
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT FH.J20
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)

variable {T : Tile} {e : Ev}


structure Grid (P : Params) (V : Box) (k : ℕ) : Prop where
  lat : V.OnLattice
  x : (V.L1:ℝ) = V.s
  y : (V.L2:ℝ) = V.s
  t : V.len = V.s
  grain : (8192:ℝ) ≤ P.B
  room : (P.B:ℝ) ≤ V.s/2^k

structure Panel (Q : Box) (T : Tile) : Prop where
  lat : Q.OnLattice
  x : |(Q.L1:ℝ)-Q.s| ≤ 256
  y : |(Q.L2:ℝ)-Q.s| ≤ 256
  t : Q.len = Q.s
  h1 : T.k1 < 2^T.j
  h2 : T.k2 < 2^T.j
  width : 8192 ≤ T.width Q

lemma grid (s : J14.Sample P₀ c S Q a b lam C) (h : (S.P.B:ℝ) ≤ Q.s/2^k)
    (o : Site) (i : Draw Q.s k cp) (t : ℝ) : Grid S.P (J12.plot Q k cp o i t) k := by
  have u := s.ok.d1.cPb
  norm_num [b₀] at u
  refine ⟨⟨?_,?_,s.cube.u,s.cube.w⟩,s.cube.s1,s.cube.s2,s.cube.s3,?_,h⟩
  · simp [J12.plot]
  · simp [J12.plot]
  · linarith [s.ok.d1.BcP]

lemma grains {x : ℤ} {d : ℝ} (p : 8192 ≤ d) (h : |(x:ℝ)-d| < 256 + 0 / 2^k) :
    |(x.toNat:ℝ)-d| ≤ 256 := by
  rw [zero_div,add_zero] at h
  have u : 0 ≤ x := by
    exact_mod_cast (show (0:ℝ) ≤ x by linarith [(abs_lt.mp h).1])
  rw [← Int.cast_natCast, Int.toNat_of_nonneg u]
  exact h.le

lemma piece {i j l : ℕ} (h : Grid P V k) (hi : i < 2^k) (hj : j < 2^k)
    (u : T ∈ allTiles P.B (subBox V k i j l)) : Panel (subBox V k i j l) T := by
  obtain ⟨_,a,b⟩ := mem_tilesAt_D.mp (mem_allTiles u).2
  have hb : 0 < P.B := by exact_mod_cast (show (0:ℝ) < P.B by linarith [h.grain])
  refine ⟨J15.sub_lat h.lat _ _ _ _,?_,?_,?_,a,b,h.grain.trans (width_ge hb h.room u)⟩
  · exact grains (h.grain.trans h.room) (FH.Fin.tile_width _ _ _ _ h.lat.1 h.lat.2.2.1 V.s
      0 (by rw [h.x,sub_self,abs_zero]) k i hi)
  · exact grains (h.grain.trans h.room) (FH.Fin.tile_width _ _ _ _ h.lat.2.1 h.lat.2.2.2 V.s
      0 (by rw [h.y,sub_self,abs_zero]) k j hj)
  · simp [subBox,h.t]

lemma member (h : Grid P V k) {p : Box × Tile} (hp : p ∈ coreTiles P V k) :
    p.1 ∈ J15.cubes V k ∧ p.1.s = V.s/2^k ∧ p.2 ∈ allTiles P.B p.1 ∧ Panel p.1 p.2 := by
  obtain ⟨q,v,w⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp w
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at v hT
  exact ⟨Finset.mem_image.mpr ⟨(q.1,q.2.1,q.2.2.1),by
    simp only [Finset.mem_product,Finset.mem_range];exact ⟨v.1.1,v.1.2.1,v.1.2.2.1⟩,rfl⟩,
    rfl,hT.1,piece h v.1.1 v.1.2.1 hT.1⟩

end FH.J21
#print axioms FH.J21.member
