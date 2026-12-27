/-
The permutation on each level of faces, with exact tangential
coordinates including temporal tiles and admitted half-actions.
-/
import FH.P84S_Grid
import FH.F_Cite
open scoped ENNReal
noncomputable section
namespace FH.P84S.Motion
variable (m : Motion)

def face : Face → Face
  | .x1lo => if m.x.rev then .x1hi else .x1lo
  | .x1hi => if m.x.rev then .x1lo else .x1hi
  | .x2lo => if m.y.rev then .x2hi else .x2lo
  | .x2hi => if m.y.rev then .x2lo else .x2hi
  | .tlo => if m.t.rev then .thi else .tlo
  | .thi => if m.t.rev then .tlo else .thi

def fstAxis : Face → Sign
  | .x1lo | .x1hi => m.y
  | _ => m.x

def sndAxis (f : Face) : Sign := if f.temporal then m.y else m.t

def tile (T : Tile) : Tile :=
  ⟨m.face T.f,T.j,(m.fstAxis T.f).lane T.j T.k1,(m.sndAxis T.f).lane T.j T.k2⟩

@[simp] theorem face_face (f : Face) : m.face (m.face f) = f := by
  cases f <;> first
    | solve | cases h : m.x.rev <;> simp [face,h]
    | solve | cases h : m.y.rev <;> simp [face,h]
    | solve | cases h : m.t.rev <;> simp [face,h]
@[simp] theorem face_temp (f : Face) : (m.face f).temporal = f.temporal := by
  cases f <;> simp only [face] <;> split <;> rfl
@[simp] theorem fst_face (f : Face) : m.fstAxis (m.face f) = m.fstAxis f := by
  cases f <;> simp only [face] <;> split <;> rfl
@[simp] theorem snd_face (f : Face) : m.sndAxis (m.face f) = m.sndAxis f := by
  simp [sndAxis]

variable {T : Tile} {B j : ℕ} {Q : Box}

lemma tile_tile (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) : m.tile (m.tile T) = T := by
  simp only [tile,face_face,fst_face,snd_face,Sign.lane_lane _ h1,Sign.lane_lane _ h2]

theorem tile_at (h : T ∈ tilesAt j) : m.tile T ∈ tilesAt j := by
  obtain ⟨e,h1,h2⟩ := mem_tilesAt.mp h
  subst j
  exact mem_tilesAt.mpr ⟨rfl, Sign.lane_bound _ h1,Sign.lane_bound _ h2⟩

theorem tile_all (h : T ∈ allTiles B Q) : m.tile T ∈ allTiles B (m.box Q) := by
  obtain ⟨e,h1,h2⟩ := R7.mem_all.mp h
  exact R7.mem_all.mpr ⟨e,Sign.lane_bound _ h1,Sign.lane_bound _ h2⟩

theorem tile_inv (h : T ∈ allTiles B Q) : m.tile (m.tile T) = T :=
  m.tile_tile (R7.mem_all.mp h).2.1 (R7.mem_all.mp h).2.2

theorem region {P : Params} {H : ℝ≥0∞} {lam : Record} {a : Action}
    (ha : Admitted P H Q lam) (hi : a ∈ lam.acts) (ht : T ∈ allTiles P.B Q) :
    faceFoot (m.face T.f) (m.site a.u.x) (m.t.real a.t) ∈ (m.tile T).region (m.box Q) ↔
    faceFoot T.f a.u.x a.t ∈ T.region Q := by
  obtain ⟨hj,h1,h2⟩ := R7.mem_all.mp ht
  obtain ⟨f,j,k1,k2⟩ := T
  cases f <;> simp only [tile,face] <;> split <;>
    simp only [Tile.region,faceFoot,Set.mem_prod,fstAxis,sndAxis,Face.temporal,
      Bool.false_eq_true,if_true,if_false,m.spatial1 Q h1,m.spatial2 Q h1,
      m.spatial2 Q h2,m.time_member Q ha hi hj h2]

theorem temp_sites (ht : T ∈ allTiles B Q) (hf : T.f.temporal = true) (x : Site) :
    m.site x ∈ (m.tile T).sites (m.box Q) ↔ x ∈ T.sites Q := by
  obtain ⟨hj,h1,h2⟩ := R7.mem_all.mp ht
  obtain ⟨f,j,k1,k2⟩ := T
  cases f <;> simp only [Face.temporal] at hf <;> try contradiction
  all_goals
    simp only [Tile.sites,Finset.mem_filter,sites,tile,face]
    split <;> simp only [Tile.region,Set.mem_prod,fstAxis,sndAxis,Face.temporal,
      if_true,m.spatial1 Q h1,m.spatial2 Q h2]

end FH.P84S.Motion
#print axioms FH.P84S.Motion.tile_at
#print axioms FH.P84S.Motion.tile_all
#print axioms FH.P84S.Motion.tile_inv
#print axioms FH.P84S.Motion.region
#print axioms FH.P84S.Motion.temp_sites
