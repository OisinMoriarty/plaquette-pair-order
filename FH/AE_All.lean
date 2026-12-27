/-
Exact shift-independent registration, valid from the single-grain threshold b₀.
-/
import FH.AE_Axes
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
open Classical
variable {Q V : Box} {P : Params} {j k i B : ℕ} {u r z : ℝ}
variable {ph : Phase} {x v : V3} {T : Tile} {W : Panel}

theorem side_t {f : Face} (ph : Phase) (hf : f = .tlo ∨ f = .thi)
    (hr : 256 ≤ u/2^j) (hi : i < 2^j) (hk : k < 2^j) :
    ∃ W : Panel, Registered W ph u ⟨f,j,i,k⟩ := by
  obtain ⟨A,s⟩ := strip ph.o.1 ph.up1 hr hi
  obtain ⟨B,t⟩ := strip ph.o.2 ph.up2 hr hk
  have hu : 0 < u := by
    simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mp (by linarith : 0 < u/2^j)
  let e : ℝ := if f = .tlo then 0 else u
  let W : Panel := ⟨2,A.left,B.left,e,A.wide,B.wide,0⟩
  have e0 : 0 ≤ e := by unfold e;split <;> linarith
  have e1 : e + 0 ≤ u := by unfold e;split <;> linarith
  refine ⟨W,fun Q a => ?_,⟨le_rfl,fun _ => s.size,fun _ => t.size,fun h => False.elim (h rfl)⟩,?_⟩
  · have geo : ∀ z, tang f z ∈ Tile.region Q ⟨f,j,i,k⟩ ↔ hit W Q z := by
      intro z
      have g := at_x (W:=W) a s rfl rfl z.1
      have b := at_y (W:=W) a t rfl rfl z.2.1
      rcases hf with rfl|rfl <;> exact and_congr g b
    refine ⟨?_,?_,foot_from_geo geo,geo,s.start,?_,t.start,?_,e0,le_rfl,?_⟩
    · rcases hf with rfl|rfl <;> rfl
    · rcases hf with rfl|rfl <;> simp [normal,W,e,facePlane,Box.t1,a.time]
    · rw [a.l1]; exact s.stop
    · rw [a.l2]; exact t.stop
    rw [a.time]; exact e1
  change 0 ≤ 2*(u/2^j)
  linarith

theorem patch_embedding : PatchEmbedding := by
  intro ph x u j T hr hT
  obtain ⟨⟨f,i,k⟩,ha,rfl⟩ := Finset.mem_image.1 hT
  simp only [Finset.mem_product,Finset.mem_range] at ha
  obtain ⟨_,hi,hk⟩ := ha
  have hu : 0 < u := by
    simpa using (lt_div_iff₀ (by positivity : (0:ℝ) < 2^j)).mp (by linarith : 0 < u/2^j)
  have p : ∃ W : Panel, Registered W ph u ⟨f,j,i,k⟩ := by
    cases f
    · exact side_x ph (.inl rfl) hr hi hk
    · exact side_x ph (.inr rfl) hr hi hk
    · exact side_y ph (.inl rfl) hr hi hk
    · exact side_y ph (.inr rfl) hr hi hk
    · exact side_t ph (.inl rfl) hr hi hk
    · exact side_t ph (.inr rfl) hr hi hk
  obtain ⟨W,w⟩ := p
  exact ⟨W,fun v => w.fits _ (phase_box ph x hu v),w.small rfl hr⟩

#print axioms side_t
#print axioms patch_embedding
end FH.QG.SH.MF.Tr.R12
