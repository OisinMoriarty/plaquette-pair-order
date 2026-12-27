/-
The local data required at a single contact. Only true crossing halves are on its clock. Both half-action charges and temporal word charges are viewed with the opposite normal.
-/
import FH.C8_Mirror
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}


structure Shared (P : Params) (V : Box) (k : ℕ) (u : N3) (w r : Record) (f : Face) : Prop where
  touch : Touch k u f
  wf : WellFormed (sub V k u) w
  half : ∀ b ∈ w.acts, b.kind = .half
  clock : (raw w f).clock.Sublist r.clock
  kp : ∀ T ∈ allTiles P.B (sub V k u), T.f = f →
    KP (sub V k u) w T = KP (pair V k u T).1 r (pair V k u T).2
  fl : ∀ T ∈ allTiles P.B (sub V k u), T.f = f →
    flux P (sub V k u) w T = -flux P (pair V k u T).1 r (pair V k u T).2
  bad : ∀ T ∈ allTiles P.B (sub V k u), T.f = f →
    (Bad P P.h₀ (sub V k u) w T ↔ Bad P P.h₀ (pair V k u T).1 r (pair V k u T).2)

theorem cap_triv {B : ℕ} (half : ∀ b ∈ w.acts, b.kind = .half) (W : Box) : CapOrd B W w := by
  intro T _ _ t
  have h : capsOn W w T = [] := by
    refine List.filter_eq_nil_iff.mpr fun b hb => ?_
    simp [half b (List.mem_filter.mp hb).1]
  simp [h,sumDn]

namespace Shared
variable (d : Shared P V k u w r f) (g : Mesh P c Q V k)
local notation "C" => (sub V k u)
include d

theorem feet : FeetOn C (raw w f) := by
  have hr := feetOn_of_wf _ d.wf (by rw [QG.SH.B.no_add d.half];simp)
  exact fun b hb => hr _ (List.mem_filter.mp hb).1

theorem eqKP (ht : T ∈ allTiles P.B C) (hf : T.f = f) :
    KP C (raw w f) T = KP (pair V k u T).1 r (pair V k u T).2 := by
  rw [← d.kp T ht hf,KP,KP,raw_tile,if_pos hf]

omit d in
theorem notKP (W : Box) (w : Record) (hn : T.f ≠ f) : KP W (raw w f) T = 0 := by
  rw [KP,raw_tile,if_neg hn];rfl

include g
theorem t2 (hr : X.CoreRec P a ω v V k hk r) :
    test2 P ⟨1,0,0,0⟩ V (raw w f) := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  have m := d.touch.mid hn
  let F := (tilesAt (dep P V k)).filter (fun T => T.f = f)
  let E := (coreTiles P V k).filter (fun p => p.2.j = lastLevel P.B p.1.s)
  have hT {T : Tile} (ht : T ∈ F) : T ∈ allTiles P.B C :=
    all_at (mem_filter.mp ht).1 le_rfl
  have hs : ∀ T ∈ F, pair V k u T ∈ E := by
    intro T ht
    obtain ⟨mt,hf⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨d.touch.core hn (hT ht) hf,(mem_tilesAt_D.mp mt).1⟩
  have h0 : ∑ T ∈ tilesAt (dep P V k), KP C (raw w f) T = ∑ T ∈ F, KP C (raw w f) T := by
    refine (sum_subset (filter_subset _ _) ?_).symm
    exact fun T mt nt => notKP _ _ (fun h => nt (mem_filter.mpr ⟨mt,h⟩))
  unfold test2
  dsimp only
  rw [g.last,m.kp_level g d.feet,one_mul,h0]
  refine le_trans (Nat.cast_le.mpr ?_) hr.2.2.2.t2
  rw [sum_congr (s₂:=F) rfl (g:=fun T => KP (pair V k u T).1 r (pair V k u T).2)
    (fun T ht => d.eqKP (hT ht) (mem_filter.mp ht).2)]
  exact pair_charged (G:=fun p => KP p.1 r p.2) hs (fun _ _ => Nat.zero_le _)
end Shared
end FH.C8
#print axioms FH.C8.Shared.t2
