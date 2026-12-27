/-
  Port regularity follows from the elementary tiles. Integer and
  parity totals add over children. Mixed-difference rounding is exact
  on the root and has uniformly bounded error on every coarser tile.
-/
import FH.SH_BPrefix
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin Finset Classical
variable {W : Box} {P : Params} {T : Tile} {l : Record} {f : Face} {Pal : Palette}
    {G : Type} [AddCommGroup G] {N : ℤ} {p : ZMod 2}

def valAt (e : Letter → G) (W : Box) (l : Record) (T : Tile) : G :=
  if T.f.temporal then ∑ x ∈ T.sites W, e ((if T.f = .tlo then l.wlo else l.whi) x)
  else if pos T.f then -onSum W l (diff e) T else onSum W l (diff e) T

theorem val_root (h : FeetOn W l) (e : Letter → G) (f : Face) :
    valAt e W l ⟨f,0,0,0⟩ = amount e W l f := by
  by_cases hf : f.temporal = true
  · simp only [valAt, amount, hf, if_true, top_sites hf]
  · simp only [valAt, amount, hf, Bool.false_eq_true, if_false, onSum, root_side h]

theorem val_children (hw : W.OnLattice) (e : Letter → G) (l : Record) (T : Tile) :
    valAt e W l T = ∑ c, valAt e W l (child T c) := by
  by_cases hf : T.f.temporal = true
  · simp only [valAt, child, hf, if_true, Tile.sites, sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => kids_ind hw T.f T.j (T.k1, T.k2) _ _
  · simp only [valAt, child, hf, Bool.false_eq_true, if_false]
    by_cases hp : pos T.f = true
    · simp only [hp, if_true]; rw [sum_neg_distrib]; exact congrArg Neg.neg (onSum_kids hw l (diff e) T.f T.j (T.k1,T.k2))
    · simp only [hp, Bool.false_eq_true, if_false]; exact onSum_kids hw l (diff e) T.f T.j (T.k1,T.k2)

theorem add_down (g g' : Tile → G) (h : ∀ T, g T = ∑ c, g (child T c))
    (h' : ∀ T, g' T = ∑ c, g' (child T c)) {J : ℕ}
    (he : ∀ T ∈ tilesAt J, T.f = f → g T = g' T)
    (hj : T.j ≤ J) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) (hf : T.f = f) :
    g T = g' T := by
  have aux (n : ℕ) : ∀ T : Tile, T.j + n = J → T.k1 < 2^T.j → T.k2 < 2^T.j → T.f = f → g T = g' T := by
    induction n with
    | zero =>
      intro t ht h1 h2 hf
      exact he t (mem_tilesAt_D.2 ⟨ht, ht ▸ h1, ht ▸ h2⟩) hf
    | succ n ih =>
      intro t ht h1 h2 hf
      rw [h t, h' t]
      exact sum_congr rfl fun c _ => ih (child t c) (by dsimp [child]; omega)
        (child_bounds h1 h2 c).1 (child_bounds h1 h2 c).2 hf
  exact aux (J-T.j) T (by omega) h1 h2 hf

theorem actual_flux (hl : ∀ a ∈ l.acts, a.f.temporal = false) (P : Params) (T : Tile) :
    flux P W l T = oriented T.f (((valAt Letter.n W l T : ℤ) : ℝ) -
      if T.f.temporal then P.ν * (T.sites W).card else 0) := by
  have h0 (ht : T.f.temporal = true) : onTile W l T = [] := by
    refine List.filter_eq_nil_iff.2 fun a ha => ?_
    rw [decide_eq_true_eq]
    intro e
    exact Bool.false_ne_true ((hl a ha).symm.trans (e.1 ▸ ht))
  rcases T with ⟨f,j,i,k⟩
  cases f <;> simp [flux, oriented, pos, valAt, Face.temporal, onSum, sumDn,
    NP, count, Unit1.dn, h0] <;> rfl

structure Leaf (Pal : Palette) (P : Params) (W : Box) (l : Record)
    (N : ℤ) (p : ZMod 2) (T : Tile) : Prop where
  lat : T.f.temporal = false → StdLateral Pal W l T
  tem : T.f.temporal = true → StdTemporal Pal W (if T.f = .tlo then l.wlo else l.whi) T
  n : valAt Letter.n W l T = target P W N T
  par : valAt Letter.par W l T = paint p T

theorem anchor_error (hw : W.OnLattice) (hs : 0 < W.s) (hl : ∀ a ∈ l.acts, a.f.temporal = false)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j)
    (hn : valAt Letter.n W l T = target P W N T) :
    |flux P W l T - anchor P W T.f N * T.width W^2| ≤ 4 := by
  rw [actual_flux hl, hn, anchor]
  have he := abs_le.1 (target_error hw hs h1 h2 P N)
  unfold oriented
  split <;> rw [abs_le] <;> constructor <;> linarith

theorem for_all (hw : W.OnLattice) (hs : 0 < W.s) (hl : ∀ a ∈ l.acts, a.f.temporal = false)
    (hL1 : (W.L1 : ℝ) = W.s) (hL2 : (W.L2 : ℝ) = W.s) (he : FeetOn W l)
    (h : ∀ T ∈ tilesAt (lastLevel P.B W.s), T.f = f → Leaf Pal P W l N p T) :
    RegFace Pal P W l f (anchor P W f N) ∧ amount Letter.n W l f = N ∧ amount Letter.par W l f = p := by
  have hn (T : Tile) := add_down (valAt Letter.n W l) (target P W N)
    (val_children hw _ _) (target_children _ _ _)
    (fun t ht hf => (h t ht hf).n) (T := T)
  have hp (T : Tile) := add_down (valAt Letter.par W l) (paint p)
    (val_children hw _ _) (paint_children _) (fun t ht hf => (h t ht hf).par) (T := T)
  refine ⟨⟨fun h0 T hT hf => (h _ hT hf).lat (by rw [hf]; exact h0), fun h0 T hT hf => ?_,
      fun T hT hf => ?_⟩, ?_, ?_⟩
  · rw [← hf]; exact (h _ hT hf).tem (by rw [hf]; exact h0)
  · obtain ⟨hj, ht⟩ := mem_allTiles hT
    obtain ⟨-, h1, h2⟩ := mem_tilesAt_D.1 ht
    rw [← hf]; exact anchor_error hw hs hl h1 h2 (hn T hj h1 h2 hf)
  · rw [← val_root he, hn _ (by simp) (by simp) (by simp) rfl, target_root P N f hL1 hL2]
  · rw [← val_root he, hp _ (by simp) (by simp) (by simp) rfl]
    simp [paint]

#print axioms for_all
end FH.QG.SH.B
