/-
Integer translations of boxes, phase offsets, site sets and tile intervals.
-/
import FH.G_Base
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Translate
open Classical
open FHG (V3)
variable {Q : Box} {a : Site} {j : ℤ} {l m : Record}
variable {P : Params} {T : Tile} {c : Tol} {H : ℝ≥0∞}

def shift (a : Site) (j : ℤ) (Q : Box) : Box :=
  { Q with x1 := Q.x1 + a.1, x2 := Q.x2 + a.2, t0 := Q.t0 + j, ph := { Q.ph with o := Q.ph.o + a } }

def adjust (a : Site) (ph : Phase) : Phase := { ph with o := ph.o - a }

def point (a : Site) (j : ℤ) : V3 := (a.1,a.2,j)

theorem rnd_shift (o k : ℤ) (u : Bool) (x : ℝ) :
    FHG.rndR (o+k) u (x+k) = FHG.rndR o u x + k := by
  unfold FHG.rndR
  push_cast
  rw [show x + k - (o+k:ℝ) = x-o by ring]
  split_ifs <;> ring

theorem candidate (a : Site) (j : ℤ) (ph : Phase) (x : V3) (u : ℝ) (v : V3) :
    shift a j (FHG.cand (adjust a ph) x u v) = FHG.cand ph (x + point a j) u v := by
  have h (o k : ℤ) (x b : ℝ) :
      FHG.rndR (o-k) (ph.up1) (x + 1/2 + b - FHG.Lof u / 2) + k =
        FHG.rndR o (ph.up1) (x + k + 1/2 + b - FHG.Lof u / 2) := by
    rw [← rnd_shift,sub_add_cancel]
    congr 1
    ring
  have h' (o k : ℤ) (x b : ℝ) :
      FHG.rndR (o-k) (ph.up2) (x + 1/2 + b - FHG.Lof u / 2) + k =
        FHG.rndR o (ph.up2) (x + k + 1/2 + b - FHG.Lof u / 2) := by
    rw [← rnd_shift,sub_add_cancel]
    congr 1
    ring
  simp only [shift,FHG.cand,adjust,point,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    h,h',show x.2.2+v.2.2-u/2+j = x.2.2+j+v.2.2-u/2 by ring]
  congr 2
  · abel

theorem round_shift (o k : ℤ) (u : Bool) (x : ℚ) :
    roundTo (o+k) u (x+k) = roundTo o u x + k := by
  unfold roundTo
  push_cast
  rw [show x + k - (o+k:ℚ) = x-o by ring]
  split_ifs <;> ring

theorem plane_shift (o k : ℤ) (u : Bool) (lo hi : ℤ) (n i : ℕ) :
    xplane (o+k) u (lo+k) (hi+k) n i = xplane o u lo hi n i + k := by
  induction n generalizing i with
  | zero => simp only [xplane]; split_ifs <;> rfl
  | succ n ih =>
    simp only [xplane,ih]
    split_ifs
    · rfl
    · rw [← round_shift]
      congr 1
      push_cast
      ring

theorem site (x : Site) : x + a ∈ (shift a j Q).sites ↔ x ∈ Q.sites := by
  simp only [Box.sites,shift,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add]
  omega

theorem sites (a : Site) (j : ℤ) (Q : Box) :
    (shift a j Q).sites = Q.sites.image (· + a) := by
  ext x
  rw [Finset.mem_image]
  constructor
  · intro hx
    exact ⟨x-a,(site (a:=a) (j:=j) _).mp (by simpa using hx),sub_add_cancel _ _⟩
  · rintro ⟨x,hx,rfl⟩
    exact (site _).mpr hx

theorem iv1 (x : ℝ) (n i : ℕ) :
    x + a.1 ∈ ivl1 (shift a j Q) n i ↔ x ∈ ivl1 Q n i := by
  simp only [ivl1,shift,Prod.fst_add,show Q.x1+a.1+Q.L1 = Q.x1+Q.L1+a.1 by ring,
    plane_shift,Set.mem_Ico,Int.cast_add]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem iv2 (x : ℝ) (n i : ℕ) :
    x + a.2 ∈ ivl2 (shift a j Q) n i ↔ x ∈ ivl2 Q n i := by
  simp only [ivl2,shift,Prod.snd_add,show Q.x2+a.2+Q.L2 = Q.x2+Q.L2+a.2 by ring,
    plane_shift,Set.mem_Ico,Int.cast_add]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem ivt (x : ℝ) (n i : ℕ) :
    x + j ∈ ivlt (shift a j Q) n i ↔ x ∈ ivlt Q n i := by
  simp only [ivlt,tplane,shift,Set.mem_Ico]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

def tag (a : Site) (j : ℤ) (f : Face) (p : ℝ × ℝ) : ℝ × ℝ :=
  match f with
  | .x1lo | .x1hi => (p.1+a.2,p.2+j)
  | .x2lo | .x2hi => (p.1+a.1,p.2+j)
  | .tlo | .thi => (p.1+a.1,p.2+a.2)

theorem region (T : Tile) (p : ℝ × ℝ) :
    tag a j T.f p ∈ T.region (shift a j Q) ↔ p ∈ T.region Q := by
  cases T with | mk f n i k =>
    cases f <;> simp only [tag,Tile.region,Set.mem_prod,iv1,iv2,ivt]

theorem tile_sites (h : T.f.temporal = true) (a : Site) (j : ℤ) (Q : Box) :
    T.sites (shift a j Q) = (T.sites Q).image (· + a) := by
  unfold Tile.sites
  rw [sites,Finset.filter_image]
  refine congrArg (Finset.image (· + a)) (Finset.filter_congr fun x _ => ?_)
  have e := region (a:=a) (j:=j) (Q:=Q) T ((x.1:ℝ),x.2)
  have he : tag a j T.f ((x.1:ℝ),x.2) = (((x+a).1:ℝ),((x+a).2:ℝ)) := by
    cases hT : T.f <;> simp [Face.temporal,hT] at h <;> simp [tag]
  rw [he] at e
  exact e

end FH.RiskH.Translate
#print axioms FH.RiskH.Translate.candidate
#print axioms FH.RiskH.Translate.tile_sites

