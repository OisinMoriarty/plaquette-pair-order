/-
Toll: the assembly of NeedCompare. C is the difference of the torus energy and the planar sum at the
regular history behind the record; Hull.compare bounds the change of this difference for a filling by
9/80 for each marked cell, at most countE G / 2. A = 0.
-/
import FH.Toll_Need
import FH.Toll_Cells
import FH.Toll_Fill
import FH.Hull_Interface
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.CY.GT FH.RiskH.Bridge FH.RiskH.NP.General Classical
open FH.RiskH.Marked (energy countE ordinary units Presents rawM filled Interior)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-- the merged planar history; the same term as Clip.merged -/
def mix (V : CbB d J) (e : ExB d J) (ω₀ : HB d J) (U : List Timed) {n : ℕ} (ev : Fin n → Ev0 V.1)
    (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : History :=
  merge (Clip.outer V.1 (Clip.frame V ω₀.1)) ⟨(rcB V.1 e).wlo,chron (rawM V e U ev ts σ)⟩

/-- the statement of Clip.merged_view -/
def MergedView : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (V : CbB d J) (e : ExB d J) (G G₁ : Finset (MkB d J)) (P : Params) (g : ℝ)
    (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (U : List Timed)
    (ω₀ : HB d J) (X : Finset Cell), 2 ≤ d → adC P g V.1 e → extC V.1 ω₀.1 G₁ = e →
    FH.RiskH.Sync.Regular V.1 ω₀ → Interior V.1 G → Marked.Units V.1 G U → ts ∈ Ti V.1 J n → Fresh e ts →
    ∀ hc : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
    ∀ σ : Equiv.Perm (Fin n), V.1.meets X → 4*V.1.len ≤ J → 4*cdiam X ≤ d → 4*cdiam X ≤ J → 4 ≤ J →
    (∀ u ∈ U, ∀ v ∈ u.us, (v.x,⌊u.t⌋) ∉ X) → Clip.Vs X (mix V e ω₀ U ev ts σ) (⟨_,hc⟩ : HB d J)

variable {s : Data} {k : ℕ} {hor : Bool} {V : CbB d J} {e : ExB d J} {G G₁ : Finset (MkB d J)}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d} {ω₀ : HB d J} {U : List Timed}

/-- the exterior behind the record -/
def back (V : CbB d J) (ω₀ : HB d J) : FHG.ExtM := .cond (Clip.outer V.1 (Clip.frame V ω₀.1)) []
/-- the constant of the comparison -/
def base (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (ω₀ : HB d J) : ℝ :=
  energy s k hor V ∅ ω₀ - Hull.planar s k V.1 (Clip.frame V ω₀.1)

theorem ordinary_mix (σ : Equiv.Perm (Fin n)) :
    ordinary s k V.1 (back V ω₀) (rcB V.1 e) (rawM V e U ev ts σ) = Hull.planar s k V.1 (mix V e ω₀ U ev ts σ) := rfl

/-- **one filling against the regular history** -/
theorem gap (mv : MergedView) (f : Facts s) (hp : s.Period k d J) (prev : ∀ j < k, General.Good s j)
    (lo : s.R k ≤ V.1.s) (hi : V.1.s ≤ 2*s.R k) (ad : adC s.P s.g V.1 e)
    (he : extC V.1 ω₀.1 G₁ = e) (R : FH.RiskH.Sync.Regular V.1 ω₀) (f0 : Fine s.g ω₀.1)
    (hG : Interior V.1 G) (hU : Marked.Units V.1 G U) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (hc : Can J (filled V G e ev w ts)) (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts))
    (f1 : Fine s.g (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n)) :
    |(energy s k hor V ∅ ⟨_,hc⟩ - ordinary s k V.1 (back V ω₀) (rcB V.1 e) (rawM V e U ev ts σ)) -
      base s k hor V ω₀| ≤ 9/80*(cells U).card := by
  have hv := f.valid
  have z0 : s.R 0 = s.q.R₀ := by simp [Data.R,Cst.Rj]
  have r3 : 3000 ≤ s.R k := f.big.trans (z0 ▸ Hull.radius_mono hv (Nat.zero_le k))
  have hd := hp.hd
  have hJ := hp.hJ
  have d3 : 3 ≤ d := by exact_mod_cast (show (3:ℝ) ≤ d by linarith)
  have J4 : 4 ≤ J := by exact_mod_cast (show (4:ℝ) ≤ J by linarith)
  have hl : 4*V.1.len ≤ J := by
    rw [show V.1.len = V.1.s from V.2.1.2.2.2]; exact V.2.2.2.2.1
  have small : ∀ {X : Finset Cell}, (cdiam X:ℝ) ≤ 9*s.R k → 4*cdiam X ≤ d ∧ 4*cdiam X ≤ J := fun c =>
    ⟨by exact_mod_cast (show (4*cdiam _:ℝ) ≤ d by linarith),by exact_mod_cast (show (4*cdiam _:ℝ) ≤ J by linarith)⟩
  have use : ∀ {X : Finset Cell} {h : History} {ω : HB d J}, X.Nonempty → (cdiam X:ℝ) ≤ 9*s.R k →
      cls J ω.1 → Fine s.g ω.1 → Clip.Vs X h ω →
      s.Φ k X h [] = classValue (s.S d J hor k).1 ω ∅ 0 (projection d J X) := fun {X h ω} ne c cl fn v => by
    have fit : fits d J X := FH.CN.fits_small ne
      (by exact_mod_cast (show (4*cdiam X+16:ℝ) ≤ d by linarith))
      (by exact_mod_cast (show (4*cdiam X+16:ℝ) ≤ J by linarith))
    exact Hull.term hv hp f.shift ne c cl (view_pin v fn) (v.standard d3 J4 fit cl) (v.look d3)
  rw [ordinary_mix]
  exact Hull.compare hv hp prev f.big f.axis (f.inv k d J hp) V (by linarith) hi (cells U)
    (w0:=ω₀) (w1:=⟨_,hc⟩) (Clip.same_ext he hG ht hk) f0 f1
    (fun X ne m c => use ne c R.legal f0 (Clip.frame_view (by omega) V ω₀ R.legal R.plain
      (Clip.frame_in V m hl (small c).1 (small c).2 J4)))
    (fun X ne m c q => use ne c (filled_closed R.legal he hG ht hc hk) f1
      (mv d J V e G G₁ s.P s.g n ts ev w U ω₀ X (by omega) ad he R hG hU ht hf hc hk σ m hl
        (small c).1 (small c).2 J4 fun u hu v hv' =>
          cells_off q hu hv' ⟨Int.floor_le _,Int.lt_floor_add_one _⟩))

theorem units_none : Marked.Units V.1 (∅ : Finset (MkB d J)) [] := by simp [Marked.Units,unB]
theorem raw_none (σ : Equiv.Perm (Fin n)) : rawM V e [] ev ts σ = FH.RiskH.Bridge.raw V e ev ts σ := by
  simp [rawM,FH.RiskH.Bridge.raw]

/-- **CompareAt**, with A = 0. LC is not used. -/
theorem compare_all (mv : MergedView) (f : Facts s) (prev : ∀ j < k, General.Good s j) : CompareAt s k := by
  intro d J _ _ hor hp V e G n x ρ I rd _ Γ hu _
  obtain ⟨ω₀,G₁,he,R,f0⟩ := rd
  have d2 : 2 ≤ d := by
    have := hp.hd
    have := Hull.radius_low f.valid k
    exact_mod_cast (show (2:ℝ) ≤ d by linarith)
  have ρ0 : 0 ≤ Tests.total ρ := Finset.sum_nonneg fun i _ => by
    have := I.radius f.scales i
    exact Real.rpow_nonneg (by linarith) _
  refine ⟨back V ω₀,base s k hor V ω₀,0,by positivity,Clip.exterior (Clip.fit d2 he R),?_,?_⟩
  · intro m ts ev w σ ht hf _ hc hk fn
    have a := (abs_le.1 (gap (hor:=hor) mv f hp prev I.lo I.hi I.adm he R f0 I.interior hu.unit ht hf hc hk fn σ)).2
    have b := cells_price hu
    linarith
  · intro m ts ev w σ ht hf _ hc hk fn
    have a := (abs_le.1 (gap (hor:=hor) (G:=∅) (U:=[]) mv f hp prev I.lo I.hi I.adm he R f0
      (fun z hz => absurd hz (Finset.notMem_empty z)) units_none ht hf hc hk fn σ)).1
    rw [raw_none] at a
    have z : cells [] = ∅ := rfl
    rw [z,Finset.card_empty] at a
    change _ ≤ energy s k hor V ∅ (⟨filled V ∅ e ev w ts,hc⟩ : HB d J)
    norm_num at a
    linarith

theorem need_of_view [FHGR.U.Item3] (mv : MergedView) (D : FH.HI.Local) (b : SBas D) (cst : CstF)
    (rk : FHG.RankRule) : NeedCompare D b cst rk :=
  ⟨0,fun _ => ⟨0,fun _ _ _ _ => 0,1,one_pos⟩,fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ f _ _ _ _ _ prev => compare_all mv f prev⟩
end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.compare_all
#print axioms FH.RiskH.NP.Toll.need_of_view
