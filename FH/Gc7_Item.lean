/-
FH.Gc7_Item. Range 2 from the fixed-rate field and zero-field rate estimates.
-/
import FH.Gc7_Band
import FH.W_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}
variable [FHGR.U.Item3]
open FHGR.U.X

open FH.R6 FH.HI FH.P FH.PA FHGR.U.W

set_option maxHeartbeats 1500000 in
theorem of_band {D : Local} (hD : D.Good) (b : SBas D) (cst : CstF)
    (hr : FHGR.RkCh rk) (pc : FHGR.Pbd (modelP D (prefB D b cst)))
    (cy : C10yS rk (modelP D (prefB D b cst))) (p : 0 < C)
    (hb : Band rk (modelP D (prefB D b cst)) C) :
    Cmp7 rk (modelP D (prefB D b cst)) := by
  let M := modelP D (prefB D b cst)
  obtain ⟨Cp,_,pc⟩ := pc
  obtain ⟨tw,w⟩ := HX.Ex.prm_bd hD (prefB D b cst)
  refine ⟨C+1,by positivity,?_⟩
  intro F hf ht s₀ C₁₇ Cl CK h
  obtain ⟨tp,pb⟩ := pc F hf.ok ht
  obtain ⟨tn,n⟩ := Sc7.norm_of_stages hf ht cy Cl C₁₇
  obtain ⟨tb,r⟩ := hb F hf ht s₀ C₁₇ Cl CK h
  obtain ⟨U,small⟩ := budget hf.ok p Cp h
  let ts : FHG.Thr := ⟨U,fun _ _ _ _ => 1,1,one_pos⟩
  refine ⟨((tw.sup tp).sup (tn.sup tb)).sup ts,1,by norm_num,le_rfl,?_⟩
  intro Cy hc
  obtain ⟨dn,kn⟩ := n Cy hc
  obtain ⟨db,kb⟩ := r Cy hc
  obtain ⟨ds,ks⟩ := small Cy hc
  obtain ⟨dy,ky⟩ := Tm7.large hf.ok (show 0 < 6*Cy by positivity)
  refine ⟨max (max dn db) (max ds dy),?_⟩
  intro q hq μ m d g y j u hd dat hu l loc Q lam ext sq side ad he
  simp only [max_le_iff] at hd
  obtain ⟨h1,h2,h3⟩ := ky d hd.2.2
  have yy : y.nm ≤ 1/24 := by linarith only [h3,dat.h_y]
  obtain ⟨h0,hb,hm,hv⟩ := w F hf q hq.left.left.left d μ m h1 dat.h_i dat.h_sub
  have pr := pb q hq.left.left.right d μ m h1 dat.h_i
  have g0 : 0 < g := (Real.exp_pos _).trans_le dat.h_g11.1
  have g1 := dat.h_g11.2.trans_lt h2
  have sz : U ≤ u := by
    have : U ≤ q.Df := hq.right.Df.1
    linarith [hq.Df.2]
  obtain ⟨R,v⟩ := ks d hd.2.1 M q μ m u g y Q lam sz dat.h_g11 dat.h_y l pr sq side ad
  have delta := kb q hq.left.right.right μ m d g y j u hd.1.2 dat hu l loc Q lam ext sq side ad he
  have norm := kn q hq.left.right.left s₀ CK μ m d g y j u hd.1.1 dat
    (fun X x k => prefB_zero _ _ X x k)
  have a : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have z : 1 ≤ q.r₀ := (Real.one_le_exp (by positivity)).trans hq.r
  exact at_wall loc sq side ad he g0 g1 l (by linarith only [hm,hb]) hv yy hr z a h0 hb
    (fun x k => prefB_empty x k) norm v delta

theorem item {D : Local} (hD : D.Good) (b : SBas D) (cst : CstF)
    {rk₀ : FH.B.RankRule} (bc : PartBC rk₀ (modelP D (prefB D b cst)))
    (pc : FHGR.Pbd (modelP D (prefB D b cst)))
    (ar : RS16.Rate7 (FH.T.pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)))
    (af : Field (FH.T.pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst))) :
    Cmp7 (FH.T.pull (FH.W.rkF rk₀)) (modelP D (prefB D b cst)) := by
  obtain ⟨_,p,v⟩ := band ar af
  exact of_band hD b cst (field_rkc bc) pc (field_c10y bc) p v

#print axioms of_band
#print axioms item
end FH.Gc7
