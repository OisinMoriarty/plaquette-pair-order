/-
The torus weight on a word factors at the cut. Free amplitudes, hopping
tilt and skew are carried by the moves. Occupation and potential split
through the exterior reference.
-/
import FH.P84T_Bill
import FH.P84T_Wall
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu FH.BR
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
open FH.RiskF
open FHG (Fld)
open FH.P84A (TemplateT MixT LocalCut Centered legal reduceEv)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {A : Fold d J G} {W : Window G}
  {fee : ℝ} {L I ℓ : List Ev} {i j : PA.KT d} {K : List Timed}
  {P : Params} {g : ℝ} {y : Fld} {Φ : FHG.MPot} {ε : ℝ}

def twist (y : Fld) (ℓ : List Ev) : ℝ≥0∞ :=
  (ℓ.map fun a => ENNReal.ofReal (1+y.s*FHG.skw y.hor a.2)).prod
def heat (P : Params) (g : ℝ) (y : Fld) (ℓ : List Ev) : ℝ≥0∞ :=
  ENNReal.ofReal (ℓ.map (ampL P g y.vec)).prod * twist y ℓ

theorem ampl_nn (hg : 0 ≤ g) (P : Params) (b : Fin 3 → ℝ) (a : Ev) : 0 ≤ ampL P g b a := by
  have := P.hτ
  unfold ampL
  cases a.2 <;> simp only [amplitude] <;> positivity

theorem twist_lst (y : Fld) {n : ℕ} (t : Fin n → ℝ) (e : Fin n → FreeEvent) :
    FHG.skewF y ⟨n,t,e⟩ = twist y (lst t e) := by
  unfold twist FHG.skewF lst
  rw [List.map_ofFn,List.prod_ofFn]
  rfl

theorem twist_pack (y : Fld) (ℓ : List Ev) : FHG.skewF y (pack ℓ) = twist y ℓ := by
  rw [show pack ℓ = ⟨_,(pack ℓ).2.1,(pack ℓ).2.2⟩ from rfl,twist_lst]
  exact congrArg _ (unroll_pack ℓ)

theorem heat_mix (hg : 0 ≤ g) (P : Params) (y : Fld) (m : MixT d J Q L I ℓ) :
    heat P g y ℓ = heat P g y L * heat P g y I := by
  have a : (I.map (reduceEv d J)).map (ampL P g y.vec) = I.map (ampL P g y.vec) := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨t,_|_⟩ <;> rfl
  have b : (I.map (reduceEv d J)).map (fun a => ENNReal.ofReal (1+y.s*FHG.skw y.hor a.2)) =
      I.map fun a => ENNReal.ofReal (1+y.s*FHG.skw y.hor a.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => ?_
    rcases e with ⟨t,_|_⟩ <;> rfl
  unfold heat twist
  rw [(m.perm.map _).prod_eq,(m.perm.map _).prod_eq,List.map_append,List.map_append,
    List.prod_append,List.prod_append,a,b,
    ENNReal.ofReal_mul (prod_nn _ (ampl_nn hg P y.vec) L)]
  exact mul_mul_mul_comm _ _ _ _

def torusE (P : Params) (y : Fld) (Φ : FHG.MPot) (d J : ℕ) (G : FHG.Graph)
    (i : PA.KT d) (ℓ : List Ev) : ℝ :=
  P.τ*P.μ*P84A.occupied d J (P84A.base G ℓ) i +
    y.vec 2*(P84A.occupied d J (P84A.base G ℓ) i - P.ν*(FHG.tbox d J).vol) +
    FHG.PhiT Φ d J (FHG.perW i) (P84A.base G ℓ) G.marks

theorem path_base (d J G i ℓ) : (path d J G i ℓ).base = P84A.base G ℓ := by
  have a := P84A.rec_base d J G i (pack ℓ).2.1 (pack ℓ).2.2
  rw [show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ] at a
  exact a

theorem weight_path (hg : 0 ≤ g) (hd : 0 < d) (b : P84A.Based d J G) (i ℓ) :
    FHG.weightT P g y Φ (path d J G i ℓ) =
      if legal d ℓ ∧ run (P84A.primary d (P84A.base G ℓ)) (FHG.perW i) = some (FHG.perW i)
      then heat P g y ℓ * expE (torusE P y Φ d J G i ℓ) else 0 := by
  unfold FHG.weightT
  have v := path_valid hd b i ℓ
  by_cases h : legal d ℓ ∧ run (P84A.primary d (P84A.base G ℓ)) (FHG.perW i) = some (FHG.perW i)
  · rw [if_pos h]
    refine (if_pos (v.mpr h)).trans ?_
    rw [path_occ b,path_base]
    change ENNReal.ofReal ((∏ z, amplitude P g ((pack ℓ).2.2 z)) * Real.exp (_ +
      (∑ k, y.vec k * current P (FHG.tbox d J) (pack ℓ).2.2 _ k) + _)) * FHG.skewF y (pack ℓ) = _
    rw [cur_eq,twist_pack]
    have e : (∏ z, amplitude P g ((pack ℓ).2.2 z)) * Real.exp (∑ z, mvE y.vec ((pack ℓ).2.2 z)) =
        (ℓ.map (ampL P g y.vec)).prod := by
      rw [Real.exp_sum,← Finset.prod_mul_distrib]
      conv_rhs => rw [← show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ]
      rw [lst,List.map_ofFn,List.prod_ofFn]
      rfl
    unfold heat expE torusE
    rw [mul_right_comm (ENNReal.ofReal _) (twist y ℓ),
      ← ENNReal.ofReal_mul (prod_nn _ (ampl_nn hg P y.vec) ℓ),← e,
      mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
    refine congrArg (fun r => ENNReal.ofReal (_*Real.exp r) * twist y ℓ) ?_
    change _ + _ + FHG.PhiT Φ d J (FHG.perW i) (P84A.base G ℓ) G.marks = _
    ring
  · rw [if_neg h]
    exact if_neg (mt v.mp h)

/-- list density of a local window, skew included -/
def cell (P : Params) (g : ℝ) (y : Fld) (Ψ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) (I : List Ev) : ℝ≥0∞ := wL P g y.vec Ψ Q w w' pres I * twist y I

theorem kernel_mass (P : Params) (g : ℝ) (y : Fld) (Ψ : History → ℝ) (Q : Box) (w w' : Word)
    (pres : List Timed) (f : FreeList → ℝ≥0∞) :
    FHG.kernelF P g y.vec Ψ Q w w' pres (fun l => FHG.skewF y l * f l) =
      mass Q (fun I => cell P g y Ψ Q w w' pres I * f (pack I)) := by
  rw [mass_eq,FHG.kernelF]
  refine tsum_congr fun n => tsum_congr fun e => lintegral_congr fun t => ?_
  dsimp only
  rw [weight_wL,twist_lst,cell,pack_lst,mul_assoc]

/-- energy of the exterior, common to every filling -/
def outE (P : Params) (y : Fld) (Φ : FHG.MPot) (z : TemplateT d J Q G L j) : ℝ :=
  P.τ*P.μ*z.auxO + y.vec 2*(z.auxO-P.ν*((FHG.tbox d J).vol-Q.vol)) + outerPhi Φ z

def oldCell (P : Params) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (z : TemplateT d J Q G L j)
    (M : FHG.Graph) : Pay :=
  cell P g y (FHG.PhiOnM Φ Q .open_ M.marks) Q z.start z.stop (FHG.presG Q z.bare M)

def newCell (P : Params) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (z : TemplateT d J Q G L j)
    (M : FHG.Graph) : Pay :=
  cell P g y (FHG.PhiOnM Φ Q .open_ []) Q z.start z.stop (z.wall actual M).timed

theorem old_events (z : TemplateT d J Q G L j) (M : FHG.Graph) (I : List Ev) :
    chron (FHG.presG Q z.bare M ++ I.map tmE) = events z.bare Q (FH.T.tG M) I := by
  rw [← FH.T.presG_eq,no_caps z.plain_bare]
  rfl

theorem new_events (z : TemplateT d J Q G L j) (M : FHG.Graph) (I : List Ev) :
    chron ((z.wall actual M).timed ++ I.map tmE) =
      events (z.wall actual M) Q FH.Graph.empty I := by
  have no : nodes Q FH.Graph.empty = [] := rfl
  rw [events,no,List.append_nil]

theorem cell_on {Ψ : History → ℝ} {w w' : Word} {pres : List Timed} (hg : 0 ≤ g)
    (h : (∀ e ∈ I, e.2.ok Q.sites) ∧ ∃ v, run (chron (pres ++ I.map tmE)) w = some v ∧
      ∀ x ∈ Q.sites, v x = w' x) :
    cell P g y Ψ Q w w' pres I = heat P g y I *
      expE (P.τ*P.μ*occupation Q w (chron (pres ++ I.map tmE)) +
        y.vec 2*(occupation Q w (chron (pres ++ I.map tmE))-P.ν*Q.vol) +
        Ψ ⟨w,chron (pres ++ I.map tmE)⟩) := by
  unfold cell wL heat expE
  dsimp only
  rw [if_pos h,ENNReal.ofReal_mul (prod_nn _ (ampl_nn hg P y.vec) I)]
  exact mul_right_comm _ _ _

variable {z : TemplateT d J Q G L j}

/-- the old weight is at most the exterior times the old local density -/
theorem weight_old (hg : 0 ≤ g) (O : Soft ε Φ) (loose : Loose Φ) (hd : Even d)
    (q : Centered d J Q) (E : P84T.Exit A W Q fee)
    (h : LocalCut d J Q actual G (Cut.localG A W) E.toCut.after.graph K)
    (m : MixT d J Q L I ℓ) (f : P84A.Generic J Q G ℓ) (v : P84A.Ready d J Q G ℓ i j) :
    FHG.weightT P g y Φ (path d J G i ℓ) ≤
      heat P g y L * expE (outE P y Φ z) * expE (3*chargesT A W Q) *
        oldCell P g y Φ z (Cut.localG A W) I := by
  obtain ⟨a,s⟩ := z.forward h m f v
  have b := (abs_le.mp (bill_before O loose hd q E h s)).2
  have o := s.occ h (chron_so _)
  rw [weight_path hg q.pos (based A),if_pos ⟨v.1,v.2.closed⟩,heat_mix hg P y m,oldCell,
    cell_on hg (by rw [old_events]; exact a),old_events]
  have t : torusE P y Φ d J G i ℓ ≤ outE P y Φ z + 3*chargesT A W Q +
      (P.τ*P.μ*occupation Q z.start (events z.bare Q (FH.T.tG (Cut.localG A W)) I) +
        y.vec 2*(occupation Q z.start (events z.bare Q (FH.T.tG (Cut.localG A W)) I)-P.ν*Q.vol) +
        FHG.PhiOnM Φ Q .open_ (Cut.localG A W).marks
          ⟨z.start,events z.bare Q (FH.T.tG (Cut.localG A W)) I⟩) := by
    unfold torusE outE
    rw [o]
    linarith only [b]
  refine (mul_le_mul_left' (expE_le t) _).trans_eq ?_
  rw [expE_add,expE_add]
  ac_rfl

/-- every filling of the capped wall is a history of the cut graph -/
theorem weight_new (hg : 0 ≤ g) (O : Soft ε Φ) (loose : Loose Φ) (hd : Even d)
    (q : Centered d J Q) (E : P84T.Exit A W Q fee)
    (h : LocalCut d J Q actual G (Cut.localG A W) E.toCut.after.graph K)
    (m : MixT d J Q L I ℓ) (f : P84A.Generic J Q E.toCut.after.graph ℓ)
    (a : newCell P g y Φ z (Cut.localG A W) I ≠ 0) :
    ∃ i, P84A.Ready d J Q E.toCut.after.graph ℓ i j ∧
      z.Seen (P84A.base E.toCut.after.graph ℓ) i
        (events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I) ∧
      heat P g y L * expE (outE P y Φ z) * newCell P g y Φ z (Cut.localG A W) I ≤
        expE (3*chargesT A W Q) * FHG.weightT P g y Φ (path d J E.toCut.after.graph i ℓ) := by
  have k : Valid Q (z.wall actual (Cut.localG A W)) FH.Graph.empty I := by
    by_contra n
    refine a ?_
    unfold newCell cell wL
    dsimp only
    rw [new_events]
    exact (congrArg (· * twist y I) (if_neg n)).trans (zero_mul _)
  obtain ⟨i,⟨v,s⟩,_⟩ := z.backward h m f k
  refine ⟨i,v,s,?_⟩
  have b := (abs_le.mp (bill_after O loose hd q E h s)).1
  have o := s.occ h (chron_so _)
  rw [weight_path hg q.pos (based E.recut),if_pos ⟨v.1,v.2.closed⟩,heat_mix hg P y m,newCell,
    cell_on hg (by rw [new_events]; exact k),new_events]
  have t : outE P y Φ z + (P.τ*P.μ*occupation Q z.start
        (events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I) +
        y.vec 2*(occupation Q z.start
          (events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I)-P.ν*Q.vol) +
        FHG.PhiOnM Φ Q .open_ [] ⟨z.start,
          events (z.wall actual (Cut.localG A W)) Q FH.Graph.empty I⟩) ≤
      3*chargesT A W Q + torusE P y Φ d J E.toCut.after.graph i ℓ := by
    unfold torusE outE
    rw [o]
    linarith only [b]
  have e := expE_le t
  rw [expE_add (outE P y Φ z),expE_add (3*_)] at e
  refine le_trans (le_of_eq ?_) ((mul_le_mul_left' e (heat P g y L * heat P g y I)).trans_eq ?_) <;>
    ac_rfl

#print axioms weight_old
#print axioms weight_new
#print axioms heat_mix
#print axioms weight_path
#print axioms kernel_mass
end P84T
