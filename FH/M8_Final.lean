/-
D.7 in the form used by the main route. All constants depend on the fixed data and the palette, uniformly in the exact positions of the crossing times and in the chosen exterior.
-/
import FH.M8_Word
import FH.SH_AGroups
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open FH.QG FH.Fin FH.T8
variable {Pal : Palette} {c : DConst} {a : Face → ℝ}

open FH.QG.SH.A

theorem groups_of (h : Size P Q) (hd : D1 P c) (fit : Pal.Fits P.B)
    (reg : Regular Pal P Q lam a) (ha : ∀ f, |a f| ≤ 1 / 512) :
    ∃ G, G.length ≤ 9 * P.B ^ 2 ∧ Grouped Q lam G (stepGap Pal.gap (9 * P.B ^ 2)) := by
  have len := few h reg ha
  have cap : lam.acts.length ≤ 9 * P.B ^ 2 := le_trans (by omega) h.cap
  obtain ⟨ht,hr⟩ := timing h reg fit
  obtain ⟨G,perm,n,gaps,diff⟩ := groups Pal.hgap cap ht hr reg.site
  have lo := mobile h hd reg ha (f := .tlo) rfl
  have hi := mobile h hd reg ha (f := .thi) rfl
  refine ⟨G,n,perm,fun b hb => (reg.wf b hb).1,?_,diff,gaps,?_,lo,hi,reg.net,reg.par⟩
  · intro g hg
    have t := (List.sublist_flatten_of_mem hg).length_le.trans_eq perm.length_eq
    omega
  · intro k
    have x : (G.take k).flatten.length ≤ lam.acts.length :=
      (List.take_sublist _ _).flatten.length_le.trans_eq perm.length_eq
    have l : 16 * ((G.take k).flatten.length : ℝ) ≤ Q.sites.card := by
      exact_mod_cast (show 16 * (G.take k).flatten.length ≤ Q.sites.card by omega)
    have m : |(count Q.sites lam.wlo : ℝ) - Q.sites.card| ≤ (Q.sites.card : ℝ) / 16 :=
      inventory h hd reg ha (f := .tlo) rfl
    obtain ⟨m1,m2⟩ := abs_le.mp m
    obtain ⟨a1,a2⟩ := abs_le.mp (drift (G.take k).flatten)
    rw [Int.cast_add,abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) Q.sites.card]

theorem elementary {P₀ : Params} (fit : Pal.Fits P₀.B) : L8.Elementary P₀ c Pal := by
  intro k _
  let N := 9 * P₀.B ^ 2
  let K := moves N (6 * P₀.B)
  let d := stepGap Pal.gap N
  refine ⟨charge P₀.τ d K N + (2 * P₀.τ * |c.cμ| + 3) * (27 * (P₀.B:ℝ) ^ 3),
    fun S hs Q lam a ext hn _ reg ha hb hb' => ?_⟩
  have h := size hs.d1 hn hb hb'
  have fit' : Pal.Fits S.P.B := by rw [hs.same.B];exact fit
  obtain ⟨G,ng,g⟩ := groups_of h hs.d1 fit' reg ha
  rw [hs.same.B] at ng g
  have hh := h.rect
  have hk := h.cost
  have vol := h.vol
  rw [hs.same.B] at hh hk vol
  refine le_trans ?_ (terminal hs.toStateOk h.len ext hh h.big hk ng (stepGap_pos Pal.hgap _) g)
  rw [EReal.coe_le_coe_iff,neg_le_neg_iff]
  have p := P₀.hτ
  exact add_le_add_left (mul_le_mul_of_nonneg_left vol (by
    change 0 ≤ 2 * P₀.τ * |c.cμ| + 3
    positivity)) _

theorem d7c {P₀ : Params} (fit : Pal.Fits P₀.B) (slots : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (hs : c.hstar ≤ 1 / 1024) : D7c P₀ c Pal :=
  L8.coarse fit slots hs (elementary fit)

end FH.M8
#print axioms FH.M8.elementary
#print axioms FH.M8.d7c
