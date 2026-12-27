import FH.R22_Interior
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def Nested (Q R : Box) : Prop := ∀ o, low Q o ≤ low R o ∧ high R o ≤ high Q o

theorem Nested.sub (e : Nested Q R) : region R ⊆ region Q := by
  intro p hp
  rw [in_sides] at hp ⊢
  exact fun o => ⟨(e o).1.trans (hp o).1,(hp o).2.trans_le (e o).2⟩

theorem Nested.zone (e : Nested Q R) (h : H22.Thick Q) :
    bottom Q R ∈ zone ∧ top Q R ∈ zone := by
  have y (o) : 0 ≤ bottom Q R o ∧ bottom Q R o ≤ top Q R o ∧ top Q R o ≤ 1 := by
    have hpos := ext_pos h o
    have a : low R o ≤ high R o := sub_nonneg.mp ((side_diff R o).symm ▸ ext_nn R o)
    rw [bottom,top,loc,loc,div_le_one hpos,div_le_div_iff_of_pos_right hpos]
    exact ⟨div_nonneg (sub_nonneg.mpr (e o).1) hpos.le,
      sub_le_sub a le_rfl,by linarith [side_diff Q o,(e o).2]⟩
  exact ⟨⟨fun o => (y o).1,fun o => (y o).2.1.trans (y o).2.2⟩,
    fun o => (y o).1.trans (y o).2.1,fun o => (y o).2.2⟩

theorem Nested.inside (e : Nested Q R) (h : H22.Thick Q) : inner Q R ⊆ FHE.Q := by
  intro x hx o
  obtain ⟨p,q⟩ := e.zone h
  exact ⟨(p.1 o).trans_lt (mem_inner.mp hx o).1,(mem_inner.mp hx o).2.trans_le (q.2 o)⟩

theorem home_eq (h : H22.Thick Q) (x : Vec) : loc3 Q (atHome Q x) = x := by
  funext o
  have a := (ext_pos h o).ne'
  refine Eq.trans (b := (low Q o + ext Q o*x o - low Q o) / ext Q o) (by fin_cases o <;> rfl) ?_
  rw [add_sub_cancel_left,mul_div_cancel_left₀ _ a]

theorem home_mem (h : H22.Thick Q) (hx : x ∈ inner Q R) : atHome Q x ∈ region R := by
  rw [on_grid h,home_eq h]
  exact fun o => ⟨(mem_inner.mp hx o).1.le,(mem_inner.mp hx o).2⟩

#print axioms Nested.inside
#print axioms home_mem
end FH.R22
