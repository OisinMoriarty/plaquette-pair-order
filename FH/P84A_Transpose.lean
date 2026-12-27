/-
Time reversal and integer time translation of the free matrix, including seam-crossing bonds.
-/
import FH.P84A_Reverse
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

theorem acts_strict (d : ℕ) (h : Srt L) : (acts d L).Pairwise fun p q => p.t < q.t :=
  List.pairwise_map.2 h

theorem acts_one (hd : 2 ≤ d) (L : List Ev) (x : Site) : R4.One (acts d L) x := by
  intro q hq
  obtain ⟨e,_,rfl⟩ := List.mem_map.1 hq
  exact R4.unit_one hd e.2 _ (fun _ _ g => g) x

theorem acts_path (hd : 2 ≤ d) (h : Srt L)
    (ht : ∀ e ∈ L, e.1 ∉ Set.range (Int.cast : ℤ → ℝ))
    (r : run (acts d L) w = some y) : PathOk (acts d L) w y := by
  refine ⟨acts_strict d h,?_,?_,r⟩
  · intro q hq j e
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
    exact ht _ hp ⟨j,e.symm⟩
  · intro q hq x
    have g := acts_one hd L x q hq
    rcases e : q.us.filter (fun u => decide (u.x = x)) with _|⟨a,_|⟨b,l⟩⟩
    · rw [e]; rfl
    · rw [e]; rfl
    · rw [e] at g
      simp at g

theorem acts_turn (j : ℤ) (d : ℕ) (L : List Ev) :
    acts d (turn j L) = back j (acts d L) := by
  simp only [acts,turn,back,List.map_reverse,List.map_map]
  congr 1
  exact List.map_congr_left (fun ⟨t,e⟩ _ => by cases e <;> rfl)

theorem legal_turn (h : legal d L) (j : ℤ) : legal d (turn j L) := by
  intro e he
  obtain ⟨⟨t,q⟩,hq,rfl⟩ := List.mem_map.1 (List.mem_reverse.1 he)
  have g := h _ hq
  change okT d (rev q)
  change okT d q at g
  cases q with
  | move x b a r x1 f => exact ⟨g.1,(ordMove_symm a r x1 f).symm.trans g.2⟩
  | pin x a b =>
    refine ⟨g.1,?_⟩
    have z := g.2
    cases a <;> cases b <;> simp_all [pinMove]

theorem turn_le (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (h : Srt L) (ht : ∀ e ∈ L, e.1 ∉ Set.range (Int.cast : ℤ → ℝ))
    (j a b : ℤ) (i k : PA.KT d) :
    density P Φ d a b i k L ≤ density P Φ d (j-b) (j-a) k i (turn j L) := by
  unfold density
  split
  next g =>
    have p := acts_path hd h ht g.2
    rw [acts_turn,if_pos ⟨legal_turn g.1 j,p.reverse_run j⟩,factor_turn]
    unfold price
    rw [flip_occ p,flip_energy hΦ ch p]
  next => exact zero_le _

theorem reverse_le (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (j a b : ℤ) (i k : PA.KT d) :
    windowW P Φ d a b i k ≤ windowW P Φ d (j-b) (j-a) k i := by
  unfold windowW
  rw [Int.cast_sub,Int.cast_sub]
  refine integral_le (sample_mm hΦ) j (Set.countable_range (Int.cast : ℤ → ℝ)) ?_
  intro L h ht
  rw [sample_list h,sample_list (turn_strict h j)]
  exact turn_le hd hΦ ch h ht j a b i k

theorem reverse_eq (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (P : Params) (j a b : ℤ) (i k : PA.KT d) :
    windowW P Φ d a b i k = windowW P Φ d (j-b) (j-a) k i := by
  refine le_antisymm (reverse_le hd hΦ ch j a b i k) ?_
  simpa only [sub_sub_cancel] using reverse_le (P:=P) hd hΦ ch j (j-b) (j-a) k i

theorem flip (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (P : Params) (u : ℕ) (i k : PA.KT d) : W P Φ d u i k = W P Φ d u k i := by
  simpa only [W,sub_self,sub_zero] using reverse_eq hd hΦ ch P u 0 u i k

theorem translate (hd : 2 ≤ d) (hΦ : FHG.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (P : Params) (a : ℤ) (u : ℕ) (i k : PA.KT d) :
    windowW P Φ d a (a+u) i k = W P Φ d u i k := by
  rw [reverse_eq hd hΦ ch P (a+u),sub_self,add_sub_cancel_left]
  exact flip hd hΦ ch P u k i

theorem flip_model {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
    {F : Fix3} {q : Par} {μ s : ℝ} (hd : 2 ≤ d)
    (hΦ : FHG.PotOkM ε (Pref (FH.P.modelP D (FH.R6.prefB D base cst)) F q μ s))
    (P : Params) (u : ℕ) (i k : PA.KT d) :
    let Ψ := Pref (FH.P.modelP D (FH.R6.prefB D base cst)) F q μ s
    W P Ψ d u i k = W P Ψ d u k i :=
  flip hd hΦ (model D base cst F q μ s) P u i k

#print axioms acts_path
#print axioms turn_le
#print axioms reverse_eq
#print axioms flip
#print axioms translate
#print axioms flip_model
end FH.P84A
