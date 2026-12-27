/-
Exact bijection between allowed free labels on the ordinary box and the
torus labels whose units all lie in the base, including spatial seam moves.
-/
import FH.R6_Net
import FH.R4_Refl5
import FH.PA_Vac
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}


abbrev Ev0 (Q : Box) := {a : FreeEvent // a.ok Q.sites}
abbrev TorEv (Q : Box) (d : ℕ) [NeZero d] :=
  {a : EvT d // ∀ u ∈ uo (Sum.inl a : Ac d), inS Q u.1}

def redE (d : ℕ) : FreeEvent → FreeEvent
  | .pin x a b => .pin (FHG.redT d x) a b
  | .move x h a b a' b' => .move (FHG.redT d x) h a b a' b'

omit [NeZero d] [NeZero J] in
theorem width (V : CbB d J) : V.1.L1 < d ∧ V.1.L2 < d ∧ 2 ≤ d := by
  have hw := V.2.2.2.2.2
  have h2 := V.2.1.2.1
  have ha := V.2.2.1
  have hb := V.2.2.2.1
  have hd : 2 ≤ (d:ℝ) := by linarith
  have hd' : 2 ≤ d := by exact_mod_cast hd
  omega

theorem plain_in {x : Site} (hx : x ∈ Q.sites) : inS Q (tp d x) :=
  (inS_iff Q _).mpr ⟨x,hx,rfl⟩

theorem tp_red {x y : Site} :
    tp d x = tp d y ↔ FHG.redT d x = FHG.redT d y := by
  rw [← pt_tp, ← pt_tp]
  exact ⟨congrArg FH.PA.pt,fun h => by simpa only [tp_pt] using congrArg (tp d) h⟩

omit [NeZero J] in
theorem nbr_base {x : Site} {b : Bool} (hx : x ∈ V.1.sites)
    (hn : inS V.1 (tp d (nbr x b))) : nbr x b ∈ V.1.sites := by
  obtain ⟨y,hy,ht⟩ := (inS_iff _ _).mp hn
  let W : Box := {V.1 with L1:=V.1.L1+1,L2:=V.1.L2+1}
  have h₁ : y ∈ W.sites := by
    simp only [W,Box.sites,Finset.mem_product,Finset.mem_Ico] at hy ⊢
    omega
  have h₂ : nbr x b ∈ W.sites := by
    cases b <;> simp [W,Box.sites,nbr] at hx ⊢ <;> omega
  have he := tp_injOn W (Nat.succ_le_of_lt (width V).1)
    (Nat.succ_le_of_lt (width V).2.1) h₁ h₂ ht
  exact he ▸ hy

theorem red_evo (d : ℕ) [NeZero d] (e : Ev0 Q) : redE d e.1 ∈ evo d := by
  apply (evo_mem (d:=d)).mpr
  rcases e with ⟨e,h⟩
  cases e
  · exact ⟨FH.R4.red_bx (NeZero.pos d) _,h.2.2⟩
  · exact ⟨FH.R4.red_bx (NeZero.pos d) _,h.2⟩

def redE0 (d : ℕ) [NeZero d] (e : Ev0 Q) : EvT d := ⟨redE d e.1,red_evo d e⟩

theorem red_units (d : ℕ) [NeZero d] (e : Ev0 Q) :
    uo (Sum.inl (redE0 d e) : Ac d) =
      e.1.units.map fun u => (tp d u.x,u.a,u.a') := by
  rcases e with ⟨e,h⟩
  cases e with
  | pin x a b => simp [uo,redE0,redE,FreeEvent.units,tp_red,FH.R4.red_red]
  | move x b a β a' β' =>
    have e1 : tp d (FHG.redT d x) = tp d x := tp_red.mpr (FH.R4.red_red x)
    have e2 : tp d (nbr (FHG.redT d x) b) = tp d (nbr x b) :=
      tp_red.mpr (FH.R4.red_nbr (FH.R4.red_red x) b)
    simp [uo,redE0,redE,FreeEvent.units,e1,e2]

theorem red_inside (d : ℕ) [NeZero d] (e : Ev0 Q) :
    ∀ u ∈ uo (Sum.inl (redE0 d e) : Ac d), inS Q u.1 := by
  rw [red_units]
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  apply plain_in
  rcases e with ⟨e,h⟩
  cases e with
  | pin => obtain rfl := List.mem_singleton.mp hv; exact h.1
  | move =>
    simp [FreeEvent.units] at hv
    rcases hv with rfl|rfl
    · exact h.1
    · exact h.2.1

def redLabel (d : ℕ) [NeZero d] (e : Ev0 Q) : TorEv Q d := ⟨redE0 d e,red_inside d e⟩

theorem red_amp (d : ℕ) [NeZero d] (P : Params) (g : ℝ) (e : Ev0 Q) :
    am P g (Sum.inl (redE0 d e) : Ac d) = amplitude P g e.1 := by
  rcases e with ⟨e,h⟩
  cases e <;> rfl

omit [NeZero J] in
theorem red_inj (V : CbB d J) : Function.Injective (redLabel (Q:=V.1) d) := by
  have ti := tp_injOn V.1 (width V).1.le (width V).2.1.le
  rintro ⟨e,he⟩ ⟨f,hf⟩ h
  apply Subtype.ext
  change e = f
  have k : redE d e = redE d f := congrArg (fun z : TorEv V.1 d => z.1.1) h
  cases e <;> cases f <;> simp only [redE,FreeEvent.move.injEq,FreeEvent.pin.injEq] at k
  · simp only [FreeEvent.move.injEq]
    exact ⟨ti he.1 hf.1 (tp_red.mpr k.1),k.2⟩
  · contradiction
  · contradiction
  · simp only [FreeEvent.pin.injEq]
    exact ⟨ti he.1 hf.1 (tp_red.mpr k.1),k.2⟩

omit [NeZero J] in
theorem red_surj (V : CbB d J) : Function.Surjective (redLabel (Q:=V.1) d) := by
  rintro ⟨⟨e,he⟩,hin⟩
  have hok := (evo_mem (d:=d)).mp he
  cases e with
  | pin y a b =>
    obtain ⟨x,hx,ht⟩ := (inS_iff V.1 (tp d y)).mp (by simpa [uo,FreeEvent.units] using hin)
    have hr : FHG.redT d x = y := (tp_red.mp ht).trans (FH.R4.bx_red hok.1)
    refine ⟨⟨.pin x a b,hx,hok.2⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact congrArg (fun v => FreeEvent.pin v a b) hr
  | move y b a β a' β' =>
    simp [uo,FreeEvent.units] at hin
    obtain ⟨x,hx,ht⟩ := (inS_iff V.1 (tp d y)).mp hin.1
    have hr : FHG.redT d x = y := (tp_red.mp ht).trans (FH.R4.bx_red hok.1)
    have hy : inS V.1 (tp d (nbr y b)) := hin.2
    have hn : nbr x b ∈ V.1.sites :=
      nbr_base hx (by rw [tp_red.mpr (FH.R4.red_nbr (tp_red.mp ht) b)]; exact hy)
    refine ⟨⟨.move x b a β a' β',hx,hn,hok.2⟩,Subtype.ext (Subtype.ext ?_)⟩
    exact congrArg (fun v => FreeEvent.move v b a β a' β') hr

def labelEquiv (V : CbB d J) : Ev0 V.1 ≃ TorEv V.1 d :=
  Equiv.ofBijective _ ⟨red_inj V,red_surj V⟩

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.labelEquiv
#print axioms FH.RiskH.Bridge.red_units
#print axioms FH.RiskH.Bridge.red_amp
