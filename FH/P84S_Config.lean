/-
A motion acting on the marked configurations. Reversal reads the
vertices backwards and exchanges input and output. The failed labels
between vertices are then the original ones, by consistency at each
vertex and at the seam.
-/
import FH.P84S_Entry
import FH.P84S_Kernel
import FH.CT_Events
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CY.GT MeasureTheory
noncomputable section
namespace FH.P84S
theorem Fold.turn_mem {s : FHG.Shape} (f : Fold s) (z : Bool) {D : Local} (l : Lt s) (y : s.V) :
    f.e y ∈ (f.turn z l).X D ↔ y ∈ l.X D := by
  rw [f.turn_X]
  constructor
  · intro h
    obtain ⟨x,hx,q⟩ := Finset.mem_image.mp h
    exact f.e.injective q ▸ hx
  · exact Finset.mem_image_of_mem _

namespace Motion
variable (m : Motion) {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
local notation "𝐘" => Ysy b ε hor n

def mv (x : Sl n) : Sl n := m.pl (d:=n) x
@[simp] theorem mv_mv (x : Sl n) : m.mv (m.mv x) = x := m.pl_pl (d:=n) x

def shift {T : Type} (α : Sl n → T) (x : Sl n) : T := α (m.mv x)

@[simp] theorem shift_twice {T : Type} (α : Sl n → T) : m.shift (m.shift α) = α := by
  funext x; exact congrArg α (m.mv_mv _)
theorem shift_at {T : Type} (α : Sl n → T) (x : Sl n) :
    m.shift α (m.mv x) = α x := congrArg α (m.mv_mv _)

def atom (w : (𝐘).V) : (𝐘).V :=
  (m.letter w.1,if m.t.rev then m.shift w.2.2 else m.shift w.2.1,
    if m.t.rev then m.shift w.2.1 else m.shift w.2.2)

theorem atom_twice (w : (𝐘).V) : m.atom (m.atom w) = w := by
  obtain ⟨l,α,β⟩ := w
  unfold atom
  cases m.t.rev <;> simp only [letter_twice,Bool.false_eq_true,if_false,if_true,shift_twice]

def spin (c : (𝐘).Disc) : (𝐘).Disc :=
  ⟨c.1,fun i => m.atom (c.2.1 (m.turnFin c.1 i)),m.shift c.2.2⟩

theorem spin_twice (c : (𝐘).Disc) : m.spin (m.spin c) = c := by
  obtain ⟨k,v,η⟩ := c
  simp only [spin,turnFin_twice,atom_twice,shift_twice]

def config (ω : (𝐘).Ω) : (𝐘).Ω := ⟨m.spin ω.1,m.turnClock ω.2⟩

theorem config_twice (ω : (𝐘).Ω) : m.config (m.config ω) = ω := by
  obtain ⟨⟨k,v,η⟩,u⟩ := ω
  have e : ∀ (c c' : (𝐘).Disc) (h : c = c') (u : Fin c.1 → ℝ) (u' : Fin c'.1 → ℝ),
      HEq u u' → (⟨c,u⟩ : (𝐘).Ω) = ⟨c',u'⟩ := by
    rintro c _ rfl u _ ⟨⟩; rfl
  exact e _ _ (m.spin_twice _) _ _ (heq_of_eq (turnClock_twice u))

variable {m} {ω : (Ysy b ε hor n).Ω}

theorem support (l : Lt (FHG.tor n)) (x : Sl n) :
    m.mv x ∈ (𝐘).X (m.letter l) ↔ x ∈ (𝐘).X l := by
  exact (m.fold n).turn_mem m.t.rev l x

theorem support' (w : (Ysy b ε hor n).V) (x : Sl n) :
    m.mv x ∈ (𝐘).X (m.atom w).1 ↔ x ∈ (𝐘).X w.1 := support _ x

theorem stack_keep (r : m.t.rev = false) (k : ℕ) (x : Sl n) :
    stk (m.config ω).1.2.1 (m.config ω).1.2.2 k (m.mv x) =
      stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 k x := by
  induction k with
  | zero => exact m.shift_at _ x
  | succ k ih =>
    rw [stk,stk]
    dsimp only
    by_cases hk : k < ω.1.1
    · rw [dif_pos hk,dif_pos (show k < (m.config ω).1.1 from hk)]
      have e : (m.config ω).1.2.1 ⟨k,hk⟩ = m.atom (ω.1.2.1 ⟨k,hk⟩) := by
        change m.atom (ω.1.2.1 (m.turnFin _ _)) = _
        rw [turnFin,if_neg (by simp [r])]
      rw [e]
      by_cases hx : x ∈ (𝐘).X (ω.1.2.1 ⟨k,hk⟩).1
      · rw [if_pos hx,if_pos ((support' _ x).mpr hx)]
        congr 1
        unfold atom
        rw [r]
        exact m.shift_at _ x
      · rw [if_neg hx,if_neg (fun h => hx ((support' _ x).mp h)),ih]
    · rw [dif_neg hk,dif_neg (show ¬k < (m.config ω).1.1 from hk),ih]

theorem stack_turn (r : m.t.rev = true) (hv : Valid true ω) (k : ℕ) (hk : k ≤ ω.1.1) (x : Sl n) :
    stk (m.config ω).1.2.1 (m.config ω).1.2.2 k (m.mv x) =
      stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 (ω.1.1-k) x := by
  induction k with
  | zero =>
    have g : stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 ω.1.1 = ω.1.2.2 := by simpa using hv.seam
    rw [Nat.sub_zero,g]
    exact m.shift_at _ x
  | succ k ih =>
    have hk' : k < ω.1.1 := hk
    have ih := ih hk'.le
    let i : Fin ω.1.1 := ⟨ω.1.1-(k+1),by omega⟩
    have next : ω.1.1-k = i.val+1 := by change _ = ω.1.1-(k+1)+1; omega
    rw [stk]
    dsimp only
    rw [dif_pos (show k < (m.config ω).1.1 from hk')]
    have e : (m.config ω).1.2.1 ⟨k,hk'⟩ = m.atom (ω.1.2.1 i) := by
      change m.atom (ω.1.2.1 (m.turnFin _ _)) = _
      rw [turnFin,if_pos r]
      rfl
    rw [e]
    change _ = stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 i x
    by_cases hx : x ∈ (𝐘).X (ω.1.2.1 i).1
    · rw [if_pos ((support' _ x).mpr hx),hv.inp i x hx]
      congr 1
      unfold atom
      rw [r]
      exact m.shift_at _ x
    · rw [if_neg (fun h => hx ((support' _ x).mp h)),ih,next,stk]
      dsimp only
      rw [dif_pos i.isLt,if_neg hx]

theorem valid (hv : Valid true ω) : Valid true (m.config ω) := by
  have back : ∀ x : Sl n, ∃ y : Sl n, m.mv y = x := fun x => ⟨m.mv x,m.mv_mv _⟩
  constructor
  · intro k x hx
    obtain ⟨x,rfl⟩ := back x
    have h := hv.off (m.turnFin _ k) x (fun h => hx ((support _ x).mpr h))
    change (if m.t.rev then _ else _ : Sl n → _) (m.mv x) = _ ∧
      (if m.t.rev then _ else _ : Sl n → _) (m.mv x) = _
    cases m.t.rev <;> simp only [Bool.false_eq_true,if_false,if_true,shift_at]
    · exact h
    · exact h.symm
  · intro k x hx
    obtain ⟨x,rfl⟩ := back x
    have hx' := (support _ x).mp hx
    cases r : m.t.rev
    · rw [stack_keep r]
      have q : m.turnFin ω.1.1 k = k := by rw [turnFin,if_neg (by simp [r])]
      have h := hv.inp (m.turnFin _ k) x hx'
      rw [q] at h
      rw [h]
      change _ = mask ((if m.t.rev then _ else _ : Sl n → _) (m.mv x))
      rw [r,if_neg (by simp),shift_at]
      rw [q]
    · rw [stack_turn r hv _ k.isLt.le]
      let i := m.turnFin ω.1.1 k
      have q : ω.1.1-k.val = i.val+1 := by
        have : i = k.rev := by change m.turnFin _ k = _; rw [turnFin,if_pos r]
        have hk : k.val < ω.1.1 := k.isLt
        rw [this,Fin.val_rev]
        change _ = ω.1.1-(k.val+1)+1
        omega
      rw [q,stk]
      dsimp only
      rw [dif_pos i.isLt,if_pos hx']
      change _ = mask ((if m.t.rev then _ else _ : Sl n → _) (m.mv x))
      rw [r,if_pos rfl,shift_at]
  · intro x l h
    exact hv.fail (m.mv x) l h
  · rw [if_pos rfl]
    funext x
    obtain ⟨x,rfl⟩ := back x
    have g : stk (Y:=𝐘) ω.1.2.1 ω.1.2.2 ω.1.1 = ω.1.2.2 := by simpa using hv.seam
    have e : (m.config ω).1.2.2 (m.mv x) = ω.1.2.2 x := m.shift_at _ x
    rw [e]
    cases r : m.t.rev
    · rw [stack_keep r]
      exact congrFun g x
    · have h := stack_turn r hv ω.1.1 le_rfl x
      rw [Nat.sub_self] at h
      exact h

theorem count_turn (r : m.t.rev = true) {t : ℝ} (ht : ∀ i, ω.2 i ≠ t) :
    Nt (m.config ω).2 (m.t.real t) = ω.1.1-Nt ω.2 t := by
  obtain ⟨c,e⟩ : ∃ c, m.t = .turn c := by
    cases e : m.t with
    | keep => simp [e,Sign.rev] at r
    | turn c => exact ⟨c,rfl⟩
  unfold Nt
  have h : (Finset.univ.filter fun k => (m.config ω).2 k ≤ m.t.real t).card =
      (Finset.univ.filter fun i : Fin ω.1.1 => ¬ ω.2 i ≤ t).card := by
    refine Finset.card_bij (fun k _ => m.turnFin ω.1.1 k) ?_ ?_ ?_
    · intro k hk
      have hk := (Finset.mem_filter.mp hk).2
      change m.t.real (ω.2 (m.turnFin _ k)) ≤ _ at hk
      rw [e] at hk
      simp only [Sign.real] at hk
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,not_le.mpr ?_⟩
      exact lt_of_le_of_ne (by linarith) (ht _).symm
    · intro k _ l _ h
      exact (m.turnEquiv ω.1.1).injective h
    · intro i hi
      refine ⟨m.turnFin ω.1.1 i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,turnFin_twice _ _⟩
      have hi := (Finset.mem_filter.mp hi).2
      change m.t.real (ω.2 (m.turnFin _ (m.turnFin _ i))) ≤ _
      rw [turnFin_twice,e]
      simp only [Sign.real]
      linarith
  rw [h]
  have s := Finset.filter_card_add_filter_neg_card_eq_card (s:=(Finset.univ : Finset (Fin ω.1.1)))
    (fun i => ω.2 i ≤ t)
  rw [Finset.card_univ,Fintype.card_fin] at s
  omega

theorem count_keep (r : m.t.rev = false) (t : ℝ) :
    Nt (m.config ω).2 (m.t.real t) = Nt ω.2 t := by
  have e : m.t = .keep := by
    cases e : m.t with
    | keep => rfl
    | turn c => simp [e,Sign.rev] at r
  unfold Nt
  congr 1
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change m.t.real (ω.2 (m.turnFin _ k)) ≤ _ ↔ _
  rw [turnFin,if_neg (by simp [r]),e]
  rfl

theorem state (hv : Valid true ω) {t : ℝ} (ht : ∀ i, ω.2 i ≠ t) (x : Sl n) :
    stt (m.config ω) (m.t.real t) (m.mv x) = stt ω t x := by
  unfold stt
  cases r : m.t.rev
  · rw [count_keep r,stack_keep r]
  · rw [count_turn r ht,stack_turn r hv _ (Nat.sub_le _ _)]
    congr 1
    have : Nt ω.2 t ≤ ω.1.1 := by
      unfold Nt
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega

theorem config_meas (m : Motion) : Measurable (m.config (b:=b) (ε:=ε) (hor:=hor) (n:=n)) := by
  refine meas_sigma fun c => ?_
  exact (FH.PC.mk_me (Ysy b ε hor n) (m.spin c)).comp (m.clockEquiv c.1).measurable
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.config_twice
#print axioms FH.P84S.Motion.valid
#print axioms FH.P84S.Motion.state
#print axioms FH.P84S.Motion.config_meas
