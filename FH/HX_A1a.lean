/-
FH.HX_A1a: integer vectors on Fock space stored as binary trees, with annihilation, creation, sums and inner products that the kernel can
evaluate.  Level `k` of a tree is the occupation of mode `k` (Jordan-Wigner order).  Used for Lemma A.1.
-/
import FH.HX_Gap

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX

/-- `o` zero, `l z` constant, `n a b` branches "empty", "occupied" -/
inductive T | o | l (z : ℤ) | n (a b : T)
namespace T
def sm (z : ℤ) (t : T) : T := T.rec o (fun x => l (z * x)) (fun _ _ a b => n a b) t
def pl (x : ℤ) (t : T) : T := T.rec (l x) (fun y => l (x + y)) (fun _ _ a b => n a b) t
def ad (t : T) : T → T := T.rec (fun u => u) (fun x u => pl x u)
  (fun a b ia ib u => T.casesOn u (n a b) (fun y => n (ia (l y)) (ib (l y))) (fun c d => n (ia c) (ib d))) t
def sg (s : Bool) (t : T) : T := Bool.rec t (sm (-1) t) s
/-- annihilation of mode `k` -/
def an (k : ℕ) : Bool → T → T := Nat.rec (fun s t => T.casesOn t o (fun z => n (sg s (l z)) o) (fun _ b => n (sg s b) o))
  (fun _ r s t => T.casesOn t o (fun z => n (r s (l z)) (r (!s) (l z))) (fun a b => n (r s a) (r (!s) b))) k
/-- creation of mode `k` -/
def cr (k : ℕ) : Bool → T → T := Nat.rec (fun s t => T.casesOn t o (fun z => n o (sg s (l z))) (fun a _ => n o (sg s a)))
  (fun _ r s t => T.casesOn t o (fun z => n (r s (l z)) (r (!s) (l z))) (fun a b => n (r s a) (r (!s) b))) k
/-- tensor product: `u` is put at the leaves of `t` -/
def tn (t u : T) : T := T.rec o (fun x => sm x u) (fun _ _ a b => n a b) t
def ip (t : T) : T → ℤ := T.rec (fun _ => 0) (fun x u => T.casesOn u 0 (fun y => x * y) (fun _ _ => 0))
  (fun _ _ ia ib u => T.casesOn u 0 (fun _ => 0) (fun c d => ia c + ib d)) t
/-- all leaves at depth `n` -/
def wf (t : T) : ℕ → Bool := T.rec (fun _ => true) (fun _ n => Nat.beq n 0) (fun _ _ a b n => Nat.casesOn n false (fun m => a m && b m)) t

def ev (t : T) : (ℕ → Bool) → ℤ := T.rec (fun _ => 0) (fun z _ => z) (fun _ _ a b f => if f 0 then b (fun i => f (i+1)) else a (fun i => f (i+1))) t
@[simp] lemma ev_o (f) : ev o f = 0 := rfl
@[simp] lemma ev_l (z f) : ev (l z) f = z := rfl
lemma ev_n (a b f) : ev (n a b) f = if f 0 then ev b (fun i => f (i+1)) else ev a (fun i => f (i+1)) := rfl
lemma ev_sm (z : ℤ) (t : T) (f) : ev (sm z t) f = z * ev t f := by
  induction t generalizing f with
  | o => simp [sm]
  | l x => rfl
  | n a b ia ib => show ev (n (sm z a) (sm z b)) f = _; rw [ev_n, ev_n, ia, ib]; split_ifs <;> rfl
lemma ev_pl (z : ℤ) (t : T) (f) : ev (pl z t) f = z + ev t f := by
  induction t generalizing f with
  | o => simp [pl]
  | l x => rfl
  | n a b ia ib => show ev (n (pl z a) (pl z b)) f = _; rw [ev_n, ev_n, ia, ib]; split_ifs <;> rfl
lemma ev_ad (t u : T) (f) : ev (ad t u) f = ev t f + ev u f := by
  induction t generalizing u f with
  | o => show ev u f = _; simp
  | l x => exact ev_pl x u f
  | n a b ia ib =>
    cases u with
    | o => show ev (n a b) f = _; simp
    | l y => show ev (n (ad a (l y)) (ad b (l y))) f = _; rw [ev_n, ev_n, ia, ib]; split_ifs <;> rfl
    | n c d => show ev (n (ad a c) (ad b d)) f = _; rw [ev_n, ev_n, ev_n, ia, ib]; split_ifs <;> rfl
def sb (s : Bool) : ℤ := if s then -1 else 1
lemma ev_sg (s : Bool) (t : T) (f) : ev (sg s t) f = sb s * ev t f := by
  cases s
  · show ev t f = _; simp [sb]
  · show ev (sm (-1) t) f = _; rw [ev_sm]; rfl
/-- sign of the modes before `k` -/
def pre (k : ℕ) : (ℕ → Bool) → ℤ := Nat.rec (fun _ => 1) (fun _ r f => sb (f 0) * r (fun i => f (i+1))) k
def up (f : ℕ → Bool) (k : ℕ) (b : Bool) : ℕ → Bool := fun i => if i = k then b else f i
lemma up_zero (f b) : (fun i => up f 0 b (i+1)) = fun i => f (i+1) := by funext i; simp [up]
lemma up_succ (f k b) : (fun i => up f (k+1) b (i+1)) = up (fun i => f (i+1)) k b := by funext i; simp [up]
lemma sb_not (s : Bool) : sb (!s) = - sb s := by cases s <;> rfl
lemma ev_an (k : ℕ) (s : Bool) (t : T) (f) : ev (an k s t) f = if f k then 0 else sb s * pre k f * ev t (up f k true) := by
  induction k generalizing s t f with
  | zero =>
    cases t with
    | o => show ev o f = _; simp
    | l z => show ev (n (sg s (l z)) o) f = _; rw [ev_n, ev_sg]; simp [pre]
    | n a b => show ev (n (sg s b) o) f = _; rw [ev_n, ev_n, ev_sg, up_zero]; simp [pre, up]
  | succ k ih =>
    have key : ∀ a b, ev (n (an k s a) (an k (!s) b)) f = if f (k+1) then 0 else sb s * pre (k+1) f * ev (n a b) (up f (k+1) true) := fun a b => by
      rw [ev_n, ev_n, ih, ih, up_succ, show up f (k+1) true 0 = f 0 by simp [up], show pre (k+1) f = sb (f 0) * pre k (fun i => f (i+1)) from rfl, sb_not]
      cases f 0 <;> simp [sb]
    cases t with
    | o => show ev o f = _; simp
    | l z => refine (key (l z) (l z)).trans ?_; rw [ev_n]; simp
    | n a b => exact key a b
lemma ev_cr (k : ℕ) (s : Bool) (t : T) (f) : ev (cr k s t) f = if f k then sb s * pre k f * ev t (up f k false) else 0 := by
  induction k generalizing s t f with
  | zero =>
    cases t with
    | o => show ev o f = _; simp
    | l z => show ev (n o (sg s (l z))) f = _; rw [ev_n, ev_sg]; simp [pre]
    | n a b => show ev (n o (sg s a)) f = _; rw [ev_n, ev_n, ev_sg, up_zero]; simp [pre, up]
  | succ k ih =>
    have key : ∀ a b, ev (n (cr k s a) (cr k (!s) b)) f = if f (k+1) then sb s * pre (k+1) f * ev (n a b) (up f (k+1) false) else 0 := fun a b => by
      rw [ev_n, ev_n, ih, ih, up_succ, show up f (k+1) false 0 = f 0 by simp [up], show pre (k+1) f = sb (f 0) * pre k (fun i => f (i+1)) from rfl, sb_not]
      cases f 0 <;> simp [sb]
    cases t with
    | o => show ev o f = _; simp
    | l z => refine (key (l z) (l z)).trans ?_; rw [ev_n]; simp
    | n a b => exact key a b
lemma ev_tn (N : ℕ) (t u : T) (h : wf t N = true) (f) : ev (tn t u) f = ev t f * ev u (fun i => f (i + N)) := by
  induction t generalizing N f with
  | o => show ev o f = _; simp
  | l x =>
    have : N = 0 := Nat.eq_of_beq_eq_true h
    subst this; exact ev_sm x u f
  | n a b ia ib =>
    cases N with
    | zero => exact absurd h (by simp [wf])
    | succ N =>
      have h' : (wf a N && wf b N) = true := h
      rw [Bool.and_eq_true] at h'
      show ev (n (tn a u) (tn b u)) f = _
      rw [ev_n, ev_n, ia N h'.1, ib N h'.2]
      have : (fun i => f (i + N + 1)) = fun i => f (i + (N+1)) := rfl
      split_ifs <;> rfl
/-- extension of a finite pattern by zeros -/
def xt {N : ℕ} (f : Fin N → Bool) : ℕ → Bool := fun i => if h : i < N then f ⟨i, h⟩ else false
lemma sum_split (N : ℕ) (F : (Fin (N+1) → Bool) → ℤ) : ∑ f, F f = ∑ f : Fin N → Bool, F (Fin.cons false f) + ∑ f : Fin N → Bool, F (Fin.cons true f) := by
  rw [← (Fin.consEquiv fun _ : Fin (N+1) => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm]; rfl
lemma xt_cons {N : ℕ} (b : Bool) (f : Fin N → Bool) : xt (Fin.cons b f : Fin (N+1) → Bool) 0 = b ∧ (fun i => xt (Fin.cons b f : Fin (N+1) → Bool) (i+1)) = xt f := by
  refine ⟨by simp [xt], ?_⟩
  funext i; unfold xt
  by_cases h : i < N
  · rw [dif_pos h, dif_pos (by omega)]; exact Fin.cons_succ (α := fun _ => Bool) b f ⟨i, h⟩
  · rw [dif_neg h, dif_neg (by omega)]
lemma ip_eq (N : ℕ) (t u : T) (ht : wf t N = true) (hu : wf u N = true) : ∑ f : Fin N → Bool, ev t (xt f) * ev u (xt f) = ip t u := by
  induction t generalizing N u with
  | o => simp; rfl
  | l x =>
    have : N = 0 := Nat.eq_of_beq_eq_true ht
    subst this
    cases u with
    | o => simp; rfl
    | l y => simp; rfl
    | n a b => exact absurd hu (by simp [wf])
  | n a b ia ib =>
    cases N with
    | zero => exact absurd ht (by simp [wf])
    | succ N =>
      have h' : (wf a N && wf b N) = true := ht
      rw [Bool.and_eq_true] at h'
      cases u with
      | o => simp; rfl
      | l y => exact absurd (Nat.eq_of_beq_eq_true hu) (by simp)
      | n c d =>
        have h2 : (wf c N && wf d N) = true := hu
        rw [Bool.and_eq_true] at h2
        show _ = ip a c + ip b d
        rw [sum_split, ← ia N c h'.1 h2.1, ← ib N d h'.2 h2.2]
        congr 1 <;> refine Finset.sum_congr rfl fun f _ => ?_ <;> rw [ev_n, ev_n, (xt_cons _ f).1, (xt_cons _ f).2] <;> simp
end T

/-- operator expressions in the modes -/
inductive OE | an (k : ℕ) | cr (k : ℕ) | ad (a b : OE) | ml (a b : OE) | sm (z : ℤ) (a : OE)
namespace OE
def run (e : OE) : T → T := OE.rec (fun k t => T.an k false t) (fun k t => T.cr k false t) (fun _ _ a b t => T.ad (a t) (b t))
  (fun _ _ a b t => a (b t)) (fun z _ a t => T.sm z (a t)) e
end OE
end FH.HX
#print axioms FH.HX.T.ip_eq
#print axioms FH.HX.T.ev_tn
#print axioms FH.HX.T.ev_cr
