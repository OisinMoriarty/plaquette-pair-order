/-
C86Q_Book. (H8) for the torus potential as a `Book` on the unit cells
(site, k): `h8` of `Q84.Law`. The four refined cells over one unit cell and
the half-unit offsets cost the absolute factor 4 * 2^10.
-/
import FH.C86Q_Ident

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.J86 (Book tdist)
open FH.HX (zf)

theorem rep_cdf (p : ℕ) [NeZero p] (a b : ℕ) (u v : ℝ) (h : |u - v| ≤ 1/2) :
    (((rep p ((a : ZMod p) - (b : ZMod p))).natAbs : ℕ) : ℝ) ≤ |cdf p ((a + u) - (b + v))| + 1/2 := by
  let r : ℤ := round (((a + u) - (b + v)) / (p : ℝ))
  have h1 := FH.HX.Pm.rep_min (L := p) ((a : ZMod p) - (b : ZMod p)) ((a:ℤ) - b - p * r) (by push_cast; simp)
  have e : (((rep p ((a : ZMod p) - (b : ZMod p))).natAbs : ℕ) : ℝ) = |((rep p ((a : ZMod p) - (b : ZMod p)) : ℤ) : ℝ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e]
  refine h1.trans ?_
  have : ((((a:ℤ) - b - p * r : ℤ)) : ℝ) = cdf p ((a + u) - (b + v)) - (u - v) := by
    unfold cdf; push_cast; ring
  rw [this]
  exact (abs_sub _ _).trans (by linarith)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}

/-- the unit cell of a refined cell -/
def unit (z : RC d J) : FH.J86.Cell d J := ((vP d).symm z.1.1, z.1.2)

theorem half_ite {p q : Prop} [Decidable p] [Decidable q] : |(if p then (1/2:ℝ) else 0) - (if q then 1/2 else 0)| ≤ 1/2 := by
  split_ifs <;> norm_num [abs_le]

theorem unit_near (y z : RC d J) : (dinf ((unit y).1 - (unit z).1) : ℝ) ≤ (pmC d J P hor).dist y z + 1/2 ∧
    (tdist (unit y).2 (unit z).2 : ℝ) ≤ (pmC d J P hor).dist y z + 1/2 := by
  have hd : (pmC d J P hor).dist y z = dP d J (pos y) (pos z) := rfl
  have cast (i : Fin d) : ((zf d).symm i : ZMod d) = ((i:ℕ) : ZMod d) := by
    have := (zf d).apply_symm_apply i
    have hv : ((zf d).symm i).val = (i:ℕ) := congrArg Fin.val this
    rw [← hv, ZMod.natCast_zmod_val]
  rw [hd]
  unfold dP
  have a1 := rep_cdf d (y.1.1.1 : ℕ) (z.1.1.1 : ℕ) (if y.2 = some 0 then 1/2 else 0) (if z.2 = some 0 then 1/2 else 0) half_ite
  have a2 := rep_cdf d (y.1.1.2 : ℕ) (z.1.1.2 : ℕ) (if y.2 = some 1 then 1/2 else 0) (if z.2 = some 1 then 1/2 else 0) half_ite
  have a3 := rep_cdf J (y.1.2 : ℕ) (z.1.2 : ℕ) (1/2 + if y.2 = some 2 then 1/2 else 0) (1/2 + if z.2 = some 2 then 1/2 else 0)
    (by rw [add_sub_add_left_eq_sub]; exact half_ite)
  rw [← add_assoc, ← add_assoc] at a3
  constructor
  · unfold dinf
    rw [Nat.cast_max]
    refine max_le ?_ ?_
    · have e : ((unit y).1 - (unit z).1).1 = ((y.1.1.1 : ℕ) : ZMod d) - ((z.1.1.1 : ℕ) : ZMod d) := by rw [← cast, ← cast]; rfl
      rw [e]
      exact a1.trans (by gcongr; exact le_max_left _ _)
    · have e : ((unit y).1 - (unit z).1).2 = ((y.1.1.2 : ℕ) : ZMod d) - ((z.1.1.2 : ℕ) : ZMod d) := by rw [← cast, ← cast]; rfl
      rw [e]
      exact a2.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _))
  · unfold tdist
    exact a3.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))

section book
variable (f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hf : ∀ a, 0 ≤ f a)

/-- the functions with nonempty support -/
abbrev Lab' (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Type :=
  {a : (Interface.scalN b ε P hor d J c R₀ N).ι // ((Interface.scalN b ε P hor d J c R₀ N).sup a).Nonempty}

theorem lab_countable : Countable (Lab' b ε P hor d J c R₀ N) := by
  haveI := C86Z.Physical.finite_pot b ε P hor d J c.κ c R₀ N
  infer_instance

/-- radius in unit cells -/
def rad (X : Finset (RC d J)) : ℕ := (X ×ˢ X).sup fun p => max (dinf ((unit p.1).1 - (unit p.2).1)) (tdist (unit p.1).2 (unit p.2).2)

theorem rad_le (X : Finset (RC d J)) : 1 + (rad X : ℝ) ≤ 2 * (1 + (pmC d J P hor).diam X) := by
  have h0 := FH.BR.diam_nonneg (M := pmC d J P hor) X
  have key : ∀ p ∈ X ×ˢ X, ((max (dinf ((unit p.1).1 - (unit p.2).1)) (tdist (unit p.1).2 (unit p.2).2) : ℕ) : ℝ) ≤ (pmC d J P hor).diam X + 1/2 := by
    intro p hp
    have hp' := Finset.mem_product.mp hp
    have hh := unit_near (P := P) (hor := hor) p.1 p.2
    have hm := FH.BR.dist_le_diam (M := pmC d J P hor) hp'.1 hp'.2
    rw [Nat.cast_max]
    exact max_le (by linarith [hh.1]) (by linarith [hh.2])
  have : (rad X : ℝ) ≤ (pmC d J P hor).diam X + 1/2 := by
    unfold rad
    rcases (X ×ˢ X).eq_empty_or_nonempty with e | e
    · rw [e]; simp; linarith
    · obtain ⟨p,hp,he⟩ := Finset.exists_mem_eq_sup _ e fun p => max (dinf ((unit p.1).1 - (unit p.2).1)) (tdist (unit p.1).2 (unit p.2).2)
      rw [he]; exact key p hp
  linarith

def units (S : Finset (RC d J)) : Finset (FH.J86.Cell d J) := S.image unit
omit [NeZero J] in
theorem unit_mem {S : Finset (RC d J)} {x : RC d J} (h : x ∈ S) : unit x ∈ units S := Finset.mem_image_of_mem unit h
def pick {S : Finset (RC d J)} (h : S.Nonempty) : RC d J := Classical.choose h
omit [NeZero d] [NeZero J] in
theorem pick_mem {S : Finset (RC d J)} (h : S.Nonempty) : pick h ∈ S := Classical.choose_spec h

/-- distance of two unit cells -/
def far2 (p : RC d J × RC d J) : ℕ := max (dinf ((unit p.1).1 - (unit p.2).1)) (tdist (unit p.1).2 (unit p.2).2)

theorem rad_ge {S : Finset (RC d J)} {x y : FH.J86.Cell d J} (hx : x ∈ units S) (hy : y ∈ units S) :
    dinf (x.1 - y.1) ≤ rad S ∧ tdist x.2 y.2 ≤ rad S := by
  obtain ⟨x',hx',rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_image.mp hy
  have h : far2 (x',y') ≤ rad S := by
    have := Finset.le_sup (f := far2) (Finset.mk_mem_product hx' hy')
    exact this
  unfold far2 at h
  exact max_le_iff.mp h

/-- the book of a family of sets of refined cells with masses -/
def bookOf {κ : Type} (S : κ → Finset (RC d J)) (hne : ∀ a, (S a).Nonempty) (g : κ → ℝ) (hg : ∀ a, 0 ≤ g a) : Book d J κ where
  X a := units (S a)
  center a := unit (pick (hne a))
  mem a := unit_mem (pick_mem (hne a))
  r a := rad (S a)
  space a _ hx _ hy := (rad_ge hx hy).1
  time a _ hx _ hy := (rad_ge hx hy).2
  mass := g
  nonneg := hg

variable (P hor) in
theorem bookOf_h8 {κ : Type} (S : κ → Finset (RC d J)) (hne : ∀ a, (S a).Nonempty) (g : κ → ℝ) (hg : ∀ a, 0 ≤ g a) {δ : ℝ}
    (hs : ∀ (z : RC d J) (T : Finset κ), (∀ a ∈ T, z ∈ S a) → ∑ a ∈ T, (1 + (pmC d J P hor).diam (S a))^10 * g a ≤ δ) :
    (bookOf S hne g hg).H8 10 (4 * 2^10 * δ) := by
  intro z s
  let G (a : κ) : ℝ := (1 + (pmC d J P hor).diam (S a))^10 * g a
  have g0 (a) : 0 ≤ G a := mul_nonneg (pow_nonneg (by linarith [FH.BR.diam_nonneg (M := pmC d J P hor) (S a)]) _) (hg a)
  let z' (o : Option (Fin 3)) : RC d J := ((vP d z.1, z.2), o)
  have t0 (o) (a : κ) : 0 ≤ (if z' o ∈ S a then 2^10 * G a else 0) := by
    split
    · exact mul_nonneg (by norm_num) (g0 _)
    · exact le_rfl
  have one (a : κ) : (if z ∈ (bookOf S hne g hg).X a then (bookOf S hne g hg).w a ^ 10 * (bookOf S hne g hg).mass a else 0) ≤
      ∑ o, if z' o ∈ S a then 2^10 * G a else 0 := by
    by_cases h : z ∈ (bookOf S hne g hg).X a
    · rw [if_pos h]
      obtain ⟨y,hy,he⟩ := Finset.mem_image.mp h
      have hz : z' y.2 = y := by
        change (((vP d) z.1, z.2), y.2) = y
        rw [← he]; simp [unit]
      refine le_trans ?_ (Finset.single_le_sum (f := fun o => if z' o ∈ S a then 2^10 * G a else 0)
        (fun o _ => t0 o a) (Finset.mem_univ y.2))
      beta_reduce
      rw [hz, if_pos hy]
      have hr := rad_le (P := P) (hor := hor) (S a)
      have := pow_le_pow_left₀ (by positivity) hr 10
      rw [mul_pow] at this
      have hw : (bookOf S hne g hg).w a ^ 10 ≤ 2^10 * (1 + (pmC d J P hor).diam (S a))^10 := this
      calc _ ≤ (2^10 * (1 + (pmC d J P hor).diam (S a))^10) * g a := mul_le_mul_of_nonneg_right hw (hg _)
        _ = _ := by simp only [G]; ring
    · rw [if_neg h]
      exact Finset.sum_nonneg fun o _ => t0 o a
  refine (Finset.sum_le_sum fun a _ => one a).trans ?_
  rw [Finset.sum_comm]
  have col (o : Option (Fin 3)) : ∑ a ∈ s, (if z' o ∈ S a then 2^10 * G a else 0) ≤ 2^10 * δ := by
    refine le_trans (le_of_eq (Finset.sum_filter (fun a => z' o ∈ S a) fun a => 2^10 * G a).symm) ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hs (z' o) _ fun a ha => (Finset.mem_filter.mp ha).2) (by norm_num)
  refine (Finset.sum_le_sum fun o _ => col o).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

/-- the book of the torus potential for a bound f of its jets -/
def book : Book d J (Lab' b ε P hor d J c R₀ N) :=
  bookOf (fun a => (Interface.scalN b ε P hor d J c R₀ N).sup a.1) (fun a => a.2) (fun a => f a.1) fun a => hf a.1

/-- `h8` of `Q84.Law` from the sum in group A of H.13 (modules W13_*, W13L_*)'s (H8), k = 10, i = 0 -/
theorem book_h8 {δ : ℝ}
    (hs : ∀ (z : RC d J) (S : Finset (Interface.scalN b ε P hor d J c R₀ N).ι),
      (∀ a ∈ S, z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a) →
      ∑ a ∈ S, (1 + (pmC d J P hor).diam ((Interface.scalN b ε P hor d J c R₀ N).sup a))^10 * f a ≤ δ) :
    (book f hf).H8 10 (4 * 2^10 * δ) := by
  refine bookOf_h8 P hor _ _ _ _ fun z T hT => ?_
  have h := hs z (T.map (Function.Embedding.subtype _)) (by
    intro a ha
    obtain ⟨a',ha',rfl⟩ := Finset.mem_map.mp ha
    exact hT a' ha')
  rw [Finset.sum_map] at h
  exact h
end book

#print axioms unit_near
#print axioms book_h8
end FH.C86Q
