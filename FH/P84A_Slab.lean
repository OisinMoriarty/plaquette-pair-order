/-
The free spatial-torus slab of G.10, at zero pin rate and zero field.
Only the actions on the fundamental domain are run. For each small support
a bijective change of sites presents one copy of this path to the prefix.
-/
import FH.DT_MirrorIntegral
import FH.PA_Torus
import FH.O10_Bounds
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

/-- A finite injection into the ambient space extends to a permutation. -/
theorem extend_sites (f : Site → Site) (s : Finset Site)
    (h : Set.InjOn f (↑s : Set Site)) : ∃ e : Site ≃ Site, ∀ x ∈ s, e x = f x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨e,he⟩ := ih (h.mono (by intro a ha; exact Finset.mem_insert_of_mem ha))
    refine ⟨e.trans (Equiv.swap (e x) (f x)), ?_⟩
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl|hy
    · exact Equiv.swap_apply_left _ _
    have ne : a ≠ x := fun g => hx (g ▸ hy)
    have ne' : e a ≠ f x := by
      rw [he a hy]
      exact fun g => ne (h ha (Finset.mem_insert_self _ _) g)
    exact (Equiv.swap_apply_of_ne_of_ne (e.injective.ne ne) ne').trans (he a hy)

/-- The chart depends only on the spatial projection, so time reflection
and time translation use exactly the same chart. -/
def chart (d : ℕ) (s : Finset Site) : Site ≃ Site :=
  if h : Set.InjOn (redT d) (↑s : Set Site)
  then (extend_sites _ _ h).choose else Equiv.refl _

theorem dist_le {x y : Cell} (hx : x ∈ X) (hy : y ∈ X) : cdist x y ≤ cdiam X :=
  le_trans (Finset.le_sup (f := fun z => cdist x z) hy)
    (Finset.le_sup (f := fun z => X.sup fun z' => cdist z z') hx)

theorem close_mod {p q : ℤ} (h : (p-q).natAbs < d) (e : p % d = q % d) : p = q := by
  obtain ⟨k,hk⟩ := Int.ModEq.dvd e
  rcases lt_trichotomy k 0 with hn|rfl|hp
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.natCast_nonneg d)
    omega
  · simp at hk
    omega
  · have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ k by omega) (Int.natCast_nonneg d)
    omega

theorem chart_on (hd : 4 * cdiam X < d) {x : Cell} (hx : x ∈ X) :
    chart d (X.image Prod.fst) x.1 = redT d x.1 := by
  have h : Set.InjOn (redT d) (↑(X.image Prod.fst) : Set Site) := by
    intro y hy z hz eq
    obtain ⟨y,hyy,rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨z,hzz,rfl⟩ := Finset.mem_image.1 hz
    have hc := dist_le hyy hzz
    unfold cdist at hc
    exact Prod.ext (close_mod (by omega) (congrArg Prod.fst eq))
      (close_mod (by omega) (congrArg Prod.snd eq))
  unfold chart
  rw [dif_pos h]
  exact (extend_sites _ _ h).choose_spec _ (Finset.mem_image_of_mem _ hx)

abbrev sites (d : ℕ) := (tbox d 1).sites

/-- Exact endpoint convention, empty outside the represented sites. -/
def canonicalWord (i : PA.KT d) : Word := exw (sites d) (rsw (sites d) (perW i))

theorem canonical_on (i : PA.KT d) {x : Site} (hx : x ∈ sites d) :
    canonicalWord i x = perW i x := by simp [canonicalWord,exw,rsw,hx]

theorem res_canonical (i : PA.KT d) : PA.res d (canonicalWord i) = i := by
  exact (PA.res_eq.mpr (fun _ hx => canonical_on i hx)).trans (PA.res_perW i)

theorem canonical_injective (d : ℕ) : Function.Injective (@canonicalWord d) :=
  Function.LeftInverse.injective res_canonical

def acts (d : ℕ) (L : List Ev) : List Timed :=
  L.map fun q => ⟨q.1, tunits d q.2, q.2.isPin⟩

theorem acts_lst (d : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    acts d (lst ts ev) = R4.bT d ts ev := by simp [acts,lst,List.map_ofFn,R4.bT,Function.comp_def]

def localH (d : ℕ) (X : Finset Cell) (h : History) :=
  R3.hmap (chart d (X.image Prod.fst)).symm 0 h

def contained (d : ℕ) (a b : ℤ) (X : Finset Cell) : Prop :=
  X.Nonempty ∧ 4*cdiam X < d ∧ ∀ z ∈ X, a ≤ z.2 ∧ z.2 < b

def share (d : ℕ) (X : Finset Cell) : ℝ :=
  ((X.filter fun z => z.1 ∈ sites d).card : ℝ) / X.card

def contribution (Φ : MPot) (d : ℕ) (a b : ℤ) (h : History) (X : Finset Cell) : ℝ :=
  if contained d a b X then share d X * Φ X (localH d X h) [] else 0

def energy (Φ : MPot) (d : ℕ) (a b : ℤ) (h : History) : ℝ :=
  ∑' X, contribution Φ d a b h X

def occ (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) : ℝ :=
  ∫ t in (a:ℝ)..(b:ℝ), (count (sites d) (wordAt w l t) : ℝ)

def price (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (w : Word) (l : List Timed) : ℝ :=
  P.τ * P.μ * occ d a b w l + energy Φ d a b ⟨w,l⟩

def legal (d : ℕ) (L : List Ev) := ∀ q ∈ L, okT d q.2

def density (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (i k : PA.KT d)
    (L : List Ev) : ℝ≥0∞ :=
  if legal d L ∧ run (acts d L) (canonicalWord i) = some (canonicalWord k) then
    er (factor P L) * er (Real.exp (price P Φ d a b (canonicalWord i) (acts d L)))
  else 0

def sample (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (i k : PA.KT d) : Integrand :=
  FH.HX.Sh.up fun _ ts ev => density P Φ d a b i k (lst ts ev)

def windowW (P : Params) (Φ : MPot) (d : ℕ) (a b : ℤ) (i k : PA.KT d) :=
  J (a:ℝ) (b:ℝ) (sample P Φ d a b i k)

/-- The end-word matrix for the free slab of height u. -/
def W (P : Params) (Φ : MPot) (d u : ℕ) := windowW P Φ d 0 u

def Fu (P : Params) (Φ : MPot) (d : ℕ) := O10.free (O10.entries (W P Φ d))

theorem sample_list (hs : FH.HX.Cu.Srt L) :
    sample P Φ d a b i k L = density P Φ d a b i k L := by
  obtain ⟨n,ts,ev,h',rfl⟩ := srt_get L hs
  unfold sample
  rw [← ms_list,up_eq _ _ h']

theorem W_eq (P : Params) (Φ : MPot) (d u : ℕ) (i k : PA.KT d) :
    W P Φ d u i k = ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
      ∫⁻ ts in Sx 0 u n, density P Φ d 0 u i k (lst ts ev) := by
  simp only [W,windowW,sample,Int.cast_zero,Int.cast_natCast,J_up]

#print axioms chart_on
#print axioms canonical_injective
#print axioms W_eq
end FH.P84A
