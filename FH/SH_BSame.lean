/-
  Equality on the filled block in the precise sense used by blk_low.
  The sorted list of physical crossings can differ from the nested
  enumeration in CellRec.block, so we compare each site and time fibre.
-/
import FH.SH_BExterior
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {Q : Box} {m b : ℕ} {r : CellRec} {S : Rid b r → ℝ} {a : Action}
    {Pal : Palette} {P : Params} {lam : Record} {L : List Ev} {w : ℝ → Word}
    {U : Type} {E : U → CutEv} {s : All U b r → ℝ}

def repeatWord (Q : Box) (m : ℕ) (r : CellRec) : Word := fun x =>
  let z := (R3.eAdd (shiftZ Q m r)).symm x
  r.w (liftZ m r.y.1.1 z.1, liftZ m r.y.1.2 z.2)

def copyAt (m : ℕ) (r : CellRec) (i : Ix) (h : Bool) (k : Fin r.n) (t : ℝ) :=
  moveBy (aI m i) (i.2.2 * (m : ℝ)) (half (r.ev k) h t)

theorem mem_block {t : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ} :
    a ∈ (r.block m b b b t).acts ↔
      ∃ i ∈ II b b b, ∃ (k : Fin r.n) (h : Bool),
        (if h then outHi b b r i k else outLo r i k) ∧
          a = copyAt m r i h k (t i.1 i.2.1 i.2.2 h k) := by
  rw [KG.block_mem]
  constructor
  · rintro ⟨i, hi, ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩⟩
    · exact ⟨i, hi, k, true, hk, rfl⟩
    · exact ⟨i, hi, k, false, hk, rfl⟩
  · rintro ⟨i, hi, k, h, hk, rfl⟩
    refine ⟨i, hi, ?_⟩
    cases h
    · exact Or.inr ⟨k, hk, rfl⟩
    · exact Or.inl ⟨k, hk, rfl⟩

theorem twice (x y : Site) (s t : ℝ) (a : Action) :
    moveBy x s (moveBy y t a) = moveBy (y.1 + x.1, y.2 + x.2) (t + s) a := by
  simp only [moveBy, Action.shiftBy, add_assoc]

theorem rd_map {l : List Action} (hl : l.Pairwise Rd) (x : Site) (t : ℝ) :
    (l.map (moveBy x t)).Pairwise Rd := by
  refine List.pairwise_map.2 (hl.imp fun {a b} hr ht hx => ?_)
  simp only [moveBy, Action.shiftBy, Prod.mk.injEq, add_left_inj] at ht hx
  exact hr ht (Prod.ext hx.1 hx.2)

namespace Frame
variable (d : Frame Q m b r)
def repeated (S : Rid b r → ℝ) :=
  shR (shiftZ Q m r) (shiftT Q m r) (r.block m b b b (tt Q m d.hb S))

theorem block_translate (j : Rid b r) :
    moveBy (shiftZ Q m r) (shiftT Q m r)
        (copyAt m r (coord j) (sign j) j.2
          (tt Q m d.hb S (coord j).1 (coord j).2.1 (coord j).2.2 (sign j) j.2)) =
      blockAct Q m S j := by
  rw [tt_at, copyAt, twice, translated_block, block_coord]
  have eq : (coord j).2.2 = j.1.2.1 := by simp only [coord]; split <;> rfl
  have h1 : ((aI m (coord j)).1 + (shiftZ Q m r).1, (aI m (coord j)).2 + (shiftZ Q m r).2) =
      offset Q m r.y ![(coord j).1 + 1, (coord j).2.1 + 1, (coord j).2.2 + 1] := by
    simp [aI, shiftZ, offset]; constructor <;> ring
  have h2 : (coord j).2.2 * (m : ℝ) + (shiftT Q m r : ℝ) = delta Q m j := by
    rw [eq, d.tm, delta]; push_cast; ring
  rw [h1, h2]; rfl

theorem repeated_mem :
    a ∈ (d.repeated S).acts ↔ ∃ j, a = blockAct Q m S j := by
  change a ∈ ((r.block m b b b (tt Q m d.hb S)).acts.map
      (moveBy (shiftZ Q m r) (shiftT Q m r))) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi, k, h, ho, rfl⟩ := mem_block.1 hx
    obtain ⟨j, rfl, rfl, rfl⟩ := coord_back hi ho
    exact ⟨j, d.block_translate j⟩
  · rintro ⟨j, rfl⟩
    refine ⟨_, mem_block.2 ⟨coord j, coord_mem j, j.2, sign j, ?_, rfl⟩, d.block_translate j⟩
    split
    · rename_i h; exact coord_out_hi j h
    · rename_i h; exact coord_out_lo j (Bool.eq_false_iff.2 h)

theorem repeated_rd (hs : FitsRaw Q m S) : (d.repeated S).acts.Pairwise Rd := by
  have h2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ m by linarith [d.m16])
  exact rd_map (block_rd d.geo h2 (times hs d.hb)) _ _

theorem blockIn (hs : FitsRaw Q m S) (ha : a ∈ (d.repeated S).acts) :
    a.u.x ∈ (d.V none).sites := by
  obtain ⟨j, hj⟩ := d.repeated_mem.1 ha
  have h1 := ((d.through_raw j hs).ok d.D).1
  exact (hv_good h1 ((d.raw_block j hs).2 hj)).1.1

theorem same (hl : StdPorts Pal P Q lam)
    (hp : Play (Sum.elim E (rawE Q m)) s L)
    (hs : FitsRaw Q m (fun j => s (.inr j)))
    (hn : ∀ i, hv1 (d.V none) (s (.inl i), event (E i)) = [])
    (h0 : ∀ x ∈ (d.V none).sites, w (d.V none).t0 x = repeatWord Q m r x)
    (h1 : ∀ x ∈ (d.V none).sites, w (d.V none).t1 x = repeatWord Q m r x) :
    SameOn (d.V none) (layer (d.V none) lam w L) (d.repeated (fun j => s (.inr j))) := by
  let S : Rid b r → ℝ := fun j => s (.inr j)
  have e : (layer (d.V none) lam w L).acts = hv (d.V none) L := by
    change old (d.V none) lam ++ _ = _
    rw [d.block_old hl, List.nil_append]
  have he (a : Action) : a ∈ (layer (d.V none) lam w L).acts ↔ a ∈ (d.repeated S).acts := by
    rw [e, hp.fresh, d.repeated_mem]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact False.elim (List.not_mem_nil (by rw [← hn i]; exact hi))
      | inr j => exact ⟨j, (d.raw_block j hs).1 hi⟩
    · rintro ⟨j, hj⟩; exact ⟨.inr j, (d.raw_block j hs).2 hj⟩
  refine ⟨h0, h1, fun a ha => d.blockIn hs ((he a).1 ha), fun a ha => d.blockIn hs ha, fun x _ t => ?_⟩
  exact sep_eq (by rw [e]; exact hp.rd _) (d.repeated_rd hs) he x t

end Frame
#print axioms Frame.repeated_mem
#print axioms Frame.same
end FH.QG.SH.B
