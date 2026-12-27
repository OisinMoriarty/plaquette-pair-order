/-
The marks of a moved label. Reversal exchanges the two conventions at
an integer plane, hence the bit. Only incidence, edge type and complete
units are compared; the site chosen for the heads need not agree.
-/
import FH.P84S_Star
import FH.CT_Seen
import FH.P84S_Compare
open FH.HI FH.HR FH.P FH.PA FH.PB FH.AR FH.R6 FH.CT FH.CT.Tags
noncomputable section
namespace FH.P84S
namespace Motion
variable {m : Motion} {n : ℕ} [NeZero n] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
    {ω : (Ysy b ε hor n).Ω} {Z : Finset (Sl n × Fin n)} {G H : Finset (MkB n n)}
local notation "𝐘" => Ysy b ε hor n

def part (m : Motion) : Role → Role
  | .un t l r s => .un (m.t.real t) (m.pair (l,r)).1 (m.pair (l,r)).2 (m.sign s)
  | .ps => .ps
  | .ed => .ed
def tok (m : Motion) (p : Token n n) : Token n n := (m.rc p.1,m.part p.2)

theorem tok_twice (p : Token n n) : m.tok (m.tok p) = p := by
  obtain ⟨c,r⟩ := p
  cases r <;> simp [tok,part]

def Sends (m : Motion) (G H : Finset (MkB n n)) : Prop := ∀ p, See G p → See H (m.tok p)

theorem marks_of (h : m.Sends G H) (k : m.Sends H G) : m.Marks G H := by
  have one : ∀ {G H : Finset (MkB n n)}, m.Sends G H → ∀ c d,
      atCell G c d → atCell H (m.rc c) d := by
    rintro G H h c d ⟨z,hz,rfl,e⟩
    obtain ⟨w,hw,q⟩ := h _ ⟨z,hz,rfl⟩
    refine ⟨w,hw,congrArg Prod.fst q,fun hd => ?_⟩
    have r : role w = m.part (role z) := congrArg Prod.snd q
    have e := e hd
    cases z <;> simp only [MkB.isEd,Bool.false_eq_true] at e
    cases w <;> simp only [role,part,reduceCtorEq] at r
    rfl
  have two : ∀ {G H : Finset (MkB n n)}, m.Sends G H → ∀ a, a ∈ unB G → m.actP a ∈ unB H := by
    intro G H h a ha
    obtain ⟨z,hz,e⟩ := mem_unB.mp ha
    obtain ⟨w,hw,q⟩ := h _ ⟨z,hz,rfl⟩
    have r : role w = m.part (role z) := congrArg Prod.snd q
    have c : w.cell = m.rc z.cell := congrArg Prod.fst q
    cases z with
    | ps => cases e
    | ed => cases e
    | un x t l r' s =>
      cases w with
      | ps => cases r
      | ed => cases r
      | un y u l' r'' s' =>
        obtain ⟨u,hu⟩ := u
        simp only [role,part,Role.un.injEq] at r
        obtain ⟨rfl,rfl,rfl,rfl⟩ := r
        have cs : y = m.pl x := by
          change cellR (y,_) = m.rc (cellR (x,t.1)) at c
          rw [m.rc_cellR] at c
          unfold cellR at c
          split at c <;> exact congrArg (fun p : RC n n => p.1.1) c
        subst y
        refine mem_unB.mpr ⟨_,hw,?_⟩
        obtain rfl := (Option.some.inj e).symm
        simp only [MkB.act,actP,ac,List.map_cons,List.map_nil,Option.map_some,unit,Prod.mk.eta]
        congr 5
        exact decide_eq_decide.mpr (m.sign_ne s)
  constructor
  · intro c d
    exact ⟨one h c d,fun q => by simpa using one k _ d q⟩
  · intro a
    exact ⟨two h a,fun q => by simpa using two k _ q⟩

open Classical in
theorem Sends.filter (h : m.Sends G H) (S T : Finset (RC n n)) (e : ∀ c, c ∈ S → m.rc c ∈ T) :
    m.Sends (G.filter fun z => z.cell ∈ S) (H.filter fun z => z.cell ∈ T) := by
  rintro p ⟨z,hz,rfl⟩
  obtain ⟨hz,hc⟩ := Finset.mem_filter.mp hz
  obtain ⟨w,hw,q⟩ := h _ ⟨z,hz,rfl⟩
  refine ⟨w,Finset.mem_filter.mpr ⟨hw,?_⟩,q⟩
  rw [show w.cell = m.rc z.cell from congrArg Prod.fst q]
  exact e _ hc

theorem level_turn (χ : Bool) (t : ℝ) :
    lvl (xor m.t.rev χ) (m.t.real t) = m.t.idx 0 (lvl χ t) := by
  cases e : m.t with
  | keep => simp [Sign.rev,Sign.real,Sign.idx]
  | turn c =>
    cases χ
    · simp only [Sign.rev,Bool.xor_false,lvl,if_true,Bool.false_eq_true,if_false,Sign.real,Sign.idx]
      rw [show (c:ℝ)-t = -t+c by ring,Int.ceil_add_intCast,Int.ceil_neg]; ring
    · simp only [Sign.rev,Bool.xor_true,lvl,if_true,Bool.not_true,Bool.false_eq_true,if_false,
        Sign.real,Sign.idx]
      rw [show (c:ℝ)-t = -t+c by ring,Int.floor_add_intCast,Int.floor_neg]; ring

theorem station_turn (x : Sl n) (j : ℤ) :
    m.rc (station (J:=n) x j) = station (m.mv x) (m.t.idx 0 j) := by
  have e : m.t.slot 2 (tj n (j-1)) = tj n (m.t.idx 0 j - 1) := by
    rw [Sign.slot_turn]
    congr 1
    cases m.t <;> simp only [Sign.idx]
    ring
  change (((m.x.slot 0 x.1,m.y.slot 0 x.2),m.t.slot (1+1) (tj n (j-1))),some 2) = _
  rw [show (1:ℤ)+1=2 by norm_num,e]
  rfl

/-- The pair of traces at an integer plane, on an internal bond. -/
theorem trace_turn (X : Finset (Sl n)) (x : Sl n) (hx : x ∈ X) (j : ℤ) (p : Fin 2 × Bool)
    (hp : (nxt (d:=n) (J:=n) (x,tj n j) p.1.castSucc).1 ∈ X) :
    ∃ y ∈ X, ∃ q : Fin 2 × Bool,
      m.mv (nxt (d:=n) (J:=n) (y,tj n j) q.1.castSucc).1 = m.mv
        (nxt (d:=n) (J:=n) (y,tj n j) q.1.castSucc).1 ∧
      (∃ w ∈ X, (nxt (d:=n) (J:=n) (m.mv y,tj n (m.t.idx 0 j)) q.1.castSucc).1 = m.mv w) ∧
      m.rc (endPt (J:=n) x j p) = endPt (m.mv y) (m.t.idx 0 j) q := by
  obtain ⟨i,δ⟩ := p
  have clock : tj n (m.t.idx 0 j - if xor m.t.rev δ then 1 else 0) =
      m.t.slot 1 (tj n (j - if δ then 1 else 0)) := by
    rw [Sign.slot_turn]
    congr 1
    cases m.t <;> cases δ <;> simp [Sign.idx,Sign.rev] <;> ring
  have fst : ∀ (y : Sl n) (s t : Fin n), (nxt (d:=n) (J:=n) (y,s) i.castSucc).1 =
      (Gate.step (J:=n) (y,t) i.castSucc).1 := by
    intro y s t; fin_cases i <;> rfl
  have snd : ∀ (y : Sl n) (t : Fin n), (Gate.step (J:=n) (y,t) i.castSucc).2 = t := by
    intro y t; fin_cases i <;> rfl
  let t := tj n (j - if δ then 1 else 0)
  have r := rc_mid (m:=m) (x,t) i.castSucc
  have s := step_turn (m:=m) (x,t) i.castSucc
  let y := (Gate.step (J:=n) (x,t) i.castSucc).1
  have hy : y ∈ X := by change (Gate.step (J:=n) (x,t) i.castSucc).1 ∈ X; rw [← fst x (tj n j)]; exact hp
  cases e : (m.along i.castSucc).rev <;>
    simp only [e,Bool.false_eq_true,if_false,if_true] at r s
  · refine ⟨x,hx,(i,xor m.t.rev δ),rfl,⟨y,hy,?_⟩,?_⟩
    · rw [fst _ _ (m.mb (x,t)).2]
      exact congrArg Prod.fst s
    · refine r.trans ?_
      exact Prod.ext (Prod.ext rfl clock.symm) rfl
  · refine ⟨y,hy,(i,xor m.t.rev δ),rfl,⟨x,hx,?_⟩,?_⟩
    · rw [fst _ _ (m.mb (Gate.step (x,t) i.castSucc)).2]
      exact congrArg Prod.fst s
    · refine r.trans ?_
      refine Prod.ext (Prod.ext rfl ?_) rfl
      refine Eq.trans ?_ clock.symm
      change m.t.slot 1 (Gate.step (J:=n) (x,t) i.castSucc).2 = _
      rw [snd]

theorem vertices (χ : Bool) (z : Token n n) (h : hasV b ε hor n n ω χ z) :
    hasV b ε hor n n (m.config ω) (xor m.t.rev χ) (m.tok z) := by
  obtain ⟨i,x,hx,hz⟩ := h
  let k := m.turnFin ω.1.1 i
  have hk : (m.config ω).1.2.1 k = m.atom (ω.1.2.1 i) := by
    rw [vertex_at]; exact congrArg (fun j => m.atom (ω.1.2.1 j)) (turnFin_twice _ i)
  have ht : (m.config ω).2 k = m.t.real (ω.2 i) :=
    congrArg (fun j => m.t.real (ω.2 j)) (turnFin_twice _ i)
  have lab : ∀ y, b.prox ((m.atom (ω.1.2.1 i)).2.1 (m.mv y)) =
      (m.pair (b.prox ((ω.1.2.1 i).2.1 y),b.prox ((ω.1.2.1 i).2.2 y))).1 ∧
      b.prox ((m.atom (ω.1.2.1 i)).2.2 (m.mv y)) =
      (m.pair (b.prox ((ω.1.2.1 i).2.1 y),b.prox ((ω.1.2.1 i).2.2 y))).2 := by
    intro y
    unfold atom pair
    cases m.t.rev <;> simp only [Bool.false_eq_true,if_false,if_true,shift_at,and_self]
  have hs : (m.atom (ω.1.2.1 i)).1.src = m.sign (ω.1.2.1 i).1.src := m.letter_src _
  have use : ∀ y ∈ (𝐘).X (ω.1.2.1 i).1,
      V ((𝐘).X (m.atom (ω.1.2.1 i)).1) (m.mv y) (m.t.idx 0 (lvl χ (ω.2 i))) (m.t.real (ω.2 i))
        (m.pair (b.prox ((ω.1.2.1 i).2.1 y),b.prox ((ω.1.2.1 i).2.2 y))).1
        (m.pair (b.prox ((ω.1.2.1 i).2.1 y),b.prox ((ω.1.2.1 i).2.2 y))).2
        (m.sign (ω.1.2.1 i).1.src) (m.tok z) →
      hasV b ε hor n n (m.config ω) (xor m.t.rev χ) (m.tok z) := by
    intro y hy hv
    refine ⟨k,m.mv y,?_,?_⟩
    · rw [hk]; exact (support' _ y).mpr hy
    · rw [hk,ht,level_turn,(lab y).1,(lab y).2,hs]
      exact hv
  rcases hz with rfl|rfl|rfl|rfl|⟨p,hp,rfl⟩
  · exact use x hx (.inl (Prod.ext (m.rc_cellR _ _).symm rfl))
  · exact use x hx (.inr (.inl (Prod.ext (station_turn _ _).symm rfl)))
  · exact use x hx (.inr (.inr (.inl (Prod.ext (m.rc_cellR _ _).symm rfl))))
  · exact use x hx (.inr (.inr (.inr (.inl (Prod.ext (station_turn _ _).symm rfl)))))
  · obtain ⟨y,hy,q,-,⟨w,hw,e⟩,r⟩ := trace_turn (m:=m) _ x hx _ p hp
    refine use y hy (.inr (.inr (.inr (.inr ⟨q,?_,Prod.ext r.symm rfl⟩))))
    rw [e]
    exact (support' _ w).mpr hw

theorem wires (h : m.Inner ω) (χ : Bool) (z : Token n n) (hz : hasW b ε hor n n ω χ z) :
    hasW b ε hor n n (m.config ω) (xor m.t.rev χ) (m.tok z) := by
  obtain ⟨⟨x,j⟩,q,hz⟩ := hz
  dsimp only at q hz
  obtain ⟨p0,p1,pf⟩ := h.alive q
  obtain ⟨i,hi,hl⟩ : ∃ i : Fin n, i.val = j.val + (if χ then 0 else 1) ∧
      level j χ = (i.val:ℝ) := by
    cases χ with
    | true => exact ⟨j,by simp,rfl⟩
    | false =>
      have hj : j.val + 1 < n := by
        by_contra! g
        have e : j.val+1 = n := by omega
        simp [level,e] at p0
      exact ⟨⟨_,hj⟩,rfl,by simp [level,Nat.mod_eq_of_lt hj]⟩
  rw [hl,Int.floor_natCast,CT.tj_plain] at pf
  have fr := h.f _ pf
  have vi := (m.place_base (x,i) fr).2
  dsimp only at vi
  have hn := h.hn
  have bd : (m.t.slot 1 i).val + 1 < n := by
    have g := (m.mem_frame.mp fr).2.2.2.2.2
    rw [m.rc_none] at g
    change (((m.t.slot 1 i).val:ℝ) + 1/2 + (if (none:Option (Fin 3)) = some 2 then (1:ℝ)/2 else 0)) ≤ _ at g
    rw [if_neg (by simp)] at g
    have r : (16:ℝ) ≤ n := by exact_mod_cast hn
    have : ((m.t.slot 1 i).val:ℝ) + 1 < n := by linarith
    exact_mod_cast this
  let j' := m.t.slot 1 j
  have key : (j'.val:ℤ) = m.t.idx 1 j.val ∧ level j' (xor m.t.rev χ) = m.t.real (level j χ) := by
    rw [hl]
    cases e : m.t with
    | keep =>
      have hj : j' = j := by change m.t.slot 1 j = j; rw [e]; exact Sign.keep_slot _ _
      rw [hj]
      refine ⟨rfl,?_⟩
      simp only [Sign.rev,Bool.false_xor,Sign.real]
      exact hl
    | turn c =>
      rw [e] at vi bd
      cases χ with
      | true =>
        have hij : i = j := Fin.ext (by simpa using hi)
        subst i
        have hj : j' = (Sign.turn c).slot 1 j := by change m.t.slot 1 j = _; rw [e]
        rw [hj]
        refine ⟨vi,?_⟩
        simp only [Sign.rev,Bool.xor_true,Bool.not_true,level,Bool.false_eq_true,if_false,Sign.real]
        rw [Nat.mod_eq_of_lt bd]
        simp only [Sign.idx] at vi
        have : (((Sign.turn c).slot 1 j).val:ℝ) = c - j.val - 1 := by exact_mod_cast vi
        push_cast
        rw [this]; ring
      | false =>
        simp only [Bool.false_eq_true,if_false] at hi
        simp only [Sign.idx] at vi
        have hv : (j'.val:ℤ) = c - j.val - 1 := by
          have a : j' = tj n (c - j.val - 1) := by change m.t.slot 1 j = _; rw [e]; rfl
          rw [a]
          exact tj_value ⟨by omega,by omega⟩
        refine ⟨hv,?_⟩
        simp only [Sign.rev,Bool.xor_false,level,if_true,Sign.real]
        have hv' : (j'.val:ℝ) = c - j.val - 1 := by exact_mod_cast hv
        have hi' : (i.val:ℝ) = j.val + 1 := by exact_mod_cast hi
        rw [hv',hi']; ring
  refine ⟨(m.mv x,j'),?_,?_⟩
  · change stt _ (level j' _) (m.mv x) ≠ none
    rw [key.2,state h.v (fun k e => h.q k i.val (by rw [e,hl]))]
    exact q
  · change W (m.mv x) j' _
    have s1 := station_turn (m:=m) x (j.val:ℤ)
    have s2 := station_turn (m:=m) x ((j.val:ℤ)+1)
    have turns : (m.rc (station (J:=n) x j.val) = station (m.mv x) j'.val ∧
        m.rc (station (J:=n) x ((j.val:ℤ)+1)) = station (m.mv x) ((j'.val:ℤ)+1)) ∨
        (m.rc (station (J:=n) x j.val) = station (m.mv x) ((j'.val:ℤ)+1) ∧
        m.rc (station (J:=n) x ((j.val:ℤ)+1)) = station (m.mv x) j'.val) := by
      have k := key.1
      rw [s1,s2,k]
      cases m.t with
      | keep => exact .inl ⟨rfl,rfl⟩
      | turn c =>
        right
        simp only [Sign.idx]
        constructor <;> congr 1 <;> ring
    rcases turns with ⟨a,c⟩|⟨a,c⟩ <;> rcases hz with rfl|rfl|rfl|rfl|rfl
    · exact .inl (Prod.ext a.symm rfl)
    · exact .inr (.inl (Prod.ext c.symm rfl))
    · exact .inr (.inr (.inl (Prod.ext (show _ = _ from (m.rc_none (x,j)).symm) rfl)))
    · exact .inr (.inr (.inr (.inl (Prod.ext a.symm rfl))))
    · exact .inr (.inr (.inr (.inr (Prod.ext c.symm rfl))))
    · exact .inr (.inl (Prod.ext a.symm rfl))
    · exact .inl (Prod.ext c.symm rfl)
    · exact .inr (.inr (.inl (Prod.ext (show _ = _ from (m.rc_none (x,j)).symm) rfl)))
    · exact .inr (.inr (.inr (.inr (Prod.ext a.symm rfl))))
    · exact .inr (.inr (.inr (.inl (Prod.ext c.symm rfl))))

theorem sends (h : m.Inner ω) (χ : Bool) :
    m.Sends (mkB b ε hor n n (ω,χ)) (mkB b ε hor n n (m.config ω,xor m.t.rev χ)) := fun p hp =>
  (seen h.simplex).2 (((seen h.s).1 hp).imp (vertices χ p) (wires h χ p))

open Classical in
theorem link_marks (hn : 16 ≤ n) (hD : D.Good) (hz : m.Fits Z)
    {θ θ' : (Ysy b ε hor n).Ω × Bool} (h : m.Link Z θ θ') :
    m.Marks ((mkB b ε hor n n (orient θ)).filter fun z => z.cell ∈ SZr n n Z)
      ((mkB b ε hor n n (orient θ')).filter fun z => z.cell ∈ SZr n n (Z.image m.mb)) := by
  obtain ⟨ω,χ⟩ := θ
  obtain ⟨ω',χ'⟩ := θ'
  obtain ⟨⟨hc,e⟩,eχ⟩ := h
  dsimp only at hc e eχ
  subst ω' χ'
  have i := inner_of hn hD hz hc
  rw [orient_fixed _ i.q,orient_fixed _ i.ticks]
  have back := sends i.moved (xor m.t.rev χ)
  rw [config_twice,show xor m.t.rev (xor m.t.rev χ) = χ by cases m.t.rev <;> cases χ <;> rfl] at back
  exact marks_of ((sends i χ).filter _ _ fun c hc => (star_mem c).mpr hc)
    (back.filter _ _ fun c hc => (star_mem _).mp (by rwa [m.rc_rc]))
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.marks_of
#print axioms FH.P84S.Motion.link_marks
