/-
Some proof steps adapted from BareGap/Restriction in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareEquivalent

/-! A cofinal family in the last block, with no specified formula
for the lengths. Every shorter piece follows by restriction. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint
variable {m n : ℕ} {l : U}

def Tail (H : HeadData V) (n : ℕ) (P : U → Prop) :=
  ∀ x, Mem V x H.height → ∃ i j c, Check.NatAt V (n+1) i ∧ Mem V x j ∧
    Pos H i j c ∧ ∃ D : Book H c, P D.last

def Loose (H : HeadData V) (n : ℕ) := Tail H n (fun _ => True)

theorem pos_high (u : Pos H i j t) (m : Mem V x i) : Levels.Through V t H.height := by
  obtain ⟨A⟩ := Block.ofPrefix u.cert
  have sub : PacketTower.Below V H.height t := by
    apply emb H H.height_ord A.ord (Index.Row V A.graph x)
      (PacketTower.row H A.graph (Term.const x) (ident.fst id) (Term.snd _ _))
    · intro j l
      obtain ⟨r,f⟩ := A.total x j ⟨l,.inl m⟩
      exact ⟨r,(A.typed f).2,f⟩
    exact fun _ _ a _ _ _ h k => (A.cmp _ _ _ h _ _ _ k).2.mpr (.inr ⟨rfl,a⟩)
  by_cases l : Mem V H.height t
  · exact .inl l
  exact .inr (HeadClock.initial_eq H u.rank H.height_ord.1 sub l).symm

theorem pos_cut (u : Pos H i j t) (n : Check.NatAt V (m+1) i) :
    Levels.Through V t H.height := by
  obtain ⟨x,l,_⟩ := Check.in_omega H 0
  exact pos_high u (HeadClock.num_mem H l n (by omega))

theorem seek (H : HeadData V) (m : ℕ) (mq : Mem V q H.height) :
    ∃ i l, Check.NatAt V (m+1) i ∧ Mem V l H.height ∧ Mem V q l ∧
      ∀ t, Pos H i l t → Clock V H.height H.omega (m+1) q t := by
  obtain ⟨R,r,_⟩ := Check.in_omega H (m+1)
  obtain ⟨d,md,h⟩ := old_product H (omega_below H) (omega_below H)
  obtain ⟨u,mu,p⟩ := old_succ H mq
  obtain ⟨y,my,e⟩ := old_product H md mu
  obtain ⟨s,ms,v⟩ := old_succ H my
  obtain ⟨l,ml,w⟩ := old_succ H ms
  have a := prod_right H e (omega_square H h) _ ((p q).mpr (.inr rfl))
  exact ⟨R,l,r,ml,(w q).mpr (.inl ((v q).mpr (.inl a))),
    fun _ z => ⟨_,_,_,_,_,_,r,h,p,e,v,w,ml,z.cert⟩⟩

theorem Book.headRow (D : Book H c) : ∃ v s, Levels.Row V D.g H.height H.carrier v s :=
  D.head ▸ D.F.rows _ D.atHead

theorem makeBook (H : HeadData V) {g d : U}
    (h : Levels.History.Runs V c g d) (e : ∃ v s, Levels.Row V g H.height H.carrier v s) :
    ∃ D : Book H c, D.last=d := by
  obtain ⟨v,t,y⟩ := e
  obtain ⟨L,F⟩ := family H h
  exact ⟨⟨g,d,L,F,(F.unique y).symm,(h.2.2.2.1 _ _ _ _ y).1⟩,rfl⟩

theorem Book.shorten (D : Book H c) (l : Mem V t c) (v : Levels.Through V t H.height) :
    ∃ E : Book H t, PacketTower.Below V E.last D.last := by
  obtain ⟨_,_,e⟩ := D.F.rows _ (.inl l)
  obtain ⟨g,s,r⟩ := Levels.History.restrict H D.F.run e
  obtain ⟨u,w,p⟩ := D.headRow
  obtain ⟨E,m⟩ := makeBook H r ⟨u,w,(s.same v _ _ _).mp p⟩
  exact ⟨E,m.symm ▸ D.sub_end l⟩

theorem Book.cutoff (D : Book H c) (v : Pos H i j c)
    (k : Check.NatAt V (m+1) h) (u : Mem V l H.height) (b : Index.Before V h l i j) :
    ∃ t, Pos H h l t ∧ ∃ E : Book H t, PacketTower.Below V E.last D.last := by
  obtain ⟨A⟩ := Block.ofPrefix v.cert
  obtain ⟨t,e⟩ := A.total _ _ ⟨u,b⟩
  have g := pos_of_row A v.left v.right e
  exact ⟨t,g,D.shorten (A.typed e).2 (pos_cut g k)⟩

theorem Book.all_earlier (D : Book H c) (v : Pos H i j c)
    (num : Check.NatAt V (n+1) i) (m' : m<n) :
    Piece V H.height H.carrier H.omega D.last (m+1) := by
  intro x mx
  obtain ⟨R,l,k,u,_,b⟩ := seek H m mx
  obtain ⟨t,e,E,h⟩ := D.cutoff v k u (.inl (HeadClock.num_mem H k num (by omega)))
  exact ⟨t,E.g,E.last,b t e,E.F.run,E.headRow,h⟩

theorem Tail.whole {P : U → Prop} (s : Tail H n P) (l : m≤n) (mq : Mem V q H.height) :
    ∃ t, Clock V H.height H.omega (m+1) q t ∧ ∃ E : Book H t,
      ∃ r, P r ∧ PacketTower.Below V E.last r := by
  obtain ⟨R,d,k,u,_,w⟩ := seek H m mq
  obtain ⟨i,j,c,h,m,v,D,b⟩ := s d u
  have p : Index.Before V R d i j := by
    rcases l.eq_or_lt with rfl|t
    · exact .inr ⟨Check.unique H _ k h,m⟩
    exact .inl (HeadClock.num_mem H k h (by omega))
  obtain ⟨t,e,E,f⟩ := D.cutoff v k u p
  exact ⟨_,w _ e,_,_,b,f⟩

#print axioms Tail.whole
#print axioms Book.all_earlier
end OmegaY.PTO.Gap.Thin.Bare.Reglue
