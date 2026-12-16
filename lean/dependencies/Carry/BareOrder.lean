/-
Some proof steps adapted from BareGap/Restriction and BareGap/Block in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareTests
import OneYTruth.BareGap.Cut

/-! Positions have unique values, even for an externally ill-founded
clock. A bounded comparison of existing charts suffices. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


open Endpoint
variable {R l S e : U}

theorem before_trans (oi : Head.Ord V R) (oj : Head.Ord V l)
    (d : Index.Before V x y i j) (f : Index.Before V i j R l) :
    Index.Before V x y R l := by
  rcases f with h|⟨rfl,h⟩
  · exact .inl (d.elim (fun k => oi.1 _ h _ k) (fun k => k.1.symm ▸ h))
  exact d.imp_right (fun k => ⟨k.1,oj.1 _ h _ k.2⟩)

theorem cutChart (A : Block H R l c) (o : Head.Ord V R) (u : Head.Ord V l)
    (p : Index.Row V A.graph i j t) : Prefix V H.height i j t := by
  obtain ⟨⟨_,hij⟩,mt⟩ := A.typed p
  obtain ⟨w,h⟩ := parts H A.graph
  have defn : Def V {id} (fun z => ∃ u, Mem V u w ∧ ∃ y, Mem V y t ∧ Graph.Pair V z u y) :=
    exists_mem (.const w) (exists_mem (.const t) (pair ((ident.fst id).fst id)
      ((Term.snd _ id).fst id) (Term.snd _ id)))
  obtain ⟨g,cut⟩ := HeadClock.sliced H A.graph defn
  have same (i j r) : Index.Row V g i j r ↔ Index.Row V A.graph i j r ∧ Mem V r t := by
    constructor
    · rintro ⟨z,m,u,q,k⟩
      obtain ⟨d,_,_,y,ys,v⟩ := (cut _).mp m
      obtain ⟨_,rfl⟩ := k.injective v
      exact ⟨⟨z,d,u,q,k⟩,ys⟩
    rintro ⟨⟨z,m,u,q,k⟩,r⟩
    exact ⟨z,(cut _).mpr ⟨m,u,(h _ m _ _ k).1,_,r,k⟩,u,q,k⟩
  refine ⟨PairLex.member_ord A.ord mt,g,?_,?_,?_,?_⟩
  · intro z m
    have v := ((cut _).mp m).1
    obtain ⟨i,j,r,f,_,d⟩ := A.clean z v
    have k := (same _ _ _).mp ⟨z,m,d⟩
    exact ⟨i,j,r,⟨f.1,(A.cmp _ _ _ k.1 _ _ _ p).2.mp k.2⟩,k.2,d⟩
  · rintro i j ⟨mj,bef⟩
    obtain ⟨r,q⟩ := A.total i j ⟨mj,before_trans o u bef hij⟩
    exact ⟨_,(same _ _ _).mpr ⟨q,(A.cmp _ _ _ q _ _ _ p).2.mpr bef⟩⟩
  · intro r m
    obtain ⟨i,j,q⟩ := A.onto _ (A.ord.1 _ mt _ m)
    exact ⟨i,j,(same _ _ _).mpr ⟨q,m⟩⟩
  exact fun _ _ _ h _ _ _ q => A.cmp _ _ _ ((same _ _ _).mp h).1 _ _ _ ((same _ _ _).mp q).1

theorem chart_le (A : Block H i j t) (B : Block H i j r) :
    PacketTower.Below V t r := by
  apply emb H A.ord B.ord (B.join A) (B.defined A)
  · intro x m
    obtain ⟨s,k,g⟩ := A.onto _ m
    obtain ⟨y,h⟩ := B.total _ _ (A.typed g).1
    exact ⟨_,(B.typed h).2,s,k,g,h⟩
  rintro x y l _ u v ⟨i,j,h,d⟩ ⟨p,q,g,f⟩
  exact (B.cmp _ _ _ d _ _ _ f).2.mpr ((A.cmp _ _ _ h _ _ _ g).2.mp l)

theorem univocal (H : HeadData V) (a : Prefix V H.height i j t) (b : Prefix V H.height i j r) :
    t=r := by
  obtain ⟨A⟩ := Block.ofPrefix a
  obtain ⟨B⟩ := Block.ofPrefix b
  exact Check.ext H _ _ fun x => ⟨chart_le A B x,chart_le B A x⟩

structure Pos (H : HeadData V) (i j t : U) : Prop where
  left : Mem V i H.height
  right : Mem V j H.height
  cert : Prefix V H.height i j t

theorem Pos.rank (a : Pos H i j t) : Head.Ord V t := a.cert.1

theorem lift_before (u : Mem V R H.height) (d : Index.Before V i j R l) :
    Mem V i H.height :=
  d.elim (fun h => H.height_ord.1 _ u _ h) (fun h => h.1.symm ▸ u)

theorem pos_of_row (A : Block H R l c) (m : Mem V R H.height) (n : Mem V l H.height)
    (v : Index.Row V A.graph i j t) : Pos H i j t :=
  ⟨lift_before m (A.typed v).1.2,(A.typed v).1.1,
    cutChart A (PairLex.member_ord H.height_ord m) (PairLex.member_ord H.height_ord n) v⟩

theorem Pos.unique (a : Pos H i j t) (b : Pos H i j r) : t=r :=
  univocal H a.cert b.cert

theorem Pos.lt (a : Pos H i j t) (b : Pos H k l r) (v : Index.Before V i j k l) :
    Mem V t r := by
  obtain ⟨A⟩ := Block.ofPrefix b.cert
  obtain ⟨s,m⟩ := A.total _ _ ⟨a.right,v⟩
  exact (a.unique (pos_of_row A b.left b.right m)).symm ▸ (A.typed m).2

theorem lex_total (a : Pos H i j t) (b : Pos H k l r) :
    Index.Before V i j k l ∨ (i=k ∧ j=l) ∨ Index.Before V k l i j := by
  rcases PacketTower.compare H (PairLex.member_ord H.height_ord a.left)
      (PairLex.member_ord H.height_ord b.left) with m|rfl|m
  · exact .inl (.inl m)
  · rcases PacketTower.compare H (PairLex.member_ord H.height_ord a.right)
        (PairLex.member_ord H.height_ord b.right) with m|rfl|m
    · exact .inl (.inr ⟨rfl,m⟩)
    · exact .inr (.inl ⟨rfl,rfl⟩)
    exact .inr (.inr (.inr ⟨rfl,m⟩))
  exact .inr (.inr (.inl m))

theorem Pos.cmp (a : Pos H i j t) (b : Pos H k l r) :
    (t=r ↔ i=k ∧ j=l) ∧ (Mem V t r ↔ Index.Before V i j k l) := by
  constructor
  · constructor
    · rintro rfl
      rcases lex_total a b with h|h|h
      · exact (irreflexive H _ (a.lt b h)).elim
      · exact h
      exact (irreflexive H _ (b.lt a h)).elim
    rintro ⟨rfl,rfl⟩
    exact a.unique b
  refine ⟨fun m => ?_,a.lt b⟩
  rcases lex_total a b with h|⟨rfl,rfl⟩|h
  · exact h
  · exact (irreflexive H r (a.unique b ▸ m)).elim
  exact (irreflexive H _ (b.rank.1 _ m _ (b.lt a h))).elim

theorem Pos.previous (u : Pos H i j t) (m : Mem V x t) :
    ∃ h k, Pos H h k x ∧ Index.Before V h k i j := by
  obtain ⟨A⟩ := Block.ofPrefix u.cert
  obtain ⟨h,k,r⟩ := A.onto _ m
  exact ⟨h,k,pos_of_row A u.left u.right r,(A.typed r).1.2⟩

#print axioms Pos.cmp
#print axioms Pos.previous
end OmegaY.PTO.Gap.Thin.Bare.Reglue
