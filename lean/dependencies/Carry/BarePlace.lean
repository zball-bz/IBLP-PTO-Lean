import Carry.BareOld
import OneYTruth.Gap.HistoryBudget

/-! The local clock stores both the rank computation and the log.
No graph-selection principle is part of this construction. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r t u v w x y z : U}


open Levels.History
variable {g s : U} {L : U → U}

structure Saved (H : HeadData V) (p i j t : U) : Prop where
  chart : Present V p H.height i j t
  log : ∃ k, Mem V k p ∧ ∃ d, Mem V d p ∧ Runs V t k d

theorem Saved.mono (s : Saved H p i j t) (e : PacketTower.Below V p b) : Saved H b i j t := by
  obtain ⟨⟨g,m,r⟩,k,l,d,h,u⟩ := s
  exact ⟨⟨g,e _ m,r⟩,k,e _ l,d,e _ h,u⟩

theorem Saved.pos (s : Saved H p i j t) (mi : Mem V i H.height) (mj : Mem V j H.height) :
    Pos H i j t := by
  obtain ⟨_,_,c⟩ := s.chart
  exact ⟨mi,mj,asPrefix.mpr ⟨_,c⟩⟩

theorem Saved.kept (s : Saved H p i j t) (r : RoomFor H p)
    (hi : Mem V i H.height) (hj : Mem V j H.height) (ht : Mem V t p) :
    Keeps H p i j t := by
  obtain ⟨k,l,d,h,u⟩ := s.log
  exact ⟨⟨r,r.1 _ r.2.2 _ hi,r.1 _ r.2.2 _ hj,ht,s.chart⟩,k,l,d,h,r,ht,l,h,u⟩

theorem old_saved (H : HeadData V) (vl : Constructible Truth.checks (part V))
    (u : Pos H i j t) (h : Index.Zero V i) : Saved H H.carrier i j t := by
  obtain ⟨g,l,r⟩ := zero_present H h u.right
  obtain rfl := univocal H u.cert (asPrefix.mpr ⟨g,r⟩)
  exact ⟨⟨g,l,r⟩,old_runs H vl u.right⟩

def HaveBefore (H : HeadData V) (p t : U) :=
  ∀ i j r, Pos H i j r → Mem V r t → Saved H p i j r

theorem cut_present (u : Pos H i j t) (s : Step V p q) (r : RoomFor H p)
    (mt : Mem V t p) (cl : Closed V p) (prev : HaveBefore H p t) :
    Present V q H.height i j t := by
  obtain ⟨g,l,d⟩ := draw H s r.omega r.2.2 mt cl
  have body {x y z} (m : Index.Row V g x y z) : Pos H x y z ∧ Mem V z t := by
    obtain ⟨w,m,k⟩ := m
    obtain ⟨x',y',z',a,b,c,e,f,_,n⟩ := (d _).mp m
    obtain ⟨rfl,rfl,rfl⟩ := k.injective e
    exact ⟨⟨a,b,asPrefix.mpr ⟨f,n⟩⟩,c⟩
  have place {x y z} (v : Pos H x y z) (m : Mem V z t) : Index.Row V g x y z := by
    obtain ⟨d₀,df,f⟩ := cl.pair x y (r.1 _ r.2.2 _ v.left) (r.1 _ r.2.2 _ v.right)
    obtain ⟨w,_,k⟩ := cl.pair d₀ z df (r.1 _ mt _ m)
    exact ⟨w,(d _).mpr ⟨x,y,z,v.left,v.right,m,⟨d₀,f,k⟩,(prev x y z v m).chart⟩,d₀,f,k⟩
  refine ⟨g,l,u.rank,?_,?_,?_,?_⟩
  · intro w m
    obtain ⟨x,y,z,_,_,e,k,_⟩ := (d _).mp m
    have v := (body (x:=x) (y:=y) (z:=z) ⟨w,m,k⟩).1
    exact ⟨x,y,z,⟨v.right,(v.cmp u).2.mp e⟩,e,k⟩
  · intro x y v
    obtain ⟨A⟩ := Endpoint.Block.ofPrefix u.cert
    obtain ⟨z,k⟩ := A.total x y v
    exact ⟨z,place (pos_of_row A u.left u.right k) (A.typed k).2⟩
  · intro z m
    obtain ⟨x,y,h,_⟩ := u.previous m
    exact ⟨_,_,place h m⟩
  exact fun _ _ _ m _ _ _ k => (body m).1.cmp (body k).1

theorem place_both (u : Pos H i j t) (w : RoomFor H p) (mt : Mem V t p)
    (ma : Mem V (L t) p) (eq : Equation V L t) (prev : HaveBefore H p t)
    (compatible : ∀ v, Mem V v t → ∀ l d, Runs V v l d → d=L v)
    (small : Room V p) (first : Step V p q)
    (large : Truth.Partial.Space V r) (second : Step V r s)
    (up : PacketTower.Below V q r) (top : PacketTower.Below V s b) (closed : Closed V b) :
    Saved H b i j t := by
  have prior : Levels.History.Earlier V L p t := by
    intro v m
    obtain ⟨x,y,l,_⟩ := u.previous m
    obtain ⟨g,mg,d,_,h⟩ := (prev _ _ _ l m).log
    exact ⟨g,mg,compatible v m g d h ▸ h⟩
  obtain ⟨k,l,v⟩ := Levels.History.build H u.rank eq prior small first large second
    w.omega mt ma up top closed
  have grow : PacketTower.Below V q b := fun _ m => top _ (second.sub H (up _ m))
  obtain ⟨z,m,h⟩ := cut_present u first w mt (small.closed H) prev
  exact ⟨⟨z,grow _ m,h⟩,k,l,L t,grow _ (first.sub H ma),v⟩

#print axioms place_both
end OmegaY.PTO.Gap.Thin.Bare.Reglue
