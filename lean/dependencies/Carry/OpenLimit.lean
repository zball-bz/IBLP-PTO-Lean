import Carry.OpenCuts

/-! A strict history at a nonzero limit past the old height.
Every earlier carrier can be followed by as many prescribed finite
steps as needed. There is no valuation or truth set at the limit. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History
variable {n : ℕ} {N g : U}

structure Horizon (H : HeadData V) where
  c : U
  g : U
  last : U
  run : Strict V c g last
  anc : ∃ v t, Levels.Row V g H.height H.carrier v t
  openEnd : Endpoint.Limit V c

namespace Horizon
variable {D : Horizon H}

def Cell (D : Horizon H) (b : U) := ∃ i v t, Levels.Row V D.g i b v t

theorem cover (W : Horizon H) (hx : Mem V x W.last) :
    ∃ b, W.Cell b ∧ Mem V x b := by
  obtain ⟨_,_,_,_,l,m⟩ := (W.run.2.2.2.2 _).mp hx
  exact ⟨_,⟨_,_,_,l⟩,m⟩

theorem Cell.sub (s : D.Cell b) : PacketTower.Below V b D.last := by
  obtain ⟨_,_,_,r⟩ := s
  exact fun _ h => D.run.subset r _ h

theorem Cell.trans (s : D.Cell b) : Head.Trans V b := by
  obtain ⟨_,_,_,r⟩ := s
  obtain ⟨_,_,sl,h,_⟩ := D.run.cut H (D.run.pre r)
  obtain ⟨L,f⟩ := family H h
  rw [f.unique ((sl.same (.inr rfl) _ _ _).mp r)]
  exact f.trans H _ (.inr rfl)

theorem cell_le (e : Levels.Row V D.g i a v t)
    (f : Levels.Row V D.g j b x z) (l : Levels.Through V j i) :
    PacketTower.Below V a b := by
  obtain ⟨_,_,sl,h,_⟩ := D.run.cut H (D.run.pre f)
  obtain ⟨L,k⟩ := family H h
  rw [k.unique ((sl.same l _ _ _).mp e),k.unique ((sl.same (.inr rfl) _ _ _).mp f)]
  rcases l with m|rfl
  · exact k.nested H _ _ m (.inr rfl)
  exact fun _ m => m

theorem Cell.both (l : D.Cell a) (u : D.Cell b) :
    ∃ p, D.Cell p ∧ PacketTower.Below V a p ∧ PacketTower.Below V b p := by
  obtain ⟨i,v,t,r⟩ := l
  obtain ⟨j,x,z,f⟩ := u
  rcases PacketTower.compare H (PairLex.member_ord D.run.1 (D.run.pre r))
      (PairLex.member_ord D.run.1 (D.run.pre f)) with m|rfl|m
  · exact ⟨b,⟨_,_,_,f⟩,cell_le r f (.inl m),fun _ h => h⟩
  · exact ⟨b,⟨_,_,_,f⟩,cell_le r f (.inr rfl),fun _ h => h⟩
  exact ⟨a,⟨_,_,_,r⟩,fun _ h => h,cell_le f r (.inl m)⟩

theorem Cell.more (u : D.Cell b) :
    ∃ y, D.Cell y ∧ ∃ v t, Truth.RowTest V b v t ∧ Levels.Def V (Truth.tests V) y b v t := by
  obtain ⟨i,x,z,h⟩ := u
  obtain ⟨j,m,f⟩ := D.openEnd.succ H D.run.1 (D.run.pre h)
  obtain ⟨y,v,t,d⟩ := D.run.2.2.1 _ m
  exact ⟨y,⟨j,_,_,d⟩,x,z,(D.run.2.2.2.1 _ _ _ _ h).2.2.1,
    (D.run.2.2.2.1 _ _ _ _ d).2.2.2.2.2 _ f _ _ _ h⟩

theorem Cell.succ (u : D.Cell b) : ∃ y, D.Cell y ∧ Step V b y := by
  obtain ⟨y,l,_,_,e,q⟩ := u.more
  exact ⟨_,l,Step.of_def H u.trans e q⟩

theorem wide (D : Horizon H) : ∃ b, D.Cell b ∧ Mem V H.carrier b ∧ Mem V H.height b := by
  obtain ⟨x,y,h⟩ := D.anc
  have u : D.Cell H.carrier := ⟨_,_,_,h⟩
  obtain ⟨b,l,e⟩ := u.succ
  have ma := e.level H ((H.old _).mp H.shared)
  obtain ⟨v,m,d⟩ := HeadClock.trace_exists e ma
  have eq := Canonical.ext H v H.height fun x => by rw [d,H.ordinals,← H.old]
  exact ⟨b,l,ma,eq ▸ m⟩

end Horizon
#print axioms Horizon.Cell.both
#print axioms Horizon.wide
end OmegaY.PTO.Gap.Thin.Bare.Reglue
