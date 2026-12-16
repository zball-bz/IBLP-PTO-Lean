import Carry.BareMany

/-! Take the union of all carriers at the last-block addresses inside a
model of the open theory. This is an external subtype. The ambient
structure need not contain a set of all these carriers. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


variable {n : ℕ}

structure Chain (V : ℕ → U → U → Prop) (n : ℕ) where
  M : Ground V
  R : U
  num : Check.NatAt V (n+1) R
  each : Each M.toHeadData R

namespace Chain
variable (S : Chain V n)

abbrev head := S.M.toHeadData

def Stage (q c d : U) :=
  Pos S.head S.R q c ∧ ∃ D : Book S.head c, D.last=d

def Level (d : U) := ∃ q c, S.Stage q c d

def inside (x : U) := ∃ d, S.Level d ∧ Mem V x d
abbrev Obj := {x : U // S.inside x}
def rel (i : ℕ) (x y : S.Obj) := V i x.val y.val

theorem stage (m : Mem V q S.M.height) : ∃ c d, S.Stage q c d := by
  obtain ⟨p,h⟩ := S.each q m
  obtain ⟨c,v,D,_⟩ := unroll S.M S.num h m
  exact ⟨_,_,v,D,rfl⟩

theorem Stage.least {S : Chain V n} (h : S.Stage q c d) : Levels.Through V c S.M.height :=
  pos_cut h.1 S.num

theorem Stage.ord {S : Chain V n} (h : S.Stage q c d) : Head.Ord V c := h.1.rank

theorem Stage.trace {S : Chain V n} (h : S.Stage q c d) : HeadClock.Trace V d c := by
  obtain ⟨u,D,rfl⟩ := h
  rw [D.end_eq]
  exact D.trace _ (.inr rfl) (pos_cut u S.num)

theorem Stage.sub {S : Chain V n} (h : S.Stage q c d) :
    PacketTower.Below V S.M.carrier d := by
  obtain ⟨u,D,rfl⟩ := h
  rw [D.end_eq]
  exact D.through _ (.inr rfl) (pos_cut u S.num)

theorem Stage.trans {S : Chain V n} (h : S.Stage q c d) : Head.Trans V d := by
  obtain ⟨_,D,rfl⟩ := h
  rw [D.end_eq]
  exact D.F.trans S.head _ (.inr rfl)

theorem Stage.compare {S : Chain V n} (u : S.Stage q c d) (v : S.Stage i j a)
    (h : Mem V q i) : Mem V c j ∧ Mem V d a := by
  obtain ⟨s,D,rfl⟩ := u
  obtain ⟨r,E,rfl⟩ := v
  have m := s.lt r (.inr ⟨rfl,h⟩)
  have k := E.contains (.inr rfl) m (pos_cut s S.num)
  rw [E.overlap D m,E.end_eq]
  exact ⟨m,k⟩

theorem Stage.single {S : Chain V n} (u : S.Stage q c d) (v : S.Stage q j a) :
    c=j ∧ d=a := by
  obtain ⟨s,D,rfl⟩ := u
  obtain ⟨r,E,rfl⟩ := v
  obtain rfl := s.unique r
  exact ⟨rfl,(Levels.History.unique S.head D.F.run E.F.run).2⟩

theorem Level.trans {S : Chain V n} (h : S.Level d) : Head.Trans V d := by
  obtain ⟨_,_,u⟩ := h
  exact Stage.trans u

theorem Level.inclusion {S : Chain V n} (h : S.Level d) (k : S.Level a) :
    PacketTower.Below V d a ∨ PacketTower.Below V a d := by
  obtain ⟨q,c,u⟩ := h
  obtain ⟨i,j,v⟩ := k
  rcases PacketTower.compare S.head
      (PairLex.member_ord S.head.height_ord u.1.right)
      (PairLex.member_ord S.head.height_ord v.1.right) with m|rfl|m
  · exact .inl (Stage.trans v _ (Stage.compare u v m).2)
  · obtain rfl := (Stage.single u v).2
    exact .inl fun _ l => l
  exact .inr (Stage.trans u _ (Stage.compare v u m).2)

theorem Level.later {S : Chain V n} (h : S.Level d) : ∃ a, S.Level a ∧ Mem V d a := by
  obtain ⟨q,c,u⟩ := h
  obtain ⟨j,l,m⟩ := height_open S.head _ u.1.right
  obtain ⟨s,b,k⟩ := S.stage m
  exact ⟨b,⟨j,s,k⟩,(Stage.compare u k l).2⟩

theorem old (e : V 9 x x) : S.inside x := by
  obtain ⟨t,b,u⟩ := S.stage (omega_below S.head)
  exact ⟨_,⟨_,_,u⟩,Stage.sub u _ ((S.head.old _).mp e)⟩

theorem head_in : S.inside S.M.carrier ∧ S.inside S.M.height := by
  obtain ⟨t,b,u⟩ := S.stage (omega_below S.head)
  obtain ⟨a,l,m⟩ := height_open S.head _ u.1.right
  obtain ⟨s,d,v⟩ := S.stage m
  have lt := (Stage.compare u v l).1
  have k := (Stage.trace v S.M.height).mp (Stage.least u |>.elim
    (fun h => (Stage.ord v).1 _ lt _ h) (fun e => e.symm ▸ lt))
  refine ⟨⟨d,⟨_,_,v⟩,?_⟩,⟨d,⟨_,_,v⟩,k.1⟩⟩
  obtain ⟨p,E,rfl⟩ := v
  rw [E.end_eq,←E.head]
  exact E.contains (.inr rfl) ((E.trace _ (.inr rfl) (pos_cut p S.num) _).mpr
    ⟨E.end_eq ▸ k.1,S.head.height_ord⟩) (.inr rfl)

theorem down (x : S.Obj) (y : U) (e : Mem V y x.val) : S.inside y := by
  obtain ⟨d,h,m⟩ := x.property
  exact ⟨d,h,Level.trans h _ m _ e⟩

theorem in_level {S : Chain V n} (d : S.Level a) {x : U} (u : Mem V x a) : S.inside x :=
  ⟨a,d,u⟩

end Chain
#print axioms Chain.head_in
end OmegaY.PTO.Gap.Thin.Bare.Reglue
