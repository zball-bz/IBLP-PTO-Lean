import Carry.BareConserve
import OneYTruth.Gap.HistoryAbsolute

/-! A model with no objects outside the open union. This restriction
will turn out to be conservative for all individual WO assertions. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History
variable {n : ℕ} {R : U}

def Exhaust (H : HeadData V) (R : U) :=
  ∀ x, ∃ q c g d, Pos H R q c ∧ Runs V c g d ∧ Mem V x d

def LocalHist (V : ℕ → U → U → Prop) :=
  ∀ i, Head.Ord V i → ∃ g d, Runs V i g d

theorem Exhaust.vl (u : Exhaust H R) : Constructible Truth.checks V := by
  intro x
  obtain ⟨q,c,g,d,_,r,l⟩ := u x
  exact ⟨c,g,d,by rw [Truth.local_exact]; exact r,l⟩

theorem Exhaust.cover (v : Exhaust H R) (num : Check.NatAt V (n+1) R)
    (M : Ground V) (eq : M.toHeadData=H) (o : Head.Ord V i) :
    ∃ q c, Pos H R q c ∧ Mem V i c ∧ ∃ D : Book H c, Mem V i D.last := by
  subst H
  obtain ⟨q,c,g,d,p,r,m⟩ := v i
  obtain ⟨D,rfl⟩ := makeBook M.toHeadData r (head_at M r (pos_cut p num))
  have a := D.trace c (.inr rfl) (pos_cut p num)
  rw [←D.end_eq] at a
  exact ⟨q,c,p,(a _).mpr ⟨m,o⟩,D,m⟩

theorem Exhaust.lc (M : Ground V) (v : Exhaust M.toHeadData R)
    (num : Check.NatAt V (n+1) R) : LocalHist V := by
  intro i o
  obtain ⟨_,_,_,m,D,_⟩ := v.cover num M rfl o
  obtain ⟨_,_,e⟩ := D.F.rows i (.inl m)
  obtain ⟨k,_,l⟩ := Levels.History.restrict M.toHeadData D.F.run e
  exact ⟨_,_,l⟩

theorem Exhaust.addresses (M : Ground V) (v : Exhaust M.toHeadData R)
    (num : Check.NatAt V (n+1) R)
    (s : Check.Succ V R u) :
    Head.Ord V i ↔ InRange M.toHeadData u i := by
  constructor
  · intro o
    obtain ⟨q,c,p,m,_⟩ := v.cover num M rfl o
    obtain ⟨j,k,w,b⟩ := p.previous m
    exact ⟨j,k,(s j).mpr (b.imp_right And.left),w⟩
  rintro ⟨_,_,_,w⟩
  exact w.rank

theorem Chain.exhaust (S : Chain V n) : Exhaust S.core S.idx := by
  intro x
  obtain ⟨d,⟨q,c,l,D,rfl⟩,m⟩ := x.property
  let q' : S.Obj := ⟨q,S.down S.cap _ l.right⟩
  obtain ⟨p,h⟩ := S.has_each q' l.right
  obtain ⟨e,r,E,_⟩ := unroll S.ground S.index h l.right
  refine ⟨q',e,E.g,E.last,r,E.F.run,?_⟩
  have pos : Pos S.head S.R q e.val := by
    obtain ⟨g,v⟩ := asPrefix.mp r.cert
    exact ⟨l.left,l.right,asPrefix.mpr
      ⟨g.val,(Passing.code S.passage S.cap S.idx q' e g).mp v⟩⟩
  have f := (Truth.history_absolute S.core S.head S.baseMap S.passage.mem
    S.passage.down rfl e E.g E.last).mp E.F.run
  have eq := l.unique pos
  change Runs V e.val E.g.val E.last.val at f
  rw [←eq] at f
  change Mem V x.val E.last.val
  rw [←(Levels.History.unique S.head D.F.run f).2]
  exact m

#print axioms Chain.exhaust
#print axioms Exhaust.addresses
#print axioms Exhaust.lc
end OmegaY.PTO.Gap.Thin.Bare.Reglue
