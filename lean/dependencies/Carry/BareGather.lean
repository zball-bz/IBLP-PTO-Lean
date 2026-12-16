import Carry.BareTotal

/-! Bounded separation produces the ordinal and its actual graph, not
only an external description by a class of addresses. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


variable {N : U}
def InRange (H : HeadData V) (N t : U) := ∃ i j, Mem V i N ∧ Pos H i j t

theorem InRange.down (o : Head.Ord V N) (u : InRange H N t) (m : Mem V x t) :
    InRange H N x := by
  obtain ⟨i,j,l,e⟩ := u
  obtain ⟨a,b,v,f⟩ := e.previous m
  exact ⟨_,_,f.elim (fun d => o.1 _ l _ d) (fun s => s.1.symm ▸ l),v⟩

def TimesSet (H : HeadData V) (N c : U) :=
  ∀ t, Mem V t c ↔ InRange H N t

theorem TimesSet.ord (o : Head.Ord V N) (s : TimesSet H N c) : Head.Ord V c := by
  refine ⟨fun t h x l => (s _).mpr (((s _).mp h).down o l),?_⟩
  intro t h
  obtain ⟨_,_,_,u⟩ := (s t).mp h
  exact u.rank.1

namespace Full
variable (F : Full H N z)
include F

theorem domain : ∃ c, TimesSet H N c := by
  have d := exists_mem (Term.const N) (exists_mem (Term.const H.height)
    (F.small ((Term.snd _ id).fst id) (Term.snd _ id) ((ident.fst id).fst id)))
  obtain ⟨c,h⟩ := HeadClock.sliced H z d
  refine ⟨c,fun x => (h _).trans ?_⟩
  constructor
  · rintro ⟨_,i,_,j,_,l,e⟩
    exact ⟨i,j,l,e⟩
  rintro ⟨i,j,l,e⟩
  exact ⟨F.stays l e,i,l,j,e.right,l,e⟩

theorem collect_chart :
    ∃ g, ∀ w, Mem V w g ↔ ∃ i j t, Mem V i N ∧ Pos H i j t ∧ Index.Triple V w i j t := by
  let A : Set (U → U) := {id}
  let B := up A (id : U → U)
  let C := up B (id : U → U)
  let D := up C (id : U → U)
  let i := Term.snd A (id : U → U)
  let j := Term.snd B (id : U → U)
  let t := Term.snd C (id : U → U)
  let b := Term.snd D (id : U → U)
  have d := exists_mem (Term.const N) (exists_mem (Term.const H.height)
    (exists_mem (Term.const z) ((F.small ((i.fst id).fst id) (j.fst id) t).and
      (exists_mem (Term.const z)
       ((pair b (((i.fst id).fst id).fst id) ((j.fst id).fst id)).and
         (pair ((((ident.fst id).fst id).fst id).fst id) b (t.fst id)))))))
  obtain ⟨g,h⟩ := HeadClock.sliced H z d
  refine ⟨g,fun w => (h _).trans ?_⟩
  constructor
  · rintro ⟨_,i,_,j,_,t,_,⟨l,e⟩,b,_,p,r⟩
    exact ⟨i,j,t,l,e,b,p,r⟩
  rintro ⟨u,v,x,l,e,b,p,r⟩
  obtain ⟨b',m,f,w',y,t⟩ := F.coded l e
  obtain rfl := Val.Bounded.pair_unique H f p
  obtain rfl := Val.Bounded.pair_unique H t r
  exact ⟨y,u,l,v,e.right,x,F.stays l e,⟨l,e⟩,_,m,p,r⟩

theorem product (h : TimesSet H N c) : Index.Times V H.height N c := by
  have onum := PairLex.member_ord H.height_ord F.len
  obtain ⟨g,s⟩ := F.collect_chart
  have same (i j t) : Index.Row V g i j t ↔ Mem V i N ∧ Pos H i j t := by
    constructor
    · rintro ⟨w,l,k⟩
      obtain ⟨_,_,_,p,m,r⟩ := (s _).mp l
      obtain ⟨rfl,rfl,rfl⟩ := k.injective r
      exact ⟨p,m⟩
    rintro ⟨l,e⟩
    obtain ⟨b,_,p,w,_,r⟩ := F.coded l e
    exact ⟨w,(s _).mpr ⟨i,j,t,l,e,b,p,r⟩,b,p,r⟩
  refine ⟨H.height_ord,onum,h.ord onum,g,?_,?_,?_,?_⟩
  · intro w l
    obtain ⟨i,j,t,p,m,r⟩ := (s _).mp l
    exact ⟨i,j,t,⟨p,m.right⟩,(h _).mpr ⟨i,j,p,m⟩,r⟩
  · intro i j e
    obtain ⟨t,r⟩ := F.give_pos e.1 e.2
    exact ⟨_,(same _ _ _).mpr ⟨e.1,r⟩⟩
  · intro r m
    obtain ⟨i,j,l,e⟩ := (h r).mp m
    exact ⟨_,_,(same _ _ _).mpr ⟨l,e⟩⟩
  exact fun _ _ _ l _ _ _ m => ((same _ _ _).mp l).2.cmp ((same _ _ _).mp m).2

end Full
#print axioms Full.domain
#print axioms Full.product
end OmegaY.PTO.Gap.Thin.Bare.Reglue
