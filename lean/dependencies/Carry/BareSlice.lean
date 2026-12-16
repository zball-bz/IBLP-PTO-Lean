/-
Some proof steps adapted from BareGap/Plan in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareClocks

/-! Coordinates inside one block. The three reserved levels for any
digit precede the first reserved level for the next digit. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint
variable {n m : ℕ}

namespace Sheet
variable (S : Plan H n q c)

def Time (d x w : U) :=
  ∃ j, Mem V j S.y ∧ Index.Row V S.tail.graph x d j ∧ Index.Row V S.full.graph S.R j w

theorem time_def (d : U) {x f : X → U} (a : Term Γ x) (b : Term Γ f) :
    Def V Γ (fun w => Time S d (x w) (f w)) :=
  exists_mem (Term.const S.y) ((PacketTower.row H S.tail.graph (a.fst id)
    (Term.const _) (Term.snd _ _)).and
      (PacketTower.row H S.full.graph (Term.const _) (Term.snd _ _) (b.fst id)))

theorem locate (l : Levels.Through V q x) (a : OpenCell V S.D d) :
    ∃ p, Time S d x p := by
  obtain ⟨j,r⟩ := S.tail.total x d ⟨(S.pred _).mpr l,a.mem⟩
  have m := (S.tail.clean.typed r).2
  have p := H.height_ord.2 _ S.cap _ S.low _ m
  obtain ⟨i,b⟩ := S.full.total S.R j ⟨H.height_ord.1 _ S.cap _ p,.inr ⟨rfl,p⟩⟩
  exact ⟨i,j,m,r,b⟩

theorem compare (p : Time S a x i) (r : Time S b y j)
    (l : Index.Before V x a y b) : Mem V i j := by
  obtain ⟨_,_,f,g⟩ := p
  obtain ⟨_,_,m,t⟩ := r
  exact (S.full.cmp _ _ _ g _ _ _ t).2.mpr (.inr ⟨rfl,(S.tail.cmp _ _ _ f _ _ _ m).2.mpr l⟩)

theorem target (a : OpenCell V S.D d) (e : Time S d x p) : Book.Stop H c p := by
  obtain ⟨_,_,f,g⟩ := e
  obtain ⟨l,_,z⟩ := map_limit S.tail S.size.1 a f
  obtain ⟨u,h,_⟩ := Check.in_omega H 0
  exact ⟨S.full.limit g S.cap z l,S.full.whole (HeadClock.num_mem H h S.number (by omega))
    g S.cap z,(S.full.typed g).2⟩

theorem prev (a : OpenCell V S.D d) (e : Time S d x p) (l : m<n)
    (s : Clock V H.height H.omega (m+1) w z) : Mem V z p := by
  obtain ⟨_,_,f,g⟩ := e
  obtain ⟨_,_,h⟩ := map_limit S.tail S.size.1 a f
  obtain ⟨T⟩ := plan s
  have o := PairLex.member_ord H.height_ord (num_old H S.number)
  exact S.full.prev T.full o (HeadClock.num_mem H T.number S.number (by omega)) g S.cap h

theorem address (a : OpenCell V S.D d) (e : Time S d x p) :
    ∃ t, Index.Row V S.full.graph S.R x t ∧ Mem V t p := by
  obtain ⟨j,m,f,g⟩ := e
  have l := floor_bound H S.tail S.size.1 S.size.2.1 a f
  have r := H.height_ord.2 _ S.cap _ S.low _ m
  have t := H.height_ord.2 _ S.cap _ r _ l
  obtain ⟨u,w⟩ := S.full.total S.R x ⟨H.height_ord.1 _ S.cap _ t,.inr ⟨rfl,t⟩⟩
  exact ⟨_,w,(S.full.cmp _ _ _ w _ _ _ g).2.mpr (.inr ⟨rfl,l⟩)⟩

theorem height (g : Index.Row V S.full.graph S.R x t) :
    Levels.Through V t H.height := by
  obtain ⟨i,h,_⟩ := Check.in_omega H 0
  have l := HeadClock.num_mem H h S.number (by omega)
  have ot := PairLex.member_ord S.full.ord (S.full.typed g).2
  have sub : PacketTower.Below V H.height t := by
    apply emb H H.height_ord ot (Index.Row V S.full.graph i)
      (PacketTower.row H S.full.graph (Term.const i) (ident.fst id) (Term.snd _ _))
    · intro j m
      obtain ⟨r,f⟩ := S.full.total i j ⟨m,.inl l⟩
      exact ⟨r,(S.full.cmp _ _ _ f _ _ _ g).2.mpr (.inl l),f⟩
    exact fun _ _ m _ _ _ h k => (S.full.cmp _ _ _ h _ _ _ k).2.mpr (.inr ⟨rfl,m⟩)
  by_cases m : Mem V H.height t
  · exact .inl m
  exact .inr (HeadClock.initial_eq H ot H.height_ord.1 sub m).symm

theorem read (g : Index.Row V S.full.graph S.R x t) : Pos H S.R x t :=
  pos_of_row S.full (num_old H S.number) S.cap g

end Sheet
#print axioms Sheet.address
#print axioms Sheet.height
end OmegaY.PTO.Gap.Thin.Bare.Reglue
