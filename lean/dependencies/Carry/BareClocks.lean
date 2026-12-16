/-
Some proof steps adapted from BareGap/Plan in OneYTruth,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Modified for the new
local-to-global comparison and the open-cut model construction below.
-/
import Carry.BareSpace

/-! Within the factor ω² reserve ω, ω⋅2 and ω⋅3.
All choices use the model's own ordinal charts. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k o p q r s t u v w x y z : U}


open Endpoint
variable {n m : ℕ} {D : U}

theorem num_old (H : HeadData V) (h : Check.NatAt V n x) : Mem V x H.height :=
  H.height_ord.1 _ (omega_below H) _ (PacketTower.numeral H h)

theorem num_before (h : Check.NatAt V n x) (l : Mem V i x) :
    ∃ m<n, Check.NatAt V m i := by
  induction n generalizing x with
  | zero => exact (h _ l).elim
  | succ n ih =>
    obtain ⟨w,k,p⟩ := h
    rcases (p i).mp l with b|rfl
    · obtain ⟨t,l,f⟩ := ih k b
      exact ⟨t,by omega,f⟩
    exact ⟨n,by omega,k⟩

structure OpenCell (V : ℕ → U → U → Prop) (D d : U) : Prop where
  mem : Mem V d D
  ne : ∃ x, Mem V x d
  lim : Endpoint.Limit V d

theorem cells (H : HeadData V) (sq : Index.Times V H.omega H.omega D) :
    ∃ a b d, OpenCell V D a ∧ OpenCell V D b ∧ OpenCell V D d ∧ Mem V a b ∧ Mem V b d := by
  obtain ⟨C⟩ := PacketTower.chart sq
  obtain ⟨z,hz,_⟩ := Check.in_omega H 0
  obtain ⟨i,hi,_⟩ := Check.in_omega H 1
  obtain ⟨j,hj,_⟩ := Check.in_omega H 2
  obtain ⟨k,hk,_⟩ := Check.in_omega H 3
  have atPoint (i) (m : Mem V i H.omega) := C.total i z ⟨m,PacketTower.numeral H hz⟩
  obtain ⟨r,w⟩ := atPoint z (PacketTower.numeral H hz)
  have test (x v) (l : Mem V z x) (p : Index.Row V C.graph x z v) : OpenCell V D v := by
    have u := (C.clean.typed p).2
    refine ⟨u,⟨_,(C.cmp _ _ _ w _ _ _ p).2.mpr (.inl l)⟩,?_⟩
    intro y my
    obtain ⟨x',k',e⟩ := C.onto y (C.ord.1 _ u _ my)
    have h := ((C.cmp _ _ _ e _ _ _ p).2.mp my).resolve_right (fun b => hz _ b.2)
    have t := (C.clean.typed e).1
    obtain ⟨v',l',m'⟩ := omega_open H _ t.2
    obtain ⟨q,a⟩ := C.total x' v' ⟨t.1,m'⟩
    exact ⟨_,(C.cmp _ _ _ e _ _ _ a).2.mpr (.inr ⟨rfl,l'⟩),
      (C.cmp _ _ _ a _ _ _ p).2.mpr (.inl h)⟩
  obtain ⟨a,e⟩ := atPoint i (PacketTower.numeral H hi)
  obtain ⟨b,f⟩ := atPoint j (PacketTower.numeral H hj)
  obtain ⟨d,g⟩ := atPoint k (PacketTower.numeral H hk)
  exact ⟨a,b,d,test _ _ (HeadClock.num_mem H hz hi (by decide)) e,
    test _ _ (HeadClock.num_mem H hz hj (by decide)) f,
    test _ _ (HeadClock.num_mem H hz hk (by decide)) g,
    (C.cmp _ _ _ e _ _ _ f).2.mpr (.inl (HeadClock.num_mem H hi hj (by decide))),
    (C.cmp _ _ _ f _ _ _ g).2.mpr (.inl (HeadClock.num_mem H hj hk (by decide)))⟩

theorem map_limit (A : PacketTower.Chart V true D u y)
    (o : Head.Ord V D) (p : OpenCell V D d) (e : Index.Row V A.graph i d j) :
    Endpoint.Limit V j ∧ ∃ z, Mem V z j := by
  obtain ⟨w,l⟩ := p.ne
  have mi := (A.clean.typed e).1.1
  obtain ⟨b,h⟩ := A.total i w ⟨mi,o.1 _ p.mem _ l⟩
  refine ⟨?_,b,(A.cmp _ _ _ h _ _ _ e).2.mpr (.inr ⟨rfl,l⟩)⟩
  intro x m
  obtain ⟨r,k,v⟩ := A.onto _ (A.ord.1 _ (A.clean.typed e).2 _ m)
  rcases (A.cmp _ _ _ v _ _ _ e).2.mp m with f|⟨rfl,f⟩
  · exact ⟨b,(A.cmp _ _ _ v _ _ _ h).2.mpr (.inl f),
      (A.cmp _ _ _ h _ _ _ e).2.mpr (.inr ⟨rfl,l⟩)⟩
  obtain ⟨s,t,a⟩ := p.lim _ f
  obtain ⟨z,fr⟩ := A.total _ s ⟨mi,o.1 _ p.mem _ a⟩
  exact ⟨z,(A.cmp _ _ _ v _ _ _ fr).2.mpr
    (.inr ⟨rfl,t⟩),(A.cmp _ _ _ fr _ _ _ e).2.mpr (.inr ⟨rfl,a⟩)⟩

theorem floor_bound (H : HeadData V) (A : PacketTower.Chart V true D u y) (o : Head.Ord V D)
    (v : Head.Ord V u) (p : OpenCell V D d) (e : Index.Row V A.graph i d j) : Mem V i j := by
  obtain ⟨x,l⟩ := p.ne
  have mi := (A.clean.typed e).1.1
  have ox := o.1 _ p.mem _ l
  obtain ⟨b,h⟩ := A.total i x ⟨mi,ox⟩
  have oi := PairLex.member_ord v mi
  have ob := PairLex.member_ord A.ord (A.clean.typed h).2
  have sub : PacketTower.Below V i b := by
    apply emb H oi ob (fun r s => Index.Row V A.graph r x s)
      (PacketTower.row H A.graph (ident.fst id) (.const _) (Term.snd _ _))
    · intro r m
      obtain ⟨s,p⟩ := A.total _ _ ⟨v.1 _ mi _ m,ox⟩
      exact ⟨_,(A.cmp _ _ _ p _ _ _ h).2.mpr (.inl m),p⟩
    exact fun _ _ k _ _ _ f g => (A.cmp _ _ _ f _ _ _ g).2.mpr (.inl k)
  exact sub.down H ob oi.1 (PairLex.member_ord A.ord (A.clean.typed e).2)
    ((A.cmp _ _ _ h _ _ _ e).2.mpr (.inr ⟨rfl,l⟩))

#print axioms cells
#print axioms floor_bound
end OmegaY.PTO.Gap.Thin.Bare.Reglue
