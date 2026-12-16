import RealGap.Witness

/-! One bounded witness request for every internal existential clause
of the Tarski table on the old head, including nonstandard formulas. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open BoundedDef Levels.History Skolem
variable {B D T v w n : U}

theorem grows_def {X : Type} {Γ : Set (X → U)} {f x g : X → U} (H : HeadData V)
    (b : Term Γ f) (u : Term Γ x) (v : Term Γ g) :
    Def V Γ (fun i => Val.Bounded.Grows V H.omega H.carrier (f i) (x i) (g i)) := by
  let σ := fun z : ℕ => if z=8 then (fun _ : X => H.omega) else
    if z=9 then (fun _ => H.carrier) else if z=11 then f else if z=12 then x else g
  have s (z) : Term Γ (σ z) := by
    unfold σ
    split_ifs <;> first | assumption | exact Term.const _
  exact ⟨_,Val.Bounded.grows_small,σ,s,fun _ => Val.Bounded.grows_real⟩

def AskTruth (H : HeadData V) (d t z x : U) :=
  ∃ f, Mem V f H.carrier ∧ ∃ v, Mem V v d ∧ Graph.Pair V z f v ∧ ∃ w, Mem V w d ∧
    Val.Bounded.Grows V H.omega H.carrier v x w ∧ Graph.Entry V t f w

theorem ask_small (H : HeadData V) (d t : U) : HeadClock.Small₂ V (AskTruth H d t) := by
  intro X Γ z x a b
  let i := Term.snd Γ (id : U → U)
  let j := Term.snd (up Γ (id : U → U)) (id : U → U)
  let k := Term.snd (up (up Γ (id : U → U)) id) (id : U → U)
  exact exists_mem (Term.const H.carrier) (exists_mem (Term.const d)
    ((PacketTower.pair ((a.fst id).fst id) (i.fst id) j).and
    (exists_mem (Term.const d)
      ((grows_def H (j.fst id) (((b.fst id).fst id).fst id) k).and
        (Def.entry (Term.const t) ((i.fst id).fst id) k)))))

structure Match (H : HeadData V) (d t B D T : U) : Prop where
  big : Truth.RowTest V H.carrier d t
  small : Truth.RowTest V B D T
  sub : PacketTower.Below V B H.carrier
  tr : Head.Trans V B
  omega : Mem V H.omega B
  closed : Closed V B
  witnesses : ∀ z, Mem V z B → (∃ y, Mem V y H.carrier ∧ AskTruth H d t z y) →
    ∃ y, Mem V y B ∧ AskTruth H d t z y

namespace Match
variable (M : Match H d t B D T)
include M

theorem push (m : Mem V v D) : Mem V v d :=
  tuple_subset M.small.1 M.big.1 M.sub m

theorem reflect (fp : Mem V f B) (m : Mem V v D)
    (e : Truth.SomeValue V H.carrier d t f v) :
    ∃ x w, Mem V x B ∧ Mem V w D ∧ Val.Append V v x w ∧ Graph.Entry V t f w := by
  have u := M.push m
  have p := tuples_in H M.tr M.omega M.closed M.small.1 m
  obtain ⟨z,l,q⟩ := M.closed.pair _ _ fp p
  obtain ⟨x,w,s,b,h,y⟩ := e
  have fn := (M.big.1.1 _).mp u
  obtain ⟨x',s',f',_,v',_,q',w',_,h',y'⟩ := M.witnesses z l
    ⟨x,s,f,M.sub _ fp,v,u,q,w,b,(Val.Bounded.grows_iff H fn x).mpr h,y⟩
  obtain ⟨rfl,rfl⟩ := q.injective q'
  have a := (Val.Bounded.grows_iff H fn x').mp h'
  exact ⟨x',w',s',(M.small.1.1 _).mpr (append_to H ((M.small.1.1 _).mp m) s' a),a,y'⟩

theorem value_iff (fp : Mem V f B) (m : Mem V v D) (e : Truth.Agree V D t T f) :
    Truth.SomeValue V H.carrier d t f v ↔ Truth.SomeValue V B D T f v := by
  constructor
  · intro h
    obtain ⟨x,w,b,z,r,y⟩ := M.reflect fp m h
    exact ⟨x,w,b,z,r,(e _ z).mp y⟩
  rintro ⟨x,w,b,z,r,y⟩
  exact ⟨x,w,M.sub _ b,M.push z,r,(e _ z).mpr y⟩

end Match

theorem below_pair (r : Head.Trans V B) (m : Mem V z B) (q : Graph.Pair V z x y) :
    Mem V x B ∧ Mem V y B := by
  obtain ⟨s,l,h⟩ := q.coords.mpr (.inl (rfl : x=x))
  obtain ⟨v,u,d⟩ := q.coords.mpr (.inr (rfl : y=y))
  exact ⟨r _ (r _ m _ l) _ h,r _ (r _ m _ u) _ d⟩

theorem below_path (r : Head.Trans V B) (m : Mem V f B) {k : ℕ}
    (e : Parse.Descent.Path V k f x) : Mem V x B := by
  induction k generalizing f with
  | zero => exact (show f=x from e) ▸ m
  | succ _ ih =>
    obtain ⟨z,h,u⟩ := e
    exact ih (r _ m _ h) u

#print axioms ask_small
#print axioms Match.reflect
#print axioms Match.value_iff
end GapStudy.RealGap
