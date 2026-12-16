/-
Adapted from OneYTruth/BareGap/Assignments.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WWords

/-! Transport parameter words and assignments in both directions by internal length induction. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed.Words
open Reduct Function OldSyntax NameCode BoundedDef HullTriangle NameEval
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    {endAt : Limit H} {M : Windowed.Model H endAt S P} {D : Copy C M.head}
    {i : Slot H k endAt} {n m d j : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {v w x y z : S.Obj} {Γ : Set (X → U)}

variable (D)
theorem from_value (r : NameRead S C) (st : S.stage = Prod.fst)
    (u : Val.FunctionTo P (M.level i) v) (l : Graph.OnDomain P v (slot D n)) :
    ∃ g, Rep D i n g v := by
  let Q := fun m => ∃ g, ListOf H i.val m g ∧ Covers D m g v
  suffices Q n from by
    obtain ⟨g,a,b⟩ := this
    exact ⟨g,a,l,b⟩
  apply prefixes H Q
  · apply exOld H
    intro Y Δ π b g t
    have e : Term Δ (fun y => (π y).val) := b _ (Set.mem_singleton _)
    exact (list_ambient (n:=π) (g:=g) (Input.const i.val) e t).and
      (covers_def D r (n:=π) (g:=g) e t (Coding.Computed.const C v))
  · exact ⟨_,ListOf.nil H i.val,fun j _ h => (empty H (pos H j) h).elim⟩
  rintro m lt ⟨g,a,c⟩
  obtain ⟨z,b,_⟩ := l.2 _ ((slot_lt D _ _).mp lt)
  obtain ⟨_,_,_,inA⟩ := u
  obtain ⟨s,t,rfl⟩ := to_name M st (inA _ _ b)
  obtain ⟨f,p,w⟩ := a.append t
  refine ⟨f,w,?_⟩
  intro j y _ read
  rcases (p.read _ _).mp read with e|⟨rfl,rfl⟩
  · exact c _ _ (a.index e) e
  exact b

theorem empty_value (i : Slot H k endAt) :
    ∃ v, Graph.OnDomain P v (slot D (zNum H)) ∧ Val.FunctionTo P (M.level i) v := by
  obtain ⟨_,_,_,_,b⟩ := M.cover_row i
  obtain ⟨v,m,emptyV⟩ := b.1.2.1
  refine ⟨v,⟨fun z t => (emptyV z t).elim,?_⟩,(b.1.1 _).mp m⟩
  intro z l
  obtain ⟨j,_,t⟩ := slot_member D l
  exact (empty H (pos H j) t).elim

theorem to_value (r : NameRead S C) (st : S.stage = Prod.fst) (a : ListOf H i.val n g) :
    ∃ v, Rep D i n g v := by
  let Q := fun m => ∃ v, Graph.OnDomain P v (slot D m) ∧ Val.FunctionTo P (M.level i) v ∧
    Covers D m g v
  suffices Q n from by
    obtain ⟨v,b,_,c⟩ := this
    exact ⟨v,a,b,c⟩
  apply prefixes H Q
  · apply NameEval.exValue (C:=C)
    intro Y Δ π b v t
    have e : Term Δ (fun y => (π y).val) := b _ (Set.mem_singleton _)
    exact (t.length (D.read (pos H ∘ π) e)).and
      (((Coding.Computed.const C (M.level i)).valid t).and
        (covers_def D r (n:=π) (g:=fun _ => g) e (Term.const _) t))
  · obtain ⟨v,b,u⟩ := empty_value D i
    exact ⟨v,b,u,fun j _ t => (empty H (pos H j) t).elim⟩
  rintro m lt ⟨v,l,u,c⟩
  obtain ⟨s,t,read⟩ := a.low _ lt
  obtain ⟨_,_,_,_,b⟩ := M.cover_row i
  obtain ⟨w,h,m',p,dom,_,succ,e,old⟩ := b.1.push M.head ((b.1.1 _).mpr u) l (name_lt (i:=i) M st t)
  obtain rfl := Check.ext M.head h (slot D (bump H m)) fun z =>
    (succ z).trans (slot_next D m z).symm
  refine ⟨w,dom,(b.1.1 _).mp m',?_⟩
  intro j y h q
  rcases (pos_bump H m (pos H j)).mp h with d|d
  · exact old _ _ (c j y d q)
  obtain rfl := pos_inj d
  obtain rfl := a.unique read q
  exact e

theorem legal_old (r : NameRead S C) (st : S.stage = Prod.fst) (l : Legal P (M.level i) x v) :
    ∃ n f g, send D f = x ∧ Well (part V) f (pos H (bump H n)) ∧ Rep D i n g v := by
  obtain ⟨u,h,b,w,s,t⟩ := l
  obtain ⟨j,a,d,images⟩ := u
  obtain rfl := Val.same_length M.head d w
  obtain ⟨n,rfl⟩ := slot_of_finite D a
  obtain rfl := Check.ext M.head b (slot D (bump H n)) fun z =>
    (s z).trans (slot_next D n z).symm
  obtain ⟨f,e,p⟩ := code_of_well D t
  obtain ⟨g,q⟩ := from_value D r st ⟨_,a,d,images⟩ d
  exact ⟨_,_,_,e,p,q⟩

theorem old_legal (st : S.stage = Prod.fst) (a : Rep D i n g v)
    (h : Well (part V) f (pos H (bump H n))) : Legal P (M.level i) (send D f) v :=
  ⟨a.value st,_,_,a.dom,slot_next D n,send_well D h⟩

#print axioms legal_old
#print axioms to_value

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed.Words

