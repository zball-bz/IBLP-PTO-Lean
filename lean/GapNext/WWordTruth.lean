/-
Adapted from OneYTruth/BareGap/WordTruth.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WAssignments

/-! Truth on arbitrary internal codes and generation of the whole next level, strictly within the cut. -/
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

theorem Rep.atom (a : Rep D i n g v) (b : Bool) :
    Atom H g p (fun x y : Symbol H k =>
      if b then S.mem (S.name x) (S.name y) else S.name x = S.name y) ↔
      Truth.Atom P b (send D p) v := by
  constructor
  · rintro ⟨j,m,h,s,t,u,w,r⟩
    refine ⟨_,_,_,_,((passage D).pair _ _ _).mp h,a.entry u,a.entry w,?_⟩
    rwa [M.rows.member]
  rintro ⟨x,y,z,w,t,u,l,r⟩
  obtain ⟨j,rfl,jl⟩ := slot_member D (a.dom.domain u)
  obtain ⟨m,rfl,ml⟩ := slot_member D (a.dom.domain l)
  obtain ⟨s,_,q⟩ := a.low.low j jl
  obtain ⟨t',_,q'⟩ := a.low.low m ml
  obtain rfl := a.dom.single u (a.entry q)
  obtain rfl := a.dom.single l (a.entry q')
  rw [M.rows.member] at r
  exact ⟨_,_,((passage D).pair _ _ _).mpr t,_,_,q,q',r⟩

theorem Rep.bridge (a : Rep D i n g v) (st : S.stage = Prod.fst)
    {B : S.Obj → S.Obj → Prop}
    (h : ∀ m p q w, Child (part V) f p → Rep D i m q w →
      (Sat H i.val R m p q ↔ B (send D p) w)) :
    Clause H i.val n f g (fun x y => S.name x = S.name y)
      (fun x y => S.mem (S.name x) (S.name y)) (Sat H i.val R) ↔
      HeadClock.Eval P (M.level i) B (send D f) v (slot D n) := by
  let F := passage D
  have lift {p : Old V} {u : ℕ} (l : Node (part V) f (pos H n) u p) :
      Node P (send D f) (slot D n) u (send D p) := (F.node _ _ _ _).mp l
  have lower {t : S.Obj} {u : ℕ} (l : Node P (send D f) (slot D n) u t) :
      ∃ p, send D p = t ∧ Node (part V) f (pos H n) u p := by
    obtain ⟨p,e⟩ := (F.payload (f:=f) l).2
    exact ⟨_,e,(F.node _ _ _ _).mpr (e.symm ▸ l)⟩
  constructor
  · rintro ⟨p,s⟩
    refine ⟨send D p,?_⟩
    rcases s with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,x,y,t,u,w⟩|⟨l,s,b,q,t,u⟩
    · exact .inl ⟨lift l,(a.atom false).mp r⟩
    · exact .inr (.inl ⟨lift l,(a.atom true).mp r⟩)
    · exact .inr (.inr (.inl ⟨lift l,mt (h _ _ _ _ (child_neg l) a).mpr r⟩))
    · exact .inr (.inr (.inr (.inl ⟨lift l,_,_,(F.pair _ _ _).mp t,
        (h _ _ _ _ (child_left l t) a).mp u,(h _ _ _ _ (child_right l t) a).mp w⟩)))
    obtain ⟨_,w,t',e,c⟩ := a.append st b
    obtain rfl := t.unique t'
    exact .inr (.inr (.inr (.inr ⟨lift l,_,_,name_lt (i:=i) M st b,e,(h _ _ _ _ (child_ex l) c).mp u⟩)))
  rintro ⟨p,s⟩
  rcases s with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩|⟨l,x,y,t,u,w⟩|⟨l,z,w,b,t,u⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inl ⟨l',(a.atom false).mpr r⟩⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inr (.inl ⟨l',(a.atom true).mpr r⟩)⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    exact ⟨_,.inr (.inr (.inl ⟨l',mt (h _ _ _ _ (child_neg l') a).mp r⟩))⟩
  · obtain ⟨p,rfl,l'⟩ := lower l
    obtain ⟨⟨x',rfl⟩,⟨y',rfl⟩⟩ := F.coords (z:=p) t
    have t' := (F.pair p x' y').mpr t
    exact ⟨_,.inr (.inr (.inr (.inl ⟨l',_,_,t',
      (h _ _ _ _ (child_left l' t') a).mpr u,(h _ _ _ _ (child_right l' t') a).mpr w⟩)))⟩
  obtain ⟨p,rfl,l'⟩ := lower l
  obtain ⟨s,c,rfl⟩ := to_name M st b
  obtain ⟨q,d,_⟩ := a.low.append c
  exact ⟨_,.inr (.inr (.inr (.inr ⟨l',s,c,q,d,
    (h _ _ _ _ (child_ex l') (a.keeps st c d t)).mpr u⟩)))⟩

def Lift (D : Copy C M.head) (i : Slot H k endAt)
    (R : Num V → Num V → Old V → Old V → Prop) (x v : S.Obj) :=
  ∃ n f g, send D f = x ∧ Rep D i n g v ∧ Sat H i.val R n f g

theorem Rep.lift (a : Rep D i n g v) (h : Sat H i.val R n f g) :
    Lift D i R (send D f) v := ⟨n,f,g,rfl,a,h⟩

theorem Rep.unpack (a : Rep D i n g v) (l : Lift D i R (send D f) v) :
    ∃ q, Rep D i n q v ∧ Sat H i.val R n f q := by
  obtain ⟨m,u,q,e,p,h⟩ := l
  obtain rfl := send_inj D e
  obtain rfl := a.length p
  exact ⟨q,p,h⟩

variable (D)

theorem binary (h : NameRead S C) (r : SatRead H i.val R) : C.Binary (Lift D i R) := by
  intro X Γ u v a b
  apply exNumber H
  intro Y Δ π t n l
  apply exOld H
  intro Z Θ ρ e f d
  apply exOld H
  intro W Ω τ q g w
  have m := t.trans (e.trans q)
  have x := q.term (e.term l)
  exact ((D.read (f ∘ τ) (q.term d)).eq (a.comp _ m)).and
    ((rep_def D h i (n:=n ∘ ρ ∘ τ) (g:=g) x w (b.comp _ m)).and
      (r (n ∘ ρ ∘ τ) (f ∘ τ) g x (q.term d) w))

def Disagree (D : Copy C M.head) (i : Slot H k endAt)
    (R : Num V → Num V → Old V → Old V → Prop) (d : Num V) :=
  ∃ n f g v, Depth H n f d ∧ Rep D i n g v ∧ Lift D i R (send D f) v ∧ ¬Sat H i.val R n f g

theorem depth_def {n d : X → Num V} {f : X → Old V}
    (a : Term Γ (fun x => (n x).val)) (c : Term Γ (fun x => (f x).val))
    (b : Term Γ (fun x => (d x).val)) : Def V Γ (fun x => Depth H (n x) (f x) (d x)) := by
  let Y := fun B => OldDef.Number B × OldDef.Obj B × OldDef.Number B
  let Δ := scope (X:=Y) ⟨U,V,H⟩ Γ (fun x => (n x,f x,d x))
  exact applyAt (Form.depth (X:=Y) (Γ:=Δ) (a:=fun _ z => z.1)
    (f:=fun _ z => z.2.1) (d:=fun _ z => z.2.2) a c b)

theorem disagree_def (h : NameRead S C) (r : SatRead H i.val R) :
    Def V {fun d : Num V => d.val} (Disagree D i R) := by
  apply exNumber H
  intro Y Δ π t n l
  apply exOld H
  intro Z Θ ρ e f c
  apply exOld H
  intro W Ω τ q g w
  apply NameEval.exValue (C:=C)
  intro A Λ σ m v b
  have x := m.term (q.term (e.term l))
  have z := m.term (q.term c)
  apply Def.and (depth_def (n:=n ∘ ρ ∘ τ ∘ σ) (f:=f ∘ τ ∘ σ) (d:=π ∘ ρ ∘ τ ∘ σ)
    x z ((t.trans (e.trans (q.trans m))) _ (Set.mem_singleton _)))
  apply Def.and (rep_def D h i (n:=n ∘ ρ ∘ τ ∘ σ) (g:=g ∘ σ) x (m.term w) b)
  exact (binary (i:=i) D h r (D.read (f ∘ τ ∘ σ) z) b).and
    (r (n ∘ ρ ∘ τ ∘ σ) (f ∘ τ ∘ σ) (g ∘ σ) x z (m.term w)).neg

theorem consistent (h : NameRead S C) (r : SatRead H i.val R)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R) (d : Num V) : ¬Disagree D i R d := by
  intro no
  obtain ⟨d,⟨n,f,g,v,depth,a,l,neg⟩,min⟩ :=
    choose_min H (BoundedDef.numbers H) (disagree_def (i:=i) D h r) ⟨d,no⟩
  have ih (m p q w) (ch : Child (part V) f p) (rep : Rep D i m q w) :
      Sat H i.val R m p q ↔ Lift D i R (send D p) w := by
    refine ⟨rep.lift,fun t => ?_⟩
    obtain ⟨z,_,u⟩ := rep.unpack t
    obtain ⟨e,b⟩ := depth_exists H (Computes.admits c u).1
    exact Classical.byContradiction fun fail =>
      min e (depth.earlier ch b) ⟨_,_,_,_,b,rep,t,fail⟩
  obtain ⟨q,b,p⟩ := a.unpack l
  apply neg
  apply (Computes.eval c depth.1 a.low).mpr
  exact (a.bridge st ih).mpr ((b.bridge st ih).mp ((Computes.eval c depth.1 b.low).mp p))

variable {D}

theorem Rep.truth (a : Rep D i n g v) (h : NameRead S C) (r : SatRead H i.val R)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R) :
    Sat H i.val R n f g ↔ Lift D i R (send D f) v := by
  refine ⟨a.lift,fun l => ?_⟩
  obtain ⟨q,_,u⟩ := a.unpack l
  obtain ⟨d,t⟩ := depth_exists H (Computes.admits c u).1
  exact Classical.byContradiction fun no =>
    consistent (i:=i) D h r st c d ⟨_,_,_,_,t,a,l,no⟩

theorem Rep.select (a : Rep D i n g v) (h : NameRead S C) (r : SatRead H i.val R)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R) (l : s.1 < i.val) :
    Select P (Lift D i R) (send D f) v (S.name s) ↔
      ∃ q, Push H g n s q ∧ Sat H i.val R (bump H n) f q := by
  obtain ⟨q,w,q',e,b⟩ := a.append st l
  constructor
  · rintro ⟨y,t,m⟩
    obtain rfl := e.unique M.head t
    exact ⟨_,q',(b.truth h r st c).mpr m⟩
  rintro ⟨z,t,m⟩
  obtain rfl := q'.unique t
  exact ⟨_,e,b.lift m⟩

theorem correct (D : Copy C M.head) (h : NameRead S C) (r : SatRead H i.val R)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R) :
    Correct P (M.level i) (Lift D i R) := by
  intro x v z w l u
  obtain ⟨m,a,d,images⟩ := u
  obtain rfl := Val.same_length M.head l d
  obtain ⟨n,rfl⟩ := slot_of_finite D a
  obtain ⟨f,rfl,t⟩ := code_of_well D w
  obtain ⟨g,b⟩ := from_value D h st ⟨_,a,l,images⟩ l
  refine (b.truth h r st c).symm.trans ((Computes.eval c t b.low).trans ?_)
  exact b.bridge st (fun _ _ _ _ _ y => y.truth h r st c)


variable (D)
theorem no_select (r : SatRead H i.val R) (h : NameRead S C)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R) :
    ∃ x v, Legal P (M.level i) x v ∧
      ∀ s : Symbol H k, s.1 < i.val → ¬Select P (Lift D i R) x v (S.name s) := by
  obtain ⟨f,p,w,l,t⟩ := diagonal H
  obtain ⟨v,a⟩ := to_value (i:=i) D h st (ListOf.nil H i.val)
  refine ⟨_,_,old_legal D st a w,?_⟩
  intro s y z
  obtain ⟨q,u,b⟩ := (a.select h r st c y).mp z
  have e := (u.read _ _).mpr (.inr ⟨rfl,rfl⟩)
  have bad := (Computes.member c w (u.keeps a.low y) l t e e).mp b
  exact Canonical.irreflexive M.head (S.name s) (M.rows.member.symm ▸ bad)

theorem represent (r : SatRead H i.val R) (h : NameRead S C)
    (st : S.stage = Prod.fst) (c : Realizes S i.val R)
    (child : ∀ x y, S.child y (i.val,x) ↔ LateChild H i.val R x y)
    (e : Graph.Pair (part V) a f g) (l : Rep D i n g v)
    (w : Well (part V) f (pos H (bump H n))) :
    HeadClock.Model.Describes S P i.val (Lift D i R) (send D f) v (i.val,a) := by
  intro y
  rw [child,LateChild,st]
  apply and_congr_right
  intro lt
  rw [l.select h r st c lt]
  constructor
  · rintro ⟨m,x,u,p,s,_,t⟩
    obtain ⟨rfl,rfl⟩ := e.injective p
    obtain rfl := l.low.length s
    exact t
  exact fun t => ⟨n,f,g,e,l.low,w,t⟩

theorem generation (st : S.stage = Prod.fst)
    (h : NameRead S C) (r : SatRead H i.val R) (c : Realizes S i.val R)
    (child : ∀ x y, S.child y (i.val,x) ↔ LateChild H i.val R x y) :
    M.Generation i (Lift D i R) := by
  refine ⟨correct (i:=i) D h r st c,?_,?_⟩
  · rintro ⟨b,x⟩ e
    rw [st] at e
    change b = i.val at e
    subst b
    by_cases existsCode : ∃ n f g, Graph.Pair (part V) x f g ∧ ListOf H i.val n g ∧
        Well (part V) f (pos H (bump H n))
    · obtain ⟨n,f,g,d,l,w⟩ := existsCode
      obtain ⟨v,t⟩ := to_value (i:=i) D h st l
      exact ⟨_,_,old_legal D st t w,represent D r h st c child d t w⟩
    obtain ⟨f,v,l,t⟩ := no_select (i:=i) D r h st c
    refine ⟨f,v,l,fun y => ?_⟩
    rw [child,st]
    exact iff_of_false (fun ⟨_,n,a,g,p,q,w,_⟩ => existsCode ⟨n,a,g,p,q,w⟩) (fun ⟨b,z⟩ => t y b z)
  intro x v l
  obtain ⟨n,f,g,rfl,w,t⟩ := legal_old D h st l
  exact ⟨_,by rw [st],represent D r h st c child (pair_spec H f g) t w⟩

include D in
theorem certificate (st : S.stage = Prod.fst)
    (h : NameRead S C) (r : SatRead H i.val R) (c : Realizes S i.val R)
    (child : ∀ x y, S.child y (i.val,x) ↔ LateChild H i.val R x y) :
    ∃ B, M.Generation i B ∧ C.Binary B :=
  ⟨_,generation (i:=i) D st h r c child,binary (i:=i) D h r⟩

#print axioms certificate

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed.Words

