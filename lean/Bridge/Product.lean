import Bridge.Window
import Carry.BareHeight

/-! A common piece of the two comparisons. Neither the enclosing unbounded
universe nor the domain of the words has to satisfy collection. -/
namespace GapStudy.Window
open OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.BoundedDef OmegaY.PTO.Gap.Thin.PacketTower
open OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {P : U → Prop} {a b c x y : U} {k : ℕ}

/-- An outer bound for the pairs. -/
def Containers (V : ℕ → U → U → Prop) :=
  ∀ a b, ∃ s, ∀ x y, Mem V x a → Mem V y b → ∃ z, Mem V z s ∧ Graph.Pair V z x y

def Products (V : ℕ → U → U → Prop) :=
  ∀ a b, ∃ p, ∀ z, Mem V z p ↔ ∃ x y, Mem V x a ∧ Mem V y b ∧ Graph.Pair V z x y

theorem cut_set (H : HeadData V) (p : Def V {id} P) (s : U) :
    ∃ w, ∀ z, Mem V z w ↔ Mem V z s ∧ P z := by
  obtain ⟨_,m,σ,h,t⟩ := p
  obtain ⟨q,n,f,env,e,r⟩ := Def.unary (V:=V) m σ h s
  obtain ⟨w,b⟩ := Canonical.separate H q n f env
  rw [e] at b
  exact ⟨w,fun z => (b _).trans (and_congr Iff.rfl ((r z).trans (t z)))⟩

theorem products (H : HeadData V) (bounds : Containers V) : Products V := by
  intro a b
  obtain ⟨s,f⟩ := bounds a b
  let r := fun z => ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V z x y
  have d : Def V {id} r := exists_mem (Term.const a) (exists_mem (Term.const b)
    (pair ((ident.fst id).fst id) ((Term.snd _ id).fst id) (Term.snd _ id)))
  obtain ⟨p,e⟩ := cut_set H d s
  refine ⟨p,fun z => (e z).trans ?_⟩
  constructor
  · rintro ⟨_,x,m,y,n,w⟩
    exact ⟨x,y,m,n,w⟩
  rintro ⟨x,y,m,n,w⟩
  obtain ⟨u,j,g⟩ := f x y m n
  have eq := ((HeadBackground.base H).pair_eq g).trans ((HeadBackground.base H).pair_eq w).symm
  exact ⟨eq ▸ j,x,m,y,n,w⟩

theorem graph (H : HeadData V) (h : Products V) (a b : U) {R : U → U → Prop}
    (d : HeadClock.Small₂ V R) :
    ∃ f, ∀ x y, Graph.Entry V f x y ↔ Mem V x a ∧ Mem V y b ∧ R x y := by
  obtain ⟨s,u⟩ := h a b
  let P := fun z => ∃ x, Mem V x a ∧ ∃ y, Mem V y b ∧ Graph.Pair V z x y ∧ R x y
  have p : Def V {id} P :=
    exists_mem (Term.const a) (exists_mem (Term.const b)
      ((pair ((ident.fst id).fst id) ((Term.snd _ id).fst id) (Term.snd _ id)).and
        (d ((Term.snd _ id).fst id) (Term.snd _ id))))
  obtain ⟨f,v⟩ := cut_set H p s
  refine ⟨f,fun x y => ?_⟩
  constructor
  · rintro ⟨z,m,l⟩
    obtain ⟨_,x',h,y',g,q,t⟩ := (v _).mp m
    obtain ⟨rfl,rfl⟩ := l.injective q
    exact ⟨h,g,t⟩
  rintro ⟨m,n,w⟩
  have q := (HeadBackground.base H).pair_spec x y
  exact ⟨_,(v _).mpr ⟨(u _).mpr ⟨x,y,m,n,q⟩,x,m,y,n,q,w⟩,q⟩

theorem book_closed (D : Book H c) (m : Mem V x c) (a : Mem V H.height x)
    (l : Endpoint.Limit V x) : Levels.History.Closed V (D.L x) :=
  ((D.space (.inl m) a l).room H).closed H

theorem book_at {g z : U} (H : HeadData V) (p : Levels.History.Runs V c g z)
    (q : ∃ v t, Levels.Row V g H.height H.carrier v t) :
    ∃ D : Book H c, D.g = g ∧ D.last = z := by
  obtain ⟨v,t,r⟩ := q
  obtain ⟨L,F⟩ := family H p
  exact ⟨⟨g,z,L,F,(F.unique r).symm,(p.2.2.2.1 _ _ _ _ r).1⟩,rfl,rfl⟩

theorem window_products (H : HeadData V) (h : Supply H k) : Products V := by
  apply products H
  intro a b
  obtain ⟨v,t⟩ := (HeadBackground.base H).double a b
  obtain ⟨c,g,z,f,p,q,w⟩ := h v
  obtain ⟨D,rfl,_⟩ := book_at H p q
  obtain ⟨u,e⟩ := word_exists H k
  obtain ⟨i,_,_,m,ma,l,b',r,s,t',j⟩ := w.1 _ e
  obtain rfl := D.F.unique t'
  have tr := D.F.trans H _ (.inl m)
  have ca := tr _ j _ ((t _).mpr (.inl rfl))
  have cb := tr _ j _ ((t _).mpr (.inr rfl))
  exact ⟨D.L i,fun x y u v => (book_closed D m ma l).pair _ _ (tr _ ca _ u) (tr _ cb _ v)⟩

/-- The exhausted open cut, independently of the new window axioms,
supplies the Cartesian product clause required by the height theory. -/
theorem segment_products [Nonempty U] (h : ∀ p ∈ segment k, Valid V (fun _ => True) p) :
    Products V := by
  obtain ⟨M,s⟩ := (loose_models k).mp (fun _ e => h _ (.inr e))
  let H := M.toHeadData
  obtain ⟨R,r,_⟩ := Check.in_omega H (k+1)
  let S : Chain V k := ⟨M,R,r,(one_instance M r).2.1.mp s⟩
  have cover := (Syntax.cover_valid H r).mp (h _ (.inl rfl))
  apply products H
  intro a b
  obtain ⟨v,t⟩ := (HeadBackground.base H).double a b
  obtain ⟨q,c,g,z,pos,run,w⟩ := cover v
  obtain ⟨D,e⟩ := makeBook H run (head_at M run (pos_cut pos r))
  have l : S.Level z := ⟨q,c,pos,D,e⟩
  obtain ⟨_,j,y⟩ := l.step
  obtain ⟨u,_,o⟩ := j.step
  have ma := l.trans _ w _ ((t _).mpr (.inl rfl))
  have mb := l.trans _ w _ ((t _).mpr (.inr rfl))
  exact ⟨u,fun _ _ m n => y.pair o (l.trans _ ma _ m) (l.trans _ mb _ n)⟩

#print axioms segment_products
#print axioms products
#print axioms graph
#print axioms window_products
end GapStudy.Window
