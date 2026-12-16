import GapNext.Definition

/-! A literal is (x,∅), and an application is (r,(j,f)) with r
an internally finite list of names for parameters of f over the layer j.
The structurally smaller input names must be available before j. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


variable {z' i' j' f' r' x' : X → U}

def Literal (H : HeadData V) (z x : U) :=
  ∃ t, Mem V t H.carrier ∧ Index.Zero V t ∧ Graph.Pair V z x t

def Token (H : HeadData V) (z i f r : U) :=
  ∃ t, Mem V t H.carrier ∧ Graph.Pair V z r t ∧ Graph.Pair V t i f

def Early (H : HeadData V) (z j : U) :=
  (∃ x, Mem V x H.carrier ∧ Literal H z x) ∨
  ∃ i, Mem V i j ∧ ∃ f, Mem V f H.carrier ∧ ∃ r, Mem V r H.carrier ∧ Token H z i f r

theorem literal_small (H : HeadData V) (z : Term Γ z') (x : Term Γ x') :
    Def V Γ (fun u => Literal H (z' u) (x' u)) :=
  exists_mem (.const H.carrier) ((zero_small (Term.snd _ id)).and
    (pair (z.fst id) (x.fst id) (Term.snd _ id)))

theorem token_small (H : HeadData V) (z : Term Γ z') (i : Term Γ i')
    (f : Term Γ f') (r : Term Γ r') :
    Def V Γ (fun u => Token H (z' u) (i' u) (f' u) (r' u)) :=
  exists_mem (.const H.carrier) ((pair (z.fst id) (r.fst id) (Term.snd _ id)).and
    (pair (Term.snd _ id) (i.fst id) (f.fst id)))

theorem early_small (H : HeadData V) (z : Term Γ z') (j : Term Γ j') :
    Def V Γ (fun u => Early H (z' u) (j' u)) := by
  refine (exists_mem (.const H.carrier) (literal_small H (z.fst id) (Term.snd _ id))).or ?_
  refine some_in j ?_
  intro Y Δ π l i a
  exact exists_mem (.const H.carrier) (exists_mem (.const H.carrier)
    (token_small H (((l.term z).fst id).fst id) ((a.fst id).fst id)
      ((Term.snd _ id).fst id) (Term.snd _ id)))

theorem Literal.unique (l : Literal H z x) (r : Literal H z y) : x=y := by
  obtain ⟨_,_,_,s⟩ := l
  obtain ⟨_,_,_,t⟩ := r
  exact (s.injective t).1

theorem Literal.not_token (l : Literal H z x) (r : Token H z j f p) : False := by
  obtain ⟨_,_,e,s⟩ := l
  obtain ⟨_,_,t,w⟩ := r
  obtain ⟨_,rfl⟩ := s.injective t
  obtain ⟨a,b,_⟩ := w.coords.mpr (.inl (rfl : j=j))
  exact e a b

theorem Literal.down (l : Literal H z x) (tr : Head.Trans V B) (m : Mem V z B) :
    Mem V x B := by
  obtain ⟨_,_,_,e⟩ := l
  exact (below_pair tr m e).1

theorem Token.unique (l : Token H z i f r) (u : Token H z j g s) : i=j ∧ f=g ∧ r=s := by
  obtain ⟨_,_,p,k⟩ := l
  obtain ⟨_,_,v,h⟩ := u
  obtain ⟨d,rfl⟩ := p.injective v
  exact ⟨(k.injective h).1,(k.injective h).2,d⟩

theorem Token.down (l : Token H z i f r) (tr : Head.Trans V B) (m : Mem V z B) :
    Mem V i B ∧ Mem V f B ∧ Mem V r B := by
  obtain ⟨_,_,p,h⟩ := l
  obtain ⟨x,y⟩ := below_pair tr m p
  exact ⟨(below_pair tr y h).1,(below_pair tr y h).2,x⟩

theorem Token.early (e : Token H z i f r) (m : Mem V z H.carrier) :
    Early H z j ↔ Mem V i j := by
  constructor
  · rintro (⟨_,_,h⟩|⟨u,l,_,_,_,_,h⟩)
    · exact (h.not_token e).elim
    exact (h.unique e).1 ▸ l
  intro h
  obtain ⟨_,a,b⟩ := e.down H.trans m
  exact .inr ⟨i,h,f,a,r,b,e⟩

theorem Token.descends (s : Token H z i f r) (p : Graph.Entry V r j x) :
    Parse.Descent.Path V 5 z x := by
  obtain ⟨_,_,e,_⟩ := s
  obtain ⟨a,m,t⟩ := p
  exact Parse.Descent.below (k:=3) e (.inl rfl) ⟨a,m,Parse.Descent.below (k:=0) t (.inr rfl) rfl⟩

theorem entry_in (w : Head.Trans V B) (m : Mem V r B) (p : Graph.Entry V r i z) :
    Mem V z B := by
  obtain ⟨_,l,e⟩ := p
  exact (below_pair w (w _ m _ l) e).2

theorem literal_in (H : HeadData V) (cl : Closed V B) (tr : Head.Trans V B)
    (w : Mem V H.omega B) (sub : PacketTower.Below V B H.carrier) (m : Mem V x B) :
    ∃ z, Mem V z B ∧ Literal H z x := by
  obtain ⟨t,h,e⟩ := PacketTower.zero H
  have s := tr _ w _ h
  obtain ⟨z,p,b⟩ := cl.pair _ _ m s
  exact ⟨z,p,t,sub _ s,e,b⟩

theorem token_in (H : HeadData V) (cl : Closed V B) (sub : PacketTower.Below V B H.carrier)
    (a : Mem V i B) (b : Mem V f B) (c : Mem V r B) :
    ∃ z, Mem V z B ∧ Token H z i f r := by
  obtain ⟨t,l,e⟩ := cl.pair _ _ a b
  obtain ⟨z,m,p⟩ := cl.pair _ _ c l
  exact ⟨z,m,t,sub _ l,p,e⟩

theorem no_loop (H : HeadData V) (k : ℕ) (h : ∃ x, Mem V x b)
    (step : ∀ x, Mem V x b → Parse.Descent.landing V b (k+1) x) : False := by
  obtain ⟨t,l,u⟩ := Parse.Descent.intermediates H b b k
  obtain ⟨v,d⟩ := Parse.Descent.join_obj (H.base _ .union) (H.base _ .pair) t b
  obtain ⟨x,m⟩ := h
  obtain ⟨y,p,s⟩ := regular H v ⟨x,(d x).mpr (.inr m)⟩
  have e : ∃ z, Mem V z y ∧ (Mem V z t ∨ Mem V z b) :=
    ((d y).mp p).elim (u y) (fun a => l y a (step y a))
  obtain ⟨z,a,r⟩ := e
  exact s z a ((d z).mpr r)

#print axioms Token.descends
#print axioms no_loop
end GapStudy.GapNext

