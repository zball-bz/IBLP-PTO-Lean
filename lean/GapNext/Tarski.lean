import GapNext.Relation

/-! Truth on the retained part of a row. The only case requiring a
new name is the forward implication for an existential formula. Its
assignment may have nonstandard length. -/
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


namespace Hull
variable {S L : Tower H P q}
open Truth

def Read (S L : Tower H P q) (i f : U) :=
  ∀ v, Mem V v (S.D i) → ∀ w, Mem V w (L.D i) → Link H P (Rel S L i) v w →
    (Graph.Entry V (S.T i) f v ↔ Graph.Entry V (L.T i) f w)

theorem read_small (S L : Tower H P q) (i : U) : Def V {id} (Read S L i) := by
  refine all_in (.const (S.D i)) ?_
  intro Z Θ π a v e
  refine all_in (.const (L.D i)) ?_
  intro Y Δ ρ b w l
  let t := (a.trans b).term PacketTower.ident
  exact (link_small H P (R':=fun _ => Rel S L i)
    (fun _ _ _ _ x y => rel_bounded S L i x y) (b.term e) l).imp
      ((Def.entry (.const (S.T i)) t (b.term e)).iff (Def.entry (.const (L.T i)) t l))

theorem atom (ok : Iso S L i) (s : Link H P (Rel S L i) v w) (b : Bool) (p : U) :
    Atom V b p v ↔ Atom V b p w := by
  have both {x y u t} (l : Rel S L i x y) (r : Rel S L i u t) :
      (if b then Mem V x u else x=u) ↔ (if b then Mem V y t else y=t) := by
    cases b
    · exact (ok.pair l r).1
    exact (ok.pair l r).2
  constructor
  · rintro ⟨j,k,x,u,g,e,d,m⟩
    obtain ⟨y,l,a⟩ := s.left e
    obtain ⟨t,f,q⟩ := s.left d
    exact ⟨j,k,y,t,g,l,f,(both a q).mp m⟩
  rintro ⟨j,k,y,t,g,l,f,m⟩
  obtain ⟨x,e,a⟩ := s.right l
  obtain ⟨u,d,q⟩ := s.right f
  exact ⟨j,k,x,u,g,e,d,(both a q).mpr m⟩

variable (h : Hull S L)
include h

theorem exists_iff (m : Levels.Through V q i) (ok : Iso S L i)
    (fp : Mem V f L.root) (mv : Mem V v (S.D i)) (mw : Mem V w (L.D i))
    (s : Link H P (Rel S L i) v w) (u : Read S L i f) :
    SomeValue V (S.L i) (S.D i) (S.T i) f v ↔
      SomeValue V (L.L i) (L.D i) (L.T i) f w := by
  constructor
  · intro t
    have kept (j x) (l : Graph.Entry V v j x) : Kept S L x := by
      obtain ⟨_,_,p⟩ := s.left l
      exact p.kept
    obtain ⟨x,v',a,p,b,t,k⟩ := h.witness m fp mv kept t
    obtain ⟨y,r⟩ := h.from_left m ok.names a k
    obtain ⟨w',d,e⟩ := (L.test m).1.2.2 _ mw y (r.right m)
    exact ⟨y,w',r.right m,d,e,(u v' p w' d (s.add b e r.bound.1 r.bound.2 r)).mp t⟩
  rintro ⟨y,w',a,d,e,t⟩
  obtain ⟨x,r⟩ := h.from_right m ok.names a
  obtain ⟨v',p,b⟩ := (S.test m).1.2.2 _ mv x (r.left m)
  exact ⟨x,v',r.left m,p,b,(u v' p w' d (s.add b e r.bound.1 r.bound.2 r)).mpr t⟩

theorem eval_iff (m : Levels.Through V q i) (ok : Iso S L i)
    (fp : Mem V f L.root) (g : Parse.Good V b f)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Read S L i u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Read S L i u)
    (mv : Mem V v (S.D i)) (mw : Mem V w (L.D i))
    (s : Link H P (Rel S L i) v w) (n : U) :
    Truth.Eval V (S.L i) (S.D i) (S.T i) f v n ↔
      Truth.Eval V (L.L i) (L.D i) (L.T i) f w n := by
  refine exists_congr fun p => or_congr (and_congr Iff.rfl (atom ok s _ p))
    (or_congr (and_congr Iff.rfl (atom ok s _ p)) (or_congr ?_ (or_congr ?_ ?_)))
  · refine and_congr_right fun node => ?_
    have y : Parse.Child V b n p := g.args H node
    exact not_congr (four _ y.1 (node.down (i:=0) rfl) v mv w mw s)
  · refine and_congr_right fun node => ?_
    have y : Parse.Fork V b n p := g.args H node
    obtain ⟨j,k,d,l,r⟩ := y
    have left := six j l.1 (node.down (i:=2) (Parse.Descent.below (k:=0) d (.inl rfl) rfl)) v mv w mw s
    have right := six k r.1 (node.down (i:=2) (Parse.Descent.below (k:=0) d (.inr rfl) rfl)) v mv w mw s
    refine exists_congr fun j' => exists_congr fun k' => and_congr_right fun p' => ?_
    obtain ⟨rfl,rfl⟩ := d.injective p'
    exact and_congr left right
  refine and_congr_right fun node => ?_
  have y : Parse.Quant V b n p := g.args H node
  obtain ⟨_,_,a,_⟩ := y
  have path := node.down (i:=0) rfl
  exact h.exists_iff m ok (below_path h.small.trans fp path) mv mw s (four _ a path)

theorem climb (m : Levels.Through V q i) (ok : Iso S L i)
    (fp : Mem V f L.root) (g : Parse.Good V b f)
    (four : ∀ u, Mem V u b → Parse.Descent.Path V 4 f u → Read S L i u)
    (six : ∀ u, Mem V u b → Parse.Descent.Path V 6 f u → Read S L i u) :
    Read S L i f := by
  intro v mv w mw s
  have e := h.eval_iff m ok fp g four six mv mw s
  constructor
  · intro t
    obtain ⟨n,_,l,z⟩ := (S.test m).admits t
    exact ((L.test m).2.2 _ _ n ⟨mw,s.eq_domain l,z⟩).mpr
      ((e n).mp (((S.test m).2.2 _ _ n ⟨mv,l,z⟩).mp t))
  intro t
  obtain ⟨n,_,l,z⟩ := (L.test m).admits t
  exact ((S.test m).2.2 _ _ n ⟨mv,s.reverse.eq_domain l,z⟩).mpr
    ((e n).mpr (((L.test m).2.2 _ _ n ⟨mw,l,z⟩).mp t))

theorem tarski (m : Levels.Through V q i) (ok : Iso S L i) (p : Parse.Well V f n) :
    Read S L i f := by
  have fp := h.small.code p
  obtain ⟨_,b,l,good⟩ := p
  obtain ⟨bad,test⟩ := Window.cut_set H
    ((Def.mem PacketTower.ident (.const L.root)).and (read_small S L i).neg) b
  by_contra n
  apply Parse.Descent.no_descent H bad ⟨f,(test _).mpr ⟨l,fp,n⟩⟩
  intro g mg
  obtain ⟨mb,k,u⟩ := (test _).mp mg
  by_contra fail
  apply u
  refine h.climb m ok k (good _ mb) ?_ ?_
  · intro y j t
    by_contra r
    exact fail (.inl ⟨y,(test _).mpr ⟨j,below_path h.small.trans k t,r⟩,t⟩)
  intro y j t
  by_contra r
  exact fail (.inr ⟨y,(test _).mpr ⟨j,below_path h.small.trans k t,r⟩,t⟩)

end Hull
#print axioms Hull.exists_iff
#print axioms Hull.tarski
end GapStudy.GapNext

