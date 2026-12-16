import GapNext.Requests

/-! An old limit cut closed under all four requests. Its entire shifted
history up to δ+q is available in the head. In particular the smaller
endpoint cannot leave the head even when q is externally ill-founded. -/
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


structure Hull (S L : Tower H P q) : Prop where
  head : S.root = H.carrier
  full : BaseOK H S.root
  small : BaseOK H L.root
  contains : Mem V q L.root
  duty : ∀ i, Performs H L.root (S.query i)

theorem choose_hull (M : Ground V) (h : Runs V M.height g M.carrier)
    (S : Tower M.toHeadData P q) (eq : S.root=M.carrier)
    (z0 : Mem V z M.carrier) :
    ∃ L : Tower M.toHeadData P q, Hull S L ∧ Mem V z L.root ∧ Mem V (L.L q) M.carrier := by
  let H := M.toHeadData
  have a := head_closed M h
  have w := (M.old _).mp M.shared
  obtain ⟨y,m,p⟩ := a.pair _ _ ((M.old _).mp ((M.ordinals _).mp S.offset).1) z0
  obtain ⟨x,t,b⟩ := a.pair _ _ w m
  obtain ⟨δ,B,_,δh,ωδ,lim,old,hit,tr,⟨f,run⟩,duty⟩ :=
    Skolem.closure M S.query_small (omega_below H) t
  obtain ⟨ωB,yB⟩ := below_pair tr hit b
  obtain ⟨qB,zB⟩ := below_pair tr yB p
  obtain ⟨c,l,sum⟩ := old_sum H δh S.offset
  obtain ⟨G,mG,A,mA,u⟩ := old_runs H M.vl l
  have inC : Levels.Through V c δ := by
    by_cases k : Mem V δ c
    · exact .inl k
    exact .inr (HeadClock.initial_eq H u.1 run.1.1 (sum_left H sum) k).symm
  obtain ⟨v,s,fin⟩ := run.2.2.2.2
  have row := (coherent H run u (.inr rfl) inC _ _ _).mp fin
  obtain ⟨L,e,j⟩ := make_tower H S.store (S.store.old _ mG) S.offset sum u row
  have full : BaseOK H S.root := by
    rw [eq]
    exact ⟨fun _ z => z,M.trans,w,a⟩
  have small : BaseOK H L.root := by
    rw [e]
    exact ⟨M.trans _ old,tr,ωB,Skolem.limit_closed H run ωδ lim⟩
  refine ⟨L,⟨eq,full,small,e.symm ▸ qB,?_⟩,e.symm ▸ zB,j.symm ▸ mA⟩
  rw [e]
  exact duty

namespace Hull
variable {S L : Tower H P q}
def Kept (S L : Tower H P q) (x : U) := ∃ z, Mem V z L.root ∧ S.Value z x

theorem kept_small (S L : Tower H P q) {x' : X → U} (p : Term Γ x') :
    Def V Γ (fun t => Kept S L (x' t)) :=
  exists_mem (.const L.root) (S.value_small (.snd _ id) (p.fst id))

variable (h : Hull S L)
include h

theorem within (m : Levels.Through V q i) : Mem V i L.root :=
  m.elim (fun l => h.small.trans _ h.contains _ l) (fun e => e.symm ▸ h.contains)

theorem get (m : Mem V x L.root) : Kept S L x := by
  obtain ⟨z,v,l⟩ := h.small.literal m
  have r := h.small.sub _ m
  rw [←h.head] at r
  exact ⟨z,v,(S.direct l (h.small.sub _ v) r q).1⟩

theorem old (a : Kept S L x) (m : Mem V x H.carrier) : Mem V x L.root := by
  obtain ⟨z,l,p⟩ := a
  obtain ⟨y,s,w⟩ := h.duty .old z l ⟨x,m,p⟩
  exact (p.unique w).symm ▸ s

theorem name (m : Levels.Through V q i) (u : Mem V x (S.L i)) (k : Kept S L x) :
    ∃ z, Mem V z L.root ∧ S.At i z x := by
  obtain ⟨z,l,p⟩ := k
  have large : Mem V q S.root := h.head.symm ▸ (h.small.sub _ h.contains)
  obtain ⟨r,_,d⟩ := S.coverage h.full large m x u
  have step : Performs H L.root (PairAsk H S.Rename) := h.duty .rename
  obtain ⟨y,s,t,_,w,v⟩ := step.pair h.small l (h.within m) ⟨r,d.1.1,x,p.2.1,p,d⟩
  obtain rfl := p.unique w
  exact ⟨y,s,v⟩

theorem distinguish (m : Kept S L x) (n : Kept S L y)
    (test : ∃ z, Mem V z x ∧ ¬Mem V z y) : ∃ z, Mem V z x ∧ ¬Mem V z y ∧ Kept S L z := by
  obtain ⟨z,l,p⟩ := m
  obtain ⟨w,v,b⟩ := n
  obtain ⟨u,a,e⟩ := test
  have high : Mem V q S.root := h.head.symm ▸ (h.small.sub _ h.contains)
  obtain ⟨r,_,t⟩ := S.named h.full high (S.trans (.inr rfl) x p.in_top u a)
  have step : Performs H L.root (PairAsk H S.Separate) := h.duty .difference
  obtain ⟨g,mg,x',_,y',_,k,_,d,f,j,s,o⟩ := step.pair h.small l v
    ⟨r,t.1,x,p.2.1,y,b.2.1,u,t.2.1,p,b,t,a,e⟩
  obtain rfl := p.unique d
  obtain rfl := b.unique f
  exact ⟨k,s,o,g,mg,j⟩

theorem list_names (m : Levels.Through V q i) (d : Mem V v (S.D i))
    (k : ∀ j x, Graph.Entry V v j x → Kept S L x) :
    ∃ r, Mem V r L.root ∧ Link H P (S.At i) r v := by
  obtain ⟨D,e⟩ := L.root_domain
  have f := ((S.test m).1.1 _).mp d
  obtain ⟨r,l,b⟩ := Link.choose_left H (S.at_bounded i) L.base_in e
    (fn_mono f (S.level m)) (by
      intro j x w
      obtain ⟨_,_,_,range⟩ := f
      exact h.name m (range _ _ w) (k _ _ w))
  exact ⟨r,h.small.tuple e l,b⟩

theorem witness (m : Levels.Through V q i) (f0 : Mem V f L.root)
    (d : Mem V v (S.D i)) (k : ∀ j x, Graph.Entry V v j x → Kept S L x)
    (p : Truth.SomeValue V (S.L i) (S.D i) (S.T i) f v) :
    ∃ y w, Mem V y (S.L i) ∧ Mem V w (S.D i) ∧ Val.Append V v y w ∧
      Graph.Entry V (S.T i) f w ∧ Kept S L y := by
  obtain ⟨r,l,b⟩ := h.list_names m d k
  obtain ⟨u,c,j⟩ := h.small.closed.pair f r f0 l
  obtain ⟨y,w,a,s,t,e⟩ := p
  have high : Mem V q S.root := h.head.symm ▸ (h.small.sub _ h.contains)
  obtain ⟨z,_,v0⟩ := S.coverage h.full high m _ a
  have fn := ((S.test m).1.1 _).mp d
  have ask : S.Witness i f r z :=
    ⟨m,v,d,b,y,a,v0,w,s,(Val.Bounded.grows_iff H fn y).mpr t,e⟩
  have step : Performs H L.root (PairAsk H S.Search) := h.duty .truth
  obtain ⟨z',mz,f',_,r',_,u',v'⟩ := step.pair h.small (h.within m) c
    ⟨z,v0.1.1,f,h.small.sub _ f0,r,h.small.sub _ l,j,ask⟩
  obtain ⟨rfl,rfl⟩ := j.injective u'
  obtain ⟨_,b',_,p,y',a',d',w',s',t',e'⟩ := v'
  obtain rfl := b.equal p (fun _ _ _ _ _ l r => l.1.unique r.1)
  exact ⟨y',w',a',s',(Val.Bounded.grows_iff H fn y').mp t',e',z',mz,d'.1⟩

end Hull
#print axioms choose_hull
#print axioms Hull.name
#print axioms Hull.distinguish
#print axioms Hull.witness
end GapStudy.GapNext

