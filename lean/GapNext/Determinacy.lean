import GapNext.Evaluate

/-! Any disagreement at a name propagates to another disagreement
exactly five membership edges below it. The ambient set-foundation
axiom suffices even on externally ill-founded names. -/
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


namespace Tower
variable {S : Tower H P q}

theorem Value.unique (l : S.Value z x) (r : S.Value z y) : x=y := by
  have bad : Def V {id} (fun c =>
      ∃ v, Mem V v P ∧ ∃ w, Mem V w P ∧ S.Value c v ∧ S.Value c w ∧ v≠w) := by
    refine some_in (.const P) ?_
    intro Y Δ π a v t
    refine some_in (.const P) ?_
    intro Z Θ ρ b w e
    let d := (a.trans b).term PacketTower.ident
    exact (S.value_small d (b.term t)).and
      ((S.value_small d e).and (Def.eq (b.term t) e).neg)
  obtain ⟨b,test⟩ := Window.cut_set H bad H.carrier
  by_contra ne
  apply no_loop H (b:=b) 4 ⟨z,(test _).mpr ⟨l.1,x,l.2.1,y,r.2.1,l,r,ne⟩⟩
  intro c m
  obtain ⟨_,v,_,w,_,fv,fw,n⟩ := (test _).mp m
  obtain ⟨_,_,_,⟨a,_⟩|⟨i,_,f,_,u,_,d,_⟩⟩ := fv.open_graph
  · exact (n (fw.literal a).1.symm).elim
  obtain ⟨_,g,s,k⟩ := fv.application d
  obtain ⟨_,h,t,e⟩ := fw.application d
  by_contra none
  have eq : g=h := by
    apply k.equal e
    intro j r x y p l b'
    by_contra a
    exact none ⟨r,(test _).mpr ⟨l.1.1,x,l.1.2.1,y,b'.1.2.1,l.1,b'.1,a⟩,d.descends p⟩
  subst h
  exact n (description_unique H s.2.2 t.2.2)

theorem Good.join (a : S.Good e) (b : S.Good f) (m : Mem V e P) (n : Mem V f P) :
    ∃ g, Mem V g P ∧ S.Good g ∧ EdgeSub V e g ∧ EdgeSub V f g := by
  obtain ⟨g,d,h⟩ := S.store.join m n
  have l : EdgeSub V e g := fun _ _ k => (h _ _).mpr (.inl k)
  have r : EdgeSub V f g := fun _ _ k => (h _ _).mpr (.inr k)
  refine ⟨g,d,?_,l,r⟩
  intro z i x j w
  rcases (h _ _).mp w with w|w
  · exact (a z i x j w).mono l
  exact (b z i x j w).mono r

theorem Good.commit (a : S.Good e) (m : Mem V e P) (c : Mem V z H.carrier)
    (v : Mem V x P) (h : S.Action e z x) : S.Value z x := by
  obtain ⟨g,b,t⟩ := S.store.insert m (S.store.old _ c) v
  have l : EdgeSub V e g := fun _ _ k => (t _ _).mpr (.inl k)
  refine ⟨c,v,g,b,?_,(t _ _).mpr (.inr ⟨rfl,rfl⟩)⟩
  intro r mr y my u
  rcases (t _ _).mp u with p|⟨rfl,rfl⟩
  · exact (a r mr y my p).mono l
  exact h.mono l

theorem blank (S : Tower H P q) : ∃ e, Mem V e P ∧ S.Good e := by
  obtain ⟨e,m,p⟩ := S.store.empty
  exact ⟨e,m,fun _ _ _ _ ⟨_,l,_⟩ => (p _ l).elim⟩

theorem direct (S : Tower H P q) (h : Literal H z x) (c : Mem V z H.carrier)
    (a : Mem V x S.root) (i : U) : S.At i z x := by
  obtain ⟨e,m,v⟩ := S.blank
  exact ⟨v.commit m c (S.base_in _ a) (.inl ⟨h,a⟩),.inl ⟨x,h.down H.trans c,h⟩⟩

/-- An internal list of evaluations has a common finite certificate.
No set of a-stage histories is needed. -/
theorem combine (S : Tower H P q) (link : Link H P (S.At i) r v) :
    ∃ e, Mem V e P ∧ S.Good e ∧ Link H P (Kid H P i e) r v := by
  obtain ⟨n,p,h,k,l⟩ := link
  let Q := fun m => ∃ e, Mem V e P ∧ S.Good e ∧ ∀ j, Mem V j m → MatchAt V P (Kid H P i e) r v j
  have d : Def V {id} Q := by
    refine some_in (.const P) ?_
    intro Y Δ π a e c
    refine (S.good_small c).and (all_in (a.term PacketTower.ident) ?_)
    intro Z Θ ρ b j u
    exact match_small (kid_small H P (.const i) (b.term c)) (.const r) (.const v) u
  have total : Q n := by
    refine defined_step H d p ?_ ?_
    · intro z a
      obtain ⟨e,m,w⟩ := S.blank
      exact ⟨e,m,w,fun j t => (a j t).elim⟩
    rintro j t m u ⟨e,x,a,b⟩
    obtain ⟨z,s,y,g,r',v',⟨c,w,E,me,b',u'⟩,t'⟩ := l j m
    obtain ⟨f,mf,jf,lf,rf⟩ := a.join b' x me
    refine ⟨f,mf,jf,?_⟩
    intro o r0
    rcases (u o).mp r0 with d|rfl
    · obtain ⟨z,m,y,n,p,s,h⟩ := b o d
      exact ⟨z,m,y,n,p,s,Kid.mono lf h⟩
    exact ⟨z,s,y,g,r',v',c,w,t',rf _ _ u'⟩
  obtain ⟨e,m,a,b⟩ := total
  exact ⟨e,m,a,n,p,h,k,b⟩

theorem apply_node (S : Tower H P q) (ti : Mem V i q)
    (a : Token H z i f r) (c : Mem V z H.carrier)
    (desc : Description V (S.L i) (S.D i) (S.T i) f v x)
    (args : Link H P (S.At i) r v) : S.Value z x := by
  obtain ⟨e,m,h,l⟩ := S.combine args
  obtain ⟨j,jt,u⟩ := PacketTower.succ H S.ord ti
  have p := S.level jt _ (S.at_next u jt desc)
  obtain ⟨_,mf,mr⟩ := a.down H.trans c
  exact h.commit m c p (.inr ⟨i,ti,f,mf,r,mr,a,v,
    S.assignments (.inl ti) _ desc.1.1,⟨.inl ti,p,desc⟩,l⟩)

end Tower
#print axioms Tower.Value.unique
#print axioms Tower.combine
#print axioms Tower.apply_node
end GapStudy.GapNext

