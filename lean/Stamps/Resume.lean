import Stamps.Trial

namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive Supplies
variable {C : Scale} {T : Lineage} {m : ℕ} {D : Atlas C T m}
  {u w : C.G.W} (h : D.Operations) (q : Presented)

include h

theorem Operations.call_return {s : ℕ} {p : Body} {a : T.Env (D.key u)} {b : T.Env (D.key w)}
    (l : D.stored u w) (e : p.depth ≤ m)
    (r : D.packet (u:=u) (w:=w) (.command s p a) (.command s p b)) :
    (D.store q).Return (u:=u) (w:=w) (.command s p a) (.command s p b) := by
  obtain ⟨_,_,_,f,r,rfl⟩ := r
  obtain ⟨v,k,d,j,g,c,x⟩ := h.call e l f r
  refine ⟨v,k,d,j,?_⟩
  intro P Q t y
  change D.rights.trial Q s p ((D.send k).env a)
  rw [Change.env_eq _ x,Change.env_comp]
  exact c.trial h t _ _ le_rfl _ y

theorem Operations.member_return {k j : ℕ} {p r : Body}
    {X : T.Real (D.key u)} {Y : T.Real (D.key w)} {a : T.Env (D.key u)} {b : T.Env (D.key w)}
    (l : D.stored u w) (v : r.depth ≤ m) (e : D.useN (w:=w) j r Y b)
    (pkt : D.packet (u:=u) (w:=w) (.nums k p X a) (.member (b.n 0) Y)) :
    (D.store q).Return (u:=u) (w:=w) (.nums k p X a) (.nums j r Y b) := by
  obtain ⟨o,p0,y,p1,d,c,f,lc,lf,rfl,rfl,rfl⟩ := pkt
  obtain ⟨z,p2,d2,born,t,lt,n,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := built born
  obtain ⟨u',g,sz,sm,h',a,j'⟩ := h.main l p0 p1 c f t lc lf lt
  refine ⟨u',g,sz,sm,?_⟩
  intro P Q m z
  change D.rights.trial Q k p ((D.send g).env ((c.env d).number n))
  have eq := Change.env_eq _ j' d
  simp only [Change.env_comp] at eq
  rw [Change.number,eq,←Change.number]
  exact a.trial h m _ _ v _ z

theorem Operations.element_return {k j : ℕ} {p r : Body}
    {X : T.Fam (D.key u)} {Y : T.Fam (D.key w)} {a : T.Env (D.key u)} {b : T.Env (D.key w)}
    (l : D.stored u w) (v : r.depth ≤ m) (e : D.useR (w:=w) j r Y b)
    (pkt : D.packet (u:=u) (w:=w) (.sets k p X a) (.element (b.r 0) Y)) :
    (D.store q).Return (u:=u) (w:=w) (.sets k p X a) (.sets j r Y b) := by
  obtain ⟨o,p0,y,p1,d,c,f,z,lc,lf,rfl,rfl,rfl,rp⟩ := pkt
  obtain ⟨z',p2,d2,born,t,lt,x,rfl⟩ := e
  obtain ⟨rfl,rfl,rfl,rfl⟩ := built born
  change x = _ at rp
  rw [← Change.name_eq _ (D.local_id p1 lt) (f.name z)] at rp
  subst x
  obtain ⟨u',g,sz,sm,h',a,j'⟩ := h.main l p0 p1 c f t lc lf lt
  refine ⟨u',g,sz,sm,?_⟩
  intro P Q m v'
  change D.rights.trial Q k p ((D.send g).env ((c.env d).real (c.name z)))
  have e1 := Change.env_eq _ j' d
  have e2 := Change.name_eq _ j' z
  simp only [Change.env_comp,Change.name_comp] at e1 e2
  rw [Change.real,e1,e2,←Change.real]
  exact a.trial h m _ _ v _ v'

theorem Operations.gate_return {p : Gate} {x : T.Mask (D.key u)} {y : T.Mask (D.key w)}
    {a : T.Env (D.key u)} {b : T.Env (D.key w)} (l : D.stored u w)
    (r : D.packet (u:=u) (w:=w) (.gate p x a) (.gate p y b)) :
    (D.store q).Return (u:=u) (w:=w) (.gate p x a) (.gate p y b) := by
  obtain ⟨_,o,e,z,i,d,t,f,m0,j,k⟩ := r
  obtain ⟨v,s,sz,sm,g,r',u'⟩ := h.gate l (.inr e) i f m0
  have link : ((inc e).thenDo (D.send s)).agrees (f.thenDo g) := u'
  refine ⟨v,s,sz,sm,?_⟩
  intro P Q v0 e0
  change Rights.inputs P p y b at e0
  rw [k.input] at e0
  change Rights.inputs Q p ((D.send s).mask x) ((D.send s).env a)
  rw [j.input,←Change.env_comp,Change.env_eq _ link,Change.env_comp]
  apply r'.inputs h v0 p (j:=inc i) rfl (f.env d) (fun _ => T.previous i)
    (f.mask t) k.earlier.symm _ e0
  have t' := j.earlier.move (D.send s)
  rwa [←Change.mask_comp,Change.mask_eq _ link,Change.mask_comp] at t'

theorem Operations.resume (o : D.stock.Request u) (p : D.stock.Request w)
    (t : D.rights.allowed m p) (s : (D.store q).saved o p.public) : (D.store q).Return o p := by
  obtain ⟨l,r⟩ := s
  cases o <;> cases p <;> try exact False.elim r
  · exact h.member_return q l t.1 t.2 r
  · exact h.element_return q l t.1 t.2 r
  · obtain ⟨rfl,d⟩ := r
    exact h.gate_return q l ⟨rfl,d⟩
  obtain ⟨rfl,rfl,d⟩ := r
  exact h.call_return q l t ⟨rfl,rfl,d⟩

theorem Operations.moves : (D.store q).Moves m :=
  ⟨fun _ _ => h.pass q,fun _ => D.exclusive q,fun _ _ => h.resume q,h.save q⟩

#print axioms Operations.moves
end GapStudy.Refutation.Atlas
