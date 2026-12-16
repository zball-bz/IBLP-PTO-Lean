import Stamps.Members

namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive
variable {C : Scale} {T : Lineage} {m : ℕ} {D : Atlas C T m}
  {u v w : C.G.W} {a : T.A} {s : ℕ}
  {j : T.Change a (D.key w)} {g : T.Change a (D.key v)}

theorem Marks.gate (b : D.Marks w v g) (q : Presented)
    (p : Gate) (r : Plain j) (x : T.Env a) {t : T.Mask (D.key w)} {y : T.Mask (D.key v)}
    (z : T.Mask a) (l : Mask.Match (p.depth+1) (j.mask z) t)
    (d : Mask.Match (p.depth+1) y (g.mask z)) :
    (D.store q).Carries (.gate p t (j.env x)) (.gate p y (g.env x)) := by
  refine ⟨b.1,fun t => t,?_⟩
  intro u k e
  obtain ⟨st,pkt⟩ := e
  cases k with
  | gate i mask arg =>
    obtain ⟨rfl,o,e,a',i',v0,t0,c,link,a1,a2⟩ := pkt
    obtain ⟨g1,r0⟩ := r.slot (a2.adjust l)
    obtain ⟨u',f,sz,m1,c',l',e'⟩ := b.2 st (.inr (ahead e)) (ahead g1) c link
    let F := D.send f
    let P := F.sub (ahead e)
    let G := g.sub (ahead g1)
    have n : (P.thenDo c').agrees (c.thenDo G) := e'
    refine ⟨u',f,sz,m1,rfl,_,F.prior e,_,g.prior g1,P.env v0,P.mask t0,
      c',l',a1.move F,?_⟩
    have p1 := Change.mask_eq _ n t0
    have p2 := Change.env_eq _ n v0
    simp only [Change.mask_comp,Change.env_comp] at p1 p2
    rw [p1,p2]
    exact (r0.move g).adjust d
  | _ => exact False.elim pkt

theorem Access.command {g : T.Change (D.key w) (D.key v)} (b : D.Access s w v g)
    (q : Presented) (k : ℕ) (p : Body) (l : p.depth < s ∨ m < s) (a : T.Env (D.key w)) :
    (D.store q).Carries (.command k p a) (.command k p (g.env a)) := by
  refine ⟨b.marks.1,fun t => t,?_⟩
  intro u j e
  obtain ⟨st,pkt⟩ := e
  cases j with
  | command i r c =>
    obtain ⟨rfl,rfl,h,z,t,rfl⟩ := pkt
    obtain ⟨y,f,d,k,z',j,r⟩ := b.earlier (l.elim id (h.trans_lt ·)) st z t
    refine ⟨y,f,d,k,rfl,rfl,h,z',j,?_⟩
    have b := Change.env_eq _ r c
    rw [Change.env_comp,Change.env_comp] at b
    exact b.symm
  | _ => exact False.elim pkt

theorem Operations.pass (h : D.Operations) (q : Presented) (f : C.G.Hom w v) (p : D.stock.Fact w) :
    (D.store q).Carries p (p.map f) := by
  have t := h.maps f
  let j := Change.ident (D.key w)
  have l : Plain j := rfl
  cases p with
  | member n X =>
    have b := t.marks.member h q l n X
    rwa [show j.name X=X from Change.name_id _] at b
  | element X Y =>
    have b := t.marks.element h q l X Y
    rwa [show j.name X=X from Change.name_id _,show j.name Y=Y from Change.name_id _] at b
  | gate p y a =>
    have b := t.marks.gate q p l a y (t:=y) (by rw [Change.mask_id];exact .refl _ _) (.refl _ _)
    rwa [show j.env a=a from Change.env_id _] at b
  | command k p a => exact t.command q k p (.inr (Nat.lt_succ_self _)) a

#print axioms Operations.pass
end GapStudy.Refutation.Atlas
