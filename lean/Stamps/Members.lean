import Stamps.Identity

/-! Preservation of membership even when the saved position has
moved to a different branch. -/
namespace GapStudy.Refutation.Atlas
open Scale Lineage ThreeSort ThreeSort.Arithmetic.Primitive
variable {C : Scale} {T : Lineage} {m : ℕ} {D : Atlas C T m}
  {u v w : C.G.W} {a : T.A}
  {j : T.Change a (D.key w)} {g : T.Change a (D.key v)}

theorem no_blank {i : Bool} (f : T.Change a (D.key w)) {X : T.Name i a}
    (e : f.name X = nil (D.key w) i) : X = nil a i := by
  obtain ⟨_|⟨z,k,p,n,r,t⟩,b⟩ := X
  · rfl
  have := congrArg Subtype.val e
  contradiction

theorem Marks.member (b : D.Marks w v g) (h : D.Operations) (q : Presented)
    (s : Plain j) (n : ℕ) (X : T.Real a) :
    (D.store q).Carries (.member n (j.name X)) (.member n (g.name X)) := by
  refine ⟨b.1,?_,?_⟩
  · rintro ⟨e,d,z⟩
    rw [no_blank _ e]
    exact ⟨rfl,d,b.1.trans_lt z⟩
  intro u p l
  obtain ⟨st,pkt⟩ := l
  cases p with
  | nums k p R x =>
    obtain ⟨o,e,y,i,d,c,r,t,v,rfl,rfl,a⟩ := pkt
    obtain ⟨k',rfl⟩ := s.root a
    obtain ⟨z,f,l,m,r',v',e'⟩ := b.2 st (.inr (ahead e)) (ahead k') r v
    let F := D.send f
    let P := F.sub (ahead e)
    let G := g.sub (ahead k')
    have y' : (P.thenDo r').agrees (r.thenDo G) := e'
    obtain ⟨c',a',d'⟩ := h.auth f (ahead e) c t
    refine ⟨z,f,l,m,_,F.prior e,_,g.prior k',P.env d,c',r',a',v',rfl,?_,?_⟩
    · change F.env ((c.env d).number n) = _
      rw [Change.number,← Change.env_comp,← Change.env_comp]
      exact congrArg (fun u => Vec.number u n) (Change.env_eq _ d' d).symm
    rw [Change.named]
    have eq := Change.env_eq _ y' d
    rw [Change.env_comp,Change.env_comp] at eq
    exact congrArg (named _ _ _) eq.symm
  | _ => exact False.elim pkt

theorem Marks.element (b : D.Marks w v g) (h : D.Operations) (q : Presented)
    (s : Plain j) (X : T.Real a) (Y : T.Fam a) :
    (D.store q).Carries (.element (j.name X) (j.name Y)) (.element (g.name X) (g.name Y)) := by
  refine ⟨b.1,fun t => t,?_⟩
  intro u p l
  obtain ⟨st,pkt⟩ := l
  cases p with
  | sets k p R x =>
    obtain ⟨o,e,y,i,d,c,r,z,t,v,rfl,rfl,k1,k2⟩ := pkt
    obtain ⟨k',rfl⟩ := s.root k1
    have Xeq := s.family i k' k2
    obtain ⟨a',f,l,m,r',v',e'⟩ := b.2 st (.inr (ahead e)) (ahead k') r v
    let F := D.send f
    let P := F.sub (ahead e)
    let G := g.sub (ahead k')
    have y' : (P.thenDo r').agrees (r.thenDo G) := e'
    obtain ⟨c',a'',d'⟩ := h.auth f (ahead e) c t
    refine ⟨a',f,l,m,_,F.prior e,_,g.prior k',P.env d,c',r',P.name z,a'',v',rfl,?_,?_,?_⟩
    · change F.env ((c.env d).real (c.name z)) = _
      have m1 := Change.env_eq _ d' d
      have m2 := Change.name_eq _ d' z
      simp only [Change.env_comp,Change.name_comp] at m1 m2
      rw [Change.real]
      exact congrArg₂ Vec.real m1.symm m2.symm
    · rw [Change.named]
      have eq := Change.env_eq _ y' d
      rw [Change.env_comp,Change.env_comp] at eq
      exact congrArg (named _ _ _) eq.symm
    rw [Xeq,← Change.name_comp,Change.inc,Change.name_comp]
    have eq := Change.name_eq _ y' z
    rw [Change.name_comp,Change.name_comp] at eq
    exact congrArg (inc (g.prior k')).name eq.symm
  | _ => exact False.elim pkt

#print axioms Marks.member
#print axioms Marks.element
end GapStudy.Refutation.Atlas
