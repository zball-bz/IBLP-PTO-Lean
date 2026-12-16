import ReplayBlock.Shell

/-! Two cases for a saved record, decided by the origin of the
record, not by its most recent support. The recursion is on an
earlier physical row. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 Refutation Refutation.Lineage
variable {m j s : ℕ} {x y z t : Mark m} {p q r w : Position m} {φ : Rename m} {k : Block}

theorem Covers.endpoint (h : Covers φ x) {u : Mark m} (e : φ x=u)
    (f : Move y x) (v : Arc j f) :
    ∃ g : Move (φ y) u, Arc j g ∧ ∀ i, Earlier i y → g.act (φ i)=φ (f.act i) := by
  subst u
  exact h.arrow (.inl rfl) _ v

theorem Covers.both (h : Covers φ x) {u v : Mark m} (e : φ x=u) (d : φ y=v)
    (f : Move y x) (t : Arc j f) :
    ∃ g : Move v u, Arc j g ∧ ∀ i, Earlier i y → g.act (φ i)=φ (f.act i) := by
  subst u v
  exact h.arrow (.inl rfl) _ t

namespace Package
variable (d : Package w x φ k)
include d

theorem strong (h : Host w x p) (a : Clone w x φ k p q) :
    (Position.geo m).Strong p q a.action := by
  induction p using (Position.geo m).wf.induction generalizing q with
  | h p ih =>
    change Position m at p
    refine (Position.geo m).strong.mpr ⟨((d.rank a).le.trans h.small.rank),a.loc,
      a.acts.align a.loc,?_,?_⟩
    · intro u st o y l e g b
      change Position m at u
      change u.Stored p at st
      change Prior o u.loc at l
      change Earlier y p.loc at e
      have t := b.prior.to_old e
      obtain ⟨g',c,z⟩ := a.acts.link (.inr e) b
      rcases (Prior.cases (p:=p) (.inr t) h.uses) with before|after
      · obtain ⟨j,j0,t0⟩ := d.partialMap o before
        refine ⟨u,Change.ident _,(Position.geo m).identity _,le_rfl,
          d.stays a (st.trans h.small),j.thenDo g',j0.compose c,?_⟩
        intro i l
        exact (congrArg g'.act (t0 i l)).trans (z i l)
      have small := h.down st (after.trans l)
      obtain ⟨v,c'⟩ := d.copy _ small
      exact ⟨v,c'.action,ih u ((Position.geo m).past st) small c',c'.enough,
        a.smaller c' d.block st (after.to_old t),g',c,z⟩
    intro j _ u st l t
    change Position m at u
    change u.Stored p at st
    rcases (Prior.cases (p:=p) (.inr t.prev) h.uses) with before|after
    · obtain ⟨g,q,d'⟩ := d.partialMap u.loc before
      obtain ⟨j',t',e⟩ := a.acts.endpoint a.loc _ t
      exact ⟨u,Change.ident _,(Position.geo m).identity _,le_rfl,
        d.stays a (st.trans h.small),g.thenDo j',q.next t',
        fun i b => (congrArg j'.act (d' i b)).trans (e i b)⟩
    have small := h.down st after
    obtain ⟨v,b⟩ := d.copy _ small
    obtain ⟨j',t',e⟩ := a.acts.both a.loc b.loc _ t
    exact ⟨v,b.action,ih u ((Position.geo m).past st) small b,b.enough,
      a.smaller b d.block st (after.to_old t.prev),j',t',e⟩

theorem restore (h : Host w x p) {a : Mark m} (f : Move x a)
    (t : Continues s a (φ x)) (e : ∀ z, Earlier z x → φ z=f.act z) :
    (Position.geo m).Back s p w f := by
  obtain ⟨q,u⟩ := d.copy p h
  exact ⟨q,u.action,d.strong h u,u.enough,d.rank u,d.stays u,t,e⟩

#print axioms strong
#print axioms restore
end Package
end GapStudy.Station
