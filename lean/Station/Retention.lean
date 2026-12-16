import Station.Same

namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m s : ℕ} {a b c : Mark m}

theorem Unmoved.link {f : Move a b} (h : Unmoved f) (e : Earlier c a) :
    Connection (f.sub e) :=
  .inl ⟨(h _ e).symm,fun _ t => h _ (Lineage.Prev.trans (T:=lineages m) t e)⟩

theorem Arc.sub_link {f : Move a b} (h : Arc s f) (e : Earlier c a) :
    Connection (f.sub e) := by
  rcases prev_or.mp e with k|k
  · refine .inl ⟨(h.early _ k).symm,?_⟩
    intro y p
    rcases prev_or.mp p with p|p
    · exact h.early _ (Mark.prev_prev p k)
    exact h.early _ (Mark.same_prev p k)
  rcases prev_or.mp h.prev with v|v
  · exact .inr (h.restrict v k)
  exact Unmoved.link (f:=f) (h.same v) e

namespace Geometry
variable {G : Geometry m} {w v : G.W}

def Retained (G : Geometry m) (w v : G.W) := ∀ ⦃u⦄, G.stored u w → G.stored u v

theorem Retained.marks (h : G.Retained w v) {f : Move a (G.atM v)}
    (p : ∀ x, ∀ e : Earlier x a, Connection (f.sub e)) :
    G.Handles w v (G.recs w) f := by
  intro u m o y _ e l t
  exact ⟨u,Change.ident _,G.identity _,le_rfl,h m,l.thenDo (f.sub e),t.compose (p _ e),fun _ _ => rfl⟩

theorem Retained.keep (h : G.Retained w v) {f : G.Step w v}
    (p : ∀ ⦃s'⦄, s'<s → ∀ ⦃x⦄ (d : Move x (G.atM w)), Arc s' d →
      ∃ k : Move x (G.atM v), Arc s' k ∧ ∀ y, Earlier y x → k.act y=f.act (d.act y)) :
    G.Keeps s w v (G.recs w) f := by
  intro j e u m l b
  obtain ⟨k,a,t⟩ := p e l b
  exact ⟨u,Change.ident _,G.identity _,le_rfl,h m,k,a,t⟩

theorem Retained.full (h : G.Retained w v) (l : G.height v ≤ G.height w)
    (p : Continues (m+1) (G.atM w) (G.atM v)) : G.Strong w v p.move := by
  refine G.strong.mpr ⟨l,p.top_eq,p.align,h.marks (fun _ e => p.unmoved.link e),?_⟩
  apply h.keep
  intro j t x d b
  obtain ⟨e,r,v⟩ := p.edges t d b
  exact ⟨e,r,fun _ a => (v _ a).trans (p.unmoved _ (d.prev a)).symm⟩

theorem handles {f : Move a (G.atM v)} (t : G.Ticks)
    (l : G.height v ≤ G.height w) (p : G.Handles w v (G.recs w) f) :
    (G.atlas t).Marks w v f := by
  refine ⟨l,?_⟩
  intro u q o y e b k d
  obtain ⟨z,g,r,n,i,h,s,l⟩ := p q e b k d
  exact ⟨z,⟨g,r⟩,n,i,h,s,l⟩

theorem active {f : G.Step w v} (t : G.Ticks) (l : G.height v ≤ G.height w)
    (p : G.Handles w v (G.recs w) f) (b : G.Keeps s w v (G.recs w) f) :
    (G.atlas t).Access s w v f := by
  refine ⟨handles t l p,?_⟩
  intro i e u q k d
  obtain ⟨z,g,r,n,i,h,s,l⟩ := b e q k d
  exact ⟨z,⟨g,r⟩,n,i,h,s,l⟩

theorem Strong.active {f : G.Step w v} (a : G.Strong w v f) (t : G.Ticks) :
    (G.atlas t).Access (m+1) w v f := Geometry.active t a.can.falls a.can.marks a.can.keeps

theorem Retained.access (h : G.Retained w v) (t : G.Ticks)
    (l : G.height v ≤ G.height w) (p : Continues s (G.atM w) (G.atM v)) :
    (G.atlas t).Access s w v p.move := by
  apply Geometry.active t l (h.marks (fun _ e => p.unmoved.link e))
  apply h.keep
  intro j e x d a
  obtain ⟨k,b,u⟩ := p.edges e _ a
  exact ⟨k,b,fun _ a => (u _ a).trans (p.unmoved _ (d.prev a)).symm⟩

theorem Retained.through (h : G.Retained w v) (t : G.Ticks) (l : G.height v ≤ G.height w)
    (p : Continues s (G.atM w) a) {f : Move a (G.atM v)} (u : Arc m f) :
    (G.atlas t).Access s w v (p.move.thenDo f) := by
  apply Geometry.active t l
  · apply h.marks
    intro x e
    exact (p.unmoved.link e).compose (u.sub_link (p.move.prev e))
  apply h.keep
  intro j e x d b
  obtain ⟨k,r,c⟩ := p.edges e d b
  refine ⟨k.thenDo f,r.comp u r.grade,?_⟩
  intro z q
  exact congrArg f.act ((c _ q).trans (p.unmoved _ (d.prev q)).symm)

#print axioms Retained.through
end Geometry
end GapStudy.Station
