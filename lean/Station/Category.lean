import Station.Transfer

namespace GapStudy.Station
open GapStudy.Refutation Refutation.Lineage
variable {m : ℕ} {a b c : Mark m}

theorem Align.one (a : Mark m) : Align (Change.ident a) :=
  fun _ _ d h => ⟨d,h,fun _ _ => rfl⟩

theorem Align.comp {f : Move a b} {g : Move b c} (p : Align f) (q : Align g) :
    Align (f.thenDo g) := by
  intro x e d v
  obtain ⟨k,l,t⟩ := p x e d v
  obtain ⟨s,w,h⟩ := q _ (f.prev e) k l
  exact ⟨s,w,fun _ a => (h _ ((f.sub e).prev a)).trans (congrArg g.act (t _ a))⟩

namespace Geometry
variable {G : Geometry m} {w v u : G.W} {f : G.Step w v} {g : G.Step v u}

theorem Strong.can (a : G.Strong w v f) : G.Can w v (G.recs w) f := (G.strong).mp a

theorem identity (G : Geometry m) (w : G.W) : G.Strong w w (Change.ident _) := by
  induction w using G.wf.induction with
  | h w ih =>
    refine G.strong.mpr ⟨le_rfl,rfl,Align.one _,?_,?_⟩
    · intro u p o y _ _ l a
      exact ⟨u,Change.ident _,ih _ (G.past p),le_rfl,p,l,a,fun _ _ => rfl⟩
    intro i _ u p l t
    exact ⟨u,Change.ident _,ih _ (G.past p),le_rfl,p,l,t,fun _ _ => rfl⟩

theorem Strong.comp (p : G.Strong w v f) (q : G.Strong v u g) :
    G.Strong w u (f.thenDo g) := by
  induction w using G.wf.induction generalizing v u with
  | h w ih =>
    have t := p.can
    have s := q.can
    refine G.strong.mpr ⟨s.falls.trans t.falls,(congrArg g.act t.head).trans s.head,
      t.align.comp s.align,?_,?_⟩
    · intro z r o y e l i k
      obtain ⟨z',a,h,d,b,j,p',e'⟩ := t.marks r e l i k
      have valid : G.Strong z z' a := h
      have z0 : a.act o=G.atM z' ∨ Earlier (a.act o) (G.atM z') := by
        rcases e with rfl|e
        · exact .inl valid.can.head
        exact .inr (a.prev e)
      obtain ⟨z'',a',h',d',b',j',p'',e''⟩ := s.marks b z0 (f.prev l) j p'
      refine ⟨z'',a.thenDo a',ih _ (G.past r) valid h',d.trans d',b',j',p'',?_⟩
      intro x l
      have h : Earlier (a.act x) (a.act o) := by
        rcases e with rfl|e
        · exact Eq.mpr (congrArg (Earlier (a.act x)) valid.can.head) (a.prev l)
        exact (a.sub e).prev l
      exact (e'' _ h).trans (congrArg g.act (e' x l))
    intro i hi z r l k
    obtain ⟨z',a,h,d,b,j,p',e'⟩ := t.keeps hi r l k
    obtain ⟨z'',a',h',d',b',j',p'',e''⟩ := s.keeps hi b j p'
    refine ⟨z'',a.thenDo a',ih _ (G.past r) (v:=z') (u:=z'') (f:=a) (g:=a') h h',
      d.trans d',b',j',p'',?_⟩
    exact fun _ l => (e'' _ (a.prev l)).trans (congrArg g.act (e' _ l))

/-- An ordinary arrow and a retained earlier physical prefix suffice
for a full motion. -/
theorem simple (p : G.height v ≤ G.height w) (t : f.act (G.atM w)=G.atM v)
    (s : ∀ ⦃u⦄, G.stored u w → G.stored u v) (e : Arc m f) :
    G.Strong w v f := by
  refine G.strong.mpr ⟨p,t,e.align,?_,?_⟩
  · intro z k o y l a j b
    have r : Connection (f.sub a) := by
      rcases prev_or.mp a with r|r
      · exact .inl ⟨(e.early _ r).symm,fun x h => e.early _ (by
          rcases prev_or.mp h with d|d
          · exact Mark.prev_prev d r
          exact Mark.same_prev d r)⟩
      rcases prev_or.mp e.prev with d|d
      · exact .inr (e.restrict d r)
      exact .inl ⟨(e.same d y a).symm,fun x h => e.same d _ (Lineage.Prev.trans h a)⟩
    exact ⟨z,Change.ident _,G.identity _,le_rfl,s k,j.thenDo (f.sub a),
      b.compose r,fun _ _ => rfl⟩
  intro j h z l a k
  exact ⟨z,Change.ident _,G.identity _,le_rfl,s l,a.thenDo f,k.comp e (Nat.le_of_lt_succ h),
    fun _ _ => rfl⟩

abbrev scale (G : Geometry m) : Scale where
  G := {
    W := G.W
    Hom := fun w v => {f : G.Step w v // G.Strong w v f}
    unit := fun w => ⟨Change.ident _,G.identity w⟩
    comp := fun f g => ⟨f.val.thenDo g.val,f.property.comp g.property⟩
  }
  pay := G.pay

def Ticks (G : Geometry m) :=
  ∀ n, ∃ d, ∀ w, d ≤ G.pay w → ∃ v, Nonempty (G.scale.G.Hom w v) ∧
    n ≤ G.pay v ∧ G.height v < G.height w

abbrev atlas (G : Geometry m) (t : G.Ticks) : Atlas G.scale (lineages m) m where
  clock := ⟨G.height,fun f => f.property.can.falls,t⟩
  key := G.atM
  send := fun _ _ f => f.val
  unit := fun _ _ _ => rfl
  comp := fun _ _ _ _ _ _ _ => rfl
  point := fun _ _ f => f.property.can.head
  arc := fun s _ _ g => Arc s g
  weaken := fun _ _ _ _ {_} a b => a.lower b
  local_id := fun _ _ _ {_} e a => a.same e
  earlier_id := fun _ _ _ {_} _ a _ h => a.early _ h
  stored := G.stored

#print axioms Strong.comp
#print axioms simple
end Geometry
end GapStudy.Station
