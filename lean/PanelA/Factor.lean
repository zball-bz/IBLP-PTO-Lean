import PanelA.Induction

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem Hot.eLt (h : Hot A s b) : e A s b<b :=
  let ⟨_,_,p,l,_⟩ := h.opens
  p.trans_le l
theorem Hot.pLt (h : Hot A s b) : p A s b<b := h.source.2.2.1.trans h.eLt

theorem ray_info (A : World) (s r y b : A.N) :
    Route A s → Ray A s r y b →
      on A s y ∧ 0<y ∧ slot A s y=0 ∧ y≤e A s b ∧ y<b := by
  refine strong3 (F:=fun A s r y b => Route A s → Ray A s r y b →
      on A s y ∧ 0<y ∧ slot A s y=0 ∧ y≤e A s b ∧ y<b)
    (by intros;route_form) A s r y ?_ b
  intro b ih w d
  have t := w.link b d.active.1 d.active.2.1
  rcases (ray_iff.mp d).2.2.2 with e|h
  · subst y
    exact ⟨t.source.2.1,(zero_bound _ _).trans_lt t.source.2.2.1,
      t.boundary,le_rfl,t.eLt⟩
  obtain ⟨m,z,l,_,x⟩ := ih _ t.pLt w h
  exact ⟨m,z,l,(x.trans t.source.2.2.1).le,x.trans t.pLt⟩


theorem Ray.info (d : Ray A s r y b) (w : Route A s) :
    on A s y ∧ 0<y ∧ slot A s y=0 ∧ y≤e A s b ∧ y<b := ray_info _ _ _ _ _ w d

theorem Ray.incoming (d : Ray A s r y b) (w : Route A s) :
    edge A s (q A s y) y := w.stem.parent _ (d.info w).1 (d.info w).2.1

theorem Ray.cases (d : Ray A s r y b) (w : Route A s) :
    e A s b=y ∨ y<p A s b ∧ Ray A s r y (p A s b) :=
  (ray_iff.mp d).2.2.2.imp_right (fun a => ⟨(a.info w).2.2.2.2,a⟩)

theorem Hot.dest (d : Hot A s b) (w : Route A s) :
    on A s (rho A s b) ∧ 0<rho A s b ∧ slot A s (rho A s b)=0 ∧
    rho A s b≤e A s b ∧ rho A s b<b := Ray.info d.stack w

theorem ray_join (A : World) (s r x y b : A.N) :
    Route A s → Ray A s r x (q A s y) → Ray A s r y b → Ray A s r x b := by
  refine strong4 (F:=fun A s r x y b => Route A s → Ray A s r x (q A s y) → Ray A s r y b → Ray A s r x b)
    (by intros;route_form) A s r x y ?_ b
  intro b ih w d t
  obtain ⟨n,a,l,u|u⟩ := ray_iff.mp t
  · rw [←u,(w.link b n a).source.2.2.2] at d
    exact Ray.more n a l d
  exact Ray.more n a l (ih _ (w.link b n a).pLt w d u)

theorem ray_split (A : World) (s r y m x b : A.N) :
    Route A s → Ray A s r y b → Ray A s m x b → y<x →
      Ray A s r y (q A s x) := by
  refine strong5 (F:=fun A s r y m x b => Route A s → Ray A s r y b → Ray A s m x b → y<x →
      Ray A s r y (q A s x))
    (by intros;route_form) A s r y m x ?_ b
  intro b ih w d t l
  rcases d.cases w with h|⟨_,v⟩
  · exact False.elim (l.not_ge ((t.info w).2.2.2.1.trans_eq h))
  have f := w.link b d.active.1 d.active.2.1
  rcases t.cases w with h|⟨_,u⟩
  · rw [←h,f.source.2.2.2];exact v
  exact ih _ f.pLt w v u l

theorem ray_tighten (A : World) (s r y m x b : A.N) :
    Route A s → Ray A s r y b → Ray A s m x b → y≤x →
      Ray A s r x b := by
  refine strong5 (F:=fun A s r y m x b => Route A s → Ray A s r y b → Ray A s m x b → y≤x →
      Ray A s r x b)
    (by intros;route_form) A s r y m x ?_ b
  intro b ih w d t l
  rcases d.cases w with h|⟨_,v⟩
  · rwa [←le_antisymm l ((t.info w).2.2.2.1.trans_eq h)]
  have f := w.link b d.active.1 d.active.2.1
  obtain ⟨n,a,k⟩ := d.active
  rcases t.cases w with h|⟨_,u⟩
  · exact .one n a k h
  exact .more n a k (ih _ f.pLt w v u l)

theorem Ray.join (d : Ray A s r x (q A s y)) (h : Ray A s r y b) (w : Route A s) :
    Ray A s r x b := ray_join _ _ _ _ _ _ w d h
theorem Ray.split (d : Ray A s r y b) (w : Route A s) (h : Ray A s m x b) (l : y<x) :
    Ray A s r y (q A s x) := ray_split _ _ _ _ _ _ _ w d h l
theorem Ray.tighten (d : Ray A s r y b) (w : Route A s) (h : Ray A s m x b) (l : y≤x) :
    Ray A s r x b := ray_tighten _ _ _ _ _ _ _ w d h l

#print axioms Ray.info
#print axioms Ray.split
#print axioms Ray.join
#print axioms Ray.tighten

end
end GapStudy.ThreeSort.Local.Arith.Moves
