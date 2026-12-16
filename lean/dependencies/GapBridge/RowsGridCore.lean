import GapBridge.RowsBase
import OneYTruth.Gap.RowRecStages

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneGridCore.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open Function Reduct RowRec BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {k : ℕ} {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {N n : Num V} {o : U} {Γ : Set (X → U)} {s t : Idx H k} {i j : U}

structure Schedule (G : PacketTower.Data H (k+1) N) (n : Num V) (o : U) where
  map : Idx H k → U
  existsAt : ∀ s, Mem V (map s) G.d
  lt : ∀ {s t}, Good n s → Good n t → s < t → Mem V (map s) (map t)
  above : ∀ {s}, Good n s → Mem V o (map s)
  room : ∀ {s}, Good n s → ∃ i, Mem V i G.d ∧ Mem V (map s) i
  small : ∀ {X : Type} {Γ : Set (X → U)} {s : X → Idx H k} {i : X → U},
    Var H Γ s → Term Γ i → Def V Γ (fun x => map (s x) = i x)

variable {G : PacketTower.Data H (k+1) N}

theorem open_row (G : PacketTower.Data H (k+1) N) (m : Mem V i G.d)
    {x : U} (l : Mem V x (G.L (G.start i))) :
    ∃ u, Mem V u (G.start i) ∧ Mem V x (G.L u) := by
  obtain ⟨a,c⟩ := G.stage _ m
  obtain ⟨_,_,r⟩ := G.rows _ (.inl c)
  have lim := (G.run.2.2.2.1 _ _ _ _ r).2.2.2.2.1
  have no : ¬∃ u, Levels.Before V u (G.start i) := by
    rintro ⟨u,h⟩
    obtain ⟨v,w,e⟩ := G.lim i m u h.1
    rcases h.2 _ e with d|rfl
    · exact irreflexive H _ ((PairLex.member_ord G.run.1 c).2 _ e _ w _ d)
    exact irreflexive H _ w
  obtain ⟨u,l,z,w,t,h,e⟩ := (lim ⟨fun q => q _ a,no⟩ x).mp l
  exact ⟨u,l,G.unique h ▸ e⟩

theorem closed_row (G : PacketTower.Data H (k+1) N) (m : Mem V i G.d) :
    Levels.History.Closed V (G.L (G.start i)) := by
  apply Levels.History.Room.closed H
  intro x y ex ey
  obtain ⟨u,f,b⟩ := open_row G m ex
  obtain ⟨v,h,d⟩ := open_row G m ey
  have c := (G.stage _ m).2
  have low (v) (l : Mem V v (G.start i)) := G.run.1.1 _ c _ l
  have both : ∃ z, Mem V z (G.start i) ∧ Mem V x (G.L z) ∧ Mem V y (G.L z) := by
    by_cases a : Mem V u v
    · exact ⟨v,h,G.nested _ _ a (.inl (low _ h)) _ b,d⟩
    by_cases l : Mem V v u
    · exact ⟨u,f,b,G.nested _ _ l (.inl (low _ f)) _ d⟩
    obtain rfl := HeadClock.compareIn H (PairLex.member_ord G.run.1 c) f h a l
    exact ⟨u,f,b,d⟩
  obtain ⟨z,g,p,q⟩ := both
  obtain ⟨v,w,h⟩ := G.successor m g
  obtain ⟨r,a,t⟩ := G.successor m w
  exact ⟨_,_,_,p,q,G.step (.inl (low _ w)) h,G.step (.inl (low _ a)) t,
    G.nested _ _ a (.inl c)⟩


namespace Schedule
variable (L : Schedule G n o)

theorem mem (_p : Good n s) : Mem V (L.map s) G.d := L.existsAt s

include L in
theorem induction {P : Idx H k → Prop} (d : RowRec.Small H P)
    (step : ∀ s, Good n s → (∀ t, Good n t → t < s → P t) → P s) :
    ∀ s, Good n s → P s := by
  have bad : Def V {id} (fun i => ∃ s : Idx H k, L.map s = i ∧ Good n s ∧ ¬P s) := by
    refine exIndex ?_
    intro Y Δ π m s h
    exact (L.small h (m.term PacketTower.ident)).and ((good_small n h).and (d h).neg)
  intro s p
  by_contra f
  obtain ⟨i,v,⟨t,rfl,g,b⟩,l⟩ := PacketTower.minimal H G.grid.2.2.1 bad ⟨_,L.mem p,s,rfl,p,f⟩
  exact b (step _ g fun w a c => Classical.byContradiction fun e =>
    l _ (L.lt a g c) ⟨w,rfl,a,e⟩)

def tick (s : Idx H k) := G.start (L.map s)

theorem below (p : Good n s) : Mem V (L.tick s) G.c := (G.stage _ (L.mem p)).2

theorem strict (ps : Good n s) (pt : Good n t) (l : s < t) : Mem V (L.tick s) (L.tick t) :=
  G.inc _ _ (L.lt ps pt l) (L.mem pt)

def StepAt (s : Idx H k) (i j : U) :=
  Mem V i G.c ∧ Levels.Before V (L.tick s) i ∧ Mem V j G.c ∧ Levels.Before V i j

theorem roomAt (p : Good n s) : ∃ i j, L.StepAt s i j := by
  obtain ⟨z,m,a⟩ := L.room p
  have c := (G.stage z m).2
  obtain ⟨i,l,p⟩ := G.successor m (G.inc _ _ a m)
  obtain ⟨j,b,q⟩ := G.successor m l
  exact ⟨i,j,G.run.1.1 _ c _ l,p,G.run.1.1 _ c _ b,q⟩

theorem earlierAt (ps : Good n s) (pt : Good n t) (l : s < t)
    (p : L.StepAt s i j) : Mem V j (L.tick t) := by
  have up {u v : U} (m : Mem V u (L.tick t)) (v₀ : Mem V v G.c)
      (h : Levels.Before V u v) : Mem V v (L.tick t) := by
    obtain ⟨w,mw,f⟩ := G.successor (L.mem pt) m
    have cw := G.run.1.1 _ (L.below pt) _ mw
    have e : w = v := HeadClock.compareIn H G.run.1 cw v₀ (by
      intro l
      rcases h.2 _ l with a|rfl
      · exact irreflexive H _ (G.run.1.2 _ cw _ f.1 _ a)
      exact irreflexive H _ f.1) (by
      intro l
      rcases f.2 _ l with a|rfl
      · exact irreflexive H _ (G.run.1.2 _ v₀ _ h.1 _ a)
      exact irreflexive H _ h.1)
    exact e ▸ mw
  exact up (up (L.strict ps pt l) p.1 p.2.1) p.2.2.1 p.2.2.2

theorem tick_small {s : X → Idx H k} {i : X → U} (v : Var H Γ s) (l : Term Γ i) :
    Def V Γ (fun x => L.tick (s x) = i x) := by
  let m := Map.fst Γ (id : U → U)
  have q := PacketTower.exists_mem (Term.const G.d) ((L.small (v.comp m) (Term.snd _ _)).and
    (Def.entry (Term.const G.startGraph) (Term.snd _ _) (m.term l)))
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,h,e,z⟩
    exact (G.startEntry _ (L.existsAt _) _).mp (e.symm ▸ z)
  exact fun e => ⟨_,L.existsAt _,rfl,(G.startEntry _ (L.existsAt _) _).mpr e⟩

end Schedule
#print axioms Schedule.induction
end OmegaY.PTO.Gap.Thin.ParameterRows
