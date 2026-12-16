/-
Adapted from OneYTruth/Gap/RowRecOrder.lean and RowRecStages.lean in
Phyrion1343/WO-PTO-Lean, b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0. See ../LICENSE-WO-PTO-Lean.
Modification: use actual limit stages in an arbitrary bounded history
and compress one further digit, omitting all impossible requests.
-/
import Tiers.Focus

namespace OmegaY.PTO.Gap.Thin.RowRec.Stacked
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix
variable {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {k r : ℕ} {H : HeadData V} {A : Raw (Tests V)} {T : Fin r → U}
    {R : InternalHull.Rel k r (Axis H)}

variable {c : U} {G : Bare.Reglue.Book H c}
    (L : Schedule G k r) {s t : Request H k r} {g u i j : U}

theorem necessary {W : State H (k+1) r} {x : Axis H} (d : clause A W s x) : Live s :=
  live_of d.1 d.2.1

theorem dead {x : Axis H} (d : ¬Live s) (q : Valid A (read A g) t) (l : s ≤ t) :
    ¬ read A g s x := fun h => d (necessary ((q _ l x).mp h))

namespace Schedule
include L

theorem induction {P : Request H k r → Prop} (d : Small H P)
    (step : ∀ s, Live s → (∀ t, Live t → t < s → P t) → P s) : ∀ s, Live s → P s := by
  have bad : Def V {id} (fun i => ∃ s : Request H k r, L.tick s = i ∧ Live s ∧ ¬P s) := by
    refine exIndex ?_
    intro X Γ π m s h
    exact (L.small h (m.term PacketTower.ident)).and ((live_small h).and (d h).neg)
  intro s live
  by_contra f
  obtain ⟨i,v,⟨t,rfl,a,b⟩,l⟩ := PacketTower.minimal H G.F.run.1 bad ⟨_,L.below _,s,rfl,live,f⟩
  exact b (step _ a fun w h l₀ => Classical.byContradiction fun e =>
    l _ (L.strict h a l₀) ⟨w,rfl,h,e⟩)

theorem coherent (p : Valid A (read A g) s) (q : Valid A (read A u) t)
    {b : Request H k r} (f : b ≤ s) (l : b ≤ t) (x : Axis H) :
    read A g b x ↔ read A u b x := by
  let W : State H (k+1) r := read A g
  let Z : State H (k+1) r := read A u
  let P := fun b => b ≤ s → b ≤ t → ∀ x, W b x ↔ Z b x
  have d : Small H P := by
    intro X Γ i d
    refine (d.le (Var.const s)).imp ((d.le (Var.const t)).imp (allAxis ?_))
    intro Y Δ π m v e
    exact (read_small A (Term.const g) _ m (d.comp m) e).iff
      (read_small A (Term.const u) _ m (d.comp m) e)
  by_cases a : Live b
  · refine L.induction (P := P) d ?_ b a f l x
    intro i _ ih fi li y
    have e : Agree W Z i := by
      intro j h z
      by_cases b : Live j
      · exact ih j b h (h.le.trans fi) (h.le.trans li) z
      exact iff_of_false (dead b p (h.le.trans fi)) (dead b q (h.le.trans li))
    exact (p _ fi y).trans (e.equiv.trans (q _ li y).symm)
  exact iff_of_false (dead a p f) (dead a q l)

theorem validate (past : ∀ b, Live b → b < s →
    ∃ p, Mem V p u ∧ Valid A (read A p) b)
    (calcStep : ∀ b, b ≤ s → ∀ x, read A g b x ↔ clause A (scan A u) b x) :
    Valid A (read A g) s := by
  have earlier (b : Request H k r) (l : b < s) : ∀ x, read A g b x ↔ scan A u b x := by
    by_cases bad : ¬ Live b
    · intro x
      refine iff_of_false (fun e => bad (necessary ((calcStep _ l.le x).mp e))) ?_
      rintro ⟨v,_,q,e⟩
      exact dead bad q le_rfl e
    obtain ⟨p,m,v⟩ := past _ (not_not.mp bad) l
    have eq : Agree (read A p) (scan A u) b := by
      intro j d y
      constructor
      · exact fun h => ⟨p,m,v.restrict d.le,h⟩
      rintro ⟨q,_,w,h⟩
      exact (L.coherent v w d.le le_rfl y).mpr h
    intro x
    have e := (calcStep b l.le x).trans (eq.symm.equiv.trans (v b le_rfl x).symm)
    constructor
    · intro h; exact ⟨_,m,v,e.mp h⟩
    rintro ⟨q,_,w,h⟩
    exact e.mpr ((L.coherent v w le_rfl le_rfl x).mpr h)
  intro b f x
  have q : Agree (scan A u) (read A g) b := fun j l y => (earlier j (l.trans_le f) y).symm
  exact (calcStep b f x).trans q.equiv

def StepAt (s : Request H k r) (i j : U) :=
  Mem V i c ∧ Levels.Before V (L.tick s) i ∧ Mem V j c ∧ Levels.Before V i j

def Done (A : Raw (Tests V)) (s : Request H k r) :=
  ∃ i j, L.StepAt s i j ∧ ∃ g, Mem V g (G.L j) ∧ Valid A (read A g) s

theorem roomAt (s : Request H k r) (v : Live s) : ∃ i j, L.StepAt s i j := by
  obtain ⟨z,m,a,l⟩ := L.room s v
  have o := PairLex.member_ord G.F.run.1 m
  obtain ⟨i,b,p⟩ := l.succ H o a
  obtain ⟨j,d,q⟩ := l.succ H o b
  exact ⟨i,j,G.F.run.1.1 _ m _ b,p,G.F.run.1.1 _ m _ d,q⟩

theorem earlierAt (a : Live s) (b : Live t) (l : s < t) (p : L.StepAt s i j) : Mem V j (L.tick t) := by
  have up {u v : U} (m : Mem V u (L.tick t)) (v₀ : Mem V v c)
      (h : Levels.Before V u v) : Mem V v (L.tick t) := by
    obtain ⟨w,mw,f⟩ := (L.lim t b).succ H (PairLex.member_ord G.F.run.1 (L.below t)) m
    have cw := G.F.run.1.1 _ (L.below t) _ mw
    have e : w = v := HeadClock.compareIn H G.F.run.1 cw v₀ (by
      intro l
      rcases h.2 _ l with a|rfl
      · exact irreflexive H _ (G.F.run.1.2 _ cw _ f.1 _ a)
      exact irreflexive H _ f.1) (by
      intro l
      rcases f.2 _ l with a|rfl
      · exact irreflexive H _ (G.F.run.1.2 _ v₀ _ h.1 _ a)
      exact irreflexive H _ h.1)
    exact e ▸ mw
  exact up (up (L.strict a b l) p.1 p.2.1) p.2.2.1 p.2.2.2

theorem done_small (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A)) :
    Small H (L.Done A) := by
  intro X Γ s t
  let m := Map.fst Γ (id : U → U)
  let n := Map.fst (up Γ (id : U → U)) (id : U → U)
  let r := Map.fst (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let o := Map.fst (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let α := Term.snd Γ (id : U → U)
  let β := Term.snd (up Γ (id : U → U)) (id : U → U)
  let γ := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let δ := Term.snd (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let ε := Term.snd (up (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  have q := PacketTower.exists_mem (Term.const c) ((L.small (t.comp m) α).and
    (PacketTower.exists_mem (Term.const c) ((before_small (n.term α) β).and
    (PacketTower.exists_mem (Term.const c) ((before_small (r.term β) γ).and
    (PacketTower.atLevel H G.g γ (PacketTower.exists_mem δ
      (valid_small P D (W := fun w : ((((X × U) × U) × U) × U) × U => read A w.2)
        (read_small A ε) (t.comp ((m.trans n).trans (r.trans o) |>.trans (Map.fst _ _)))))))))))
  let f := G.F
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,_,e,i,b,p,j,c,v,a,l,g,mg,w⟩
    change L.tick (s x) = y at e
    subst y
    exact ⟨i,j,⟨b,p,c,v⟩,g,(f.iff (.inl c)).mp l ▸ mg,w⟩
  rintro ⟨i,j,⟨b,p,c,v⟩,g,mg,w⟩
  exact ⟨_,L.below _,rfl,i,b,p,j,c,v,_,(f.iff (.inl c)).mpr rfl,g,mg,w⟩

end Schedule
#print axioms Schedule.validate
#print axioms Schedule.done_small
end OmegaY.PTO.Gap.Thin.RowRec.Stacked
