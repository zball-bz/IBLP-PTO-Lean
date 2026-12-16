import GapBridge.RowsScan
import GapBridge.RowsGridCore

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneHistory.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParameterRows
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open BoundedDef RowMatrix RowRec
variable {k : ℕ} {U X Y Z : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {H : HeadData V} {A : Raw (Tests V)} {n : Num V}

namespace Schedule
variable {N : Num V} {G : PacketTower.Data H (k+1) N}
    {s t : Idx H k} {g u o : U} (L : Schedule G n o)

def Done (A : Raw (Tests V)) (s : Idx H k) :=
  ∃ i j, L.StepAt s i j ∧ ∃ g, Mem V g (G.L j) ∧ Check n A (read A g) s

include L

theorem coherent (p : Check n A (read A g) s) (q : Check n A (read A u) t)
    {b : Idx H k} (gb : Good n b) (f : b ≤ s) (l : b ≤ t) (x : Axis H) :
    read A g b x ↔ read A u b x := by
  let W : Table H k := read A g
  let Z : Table H k := read A u
  let P := fun b => b ≤ s → b ≤ t → ∀ x, W b x ↔ Z b x
  have d : RowRec.Small H P := by
    intro X Γ i d
    refine (d.le (Var.const s)).imp ((d.le (Var.const t)).imp (allAxis ?_))
    intro Y Δ π m v e
    exact (read_small A (Term.const g) _ m (d.comp m) e).iff
      (read_small A (Term.const u) _ m (d.comp m) e)
  refine L.induction (P := P) d ?_ b gb f l x
  intro i gi ih fi li y
  have e : Agree (clip n W) (clip n Z) i :=
    clip_agree fun j gj h => ih j gj h (h.le.trans fi) (h.le.trans li)
  exact (p _ gi fi y).trans (e.equiv.trans (q _ gi li y).symm)

theorem validate (past : ∀ b, Good n b → b < s →
    ∃ p, Mem V p u ∧ Check n A (read A p) b)
    (calcStep : ∀ b, Good n b → b ≤ s → ∀ x,
      read A g b x ↔ clause A (clip n (pool n A u)) b x) :
    Check n A (read A g) s := by
  have early (b : Idx H k) (gb : Good n b) (l : b < s) :
      ∀ x, read A g b x ↔ pool n A u b x := by
    obtain ⟨p,m,v⟩ := past _ gb l
    have eq : Agree (clip n (read A p)) (clip n (pool n A u)) b := by
      apply clip_agree
      intro j gj d y
      constructor
      · exact fun h => ⟨p,m,v.restrict d.le,h⟩
      rintro ⟨q,_,w,h⟩
      exact (L.coherent v w gj d.le le_rfl y).mpr h
    intro x
    have e := (calcStep b gb l.le x).trans (eq.symm.equiv.trans (v b gb le_rfl x).symm)
    constructor
    · intro h; exact ⟨_,m,v,e.mp h⟩
    rintro ⟨q,_,w,h⟩
    exact e.mpr ((L.coherent v w gb le_rfl le_rfl x).mpr h)
  intro b gb f x
  have q : Agree (clip n (pool n A u)) (clip n (read A g)) b :=
    clip_agree fun j gj l y => (early j gj (l.trans_le f) y).symm
  exact (calcStep b gb f x).trans q.equiv

theorem done_small (P : PairGraph.Defines H A.pair) (D : PairGraph.Defines H (Digit A)) :
    RowRec.Small H (L.Done A) := by
  intro X Γ s t
  let m := Map.fst Γ (id : U → U)
  let n₁ := Map.fst (up Γ (id : U → U)) (id : U → U)
  let r := Map.fst (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let o := Map.fst (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let α := Term.snd Γ (id : U → U)
  let β := Term.snd (up Γ (id : U → U)) (id : U → U)
  let γ := Term.snd (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)
  let δ := Term.snd (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  let ε := Term.snd (up (up (up (up Γ (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)) (id : U → U)
  have q := PacketTower.exists_mem (Term.const G.c) ((L.tick_small (t.comp m) α).and
    (PacketTower.exists_mem (Term.const G.c) ((before_small (n₁.term α) β).and
    (PacketTower.exists_mem (Term.const G.c) ((before_small (r.term β) γ).and
    (PacketTower.atLevel H G.g γ (PacketTower.exists_mem δ
      (check_small P D n (W := fun w : ((((X × U) × U) × U) × U) × U => read A w.2)
        (read_small A ε) (t.comp ((m.trans n₁).trans (r.trans o) |>.trans (Map.fst _ _)))))))))))
  let f : PacketTower.Family V G.c G.g G.last G.L := ⟨G.run,G.rows⟩
  apply q.congr
  intro x
  constructor
  · rintro ⟨y,_,e,i,b,p,j,c,v,a,l,g,mg,w⟩
    change L.tick (s x) = y at e
    subst y
    exact ⟨i,j,⟨b,p,c,v⟩,g,(f.iff (.inl c)).mp l ▸ mg,w⟩
  rintro ⟨i,j,⟨b,p,c,v⟩,g,mg,w⟩
  exact ⟨_,(G.stage _ (L.existsAt _)).2,rfl,i,b,p,j,c,v,_,(f.iff (.inl c)).mpr rfl,g,mg,w⟩

end Schedule

#print axioms Schedule.validate
#print axioms Schedule.done_small
end OmegaY.PTO.Gap.Thin.ParameterRows
