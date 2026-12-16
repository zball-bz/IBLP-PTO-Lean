import YNext.MultiCommute

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)


variable {a b c : Ord B}

def rise (δ : Hull.Gate B) : Exchange B := ⟨δ.val,δ.val,brim B,le_rfl,δ.property.2.le⟩

omit [Dimension B] in
theorem rise_ok : (rise δ).Locus a ↔ a≤δ.val := ⟨le_of_lt_or_eq,fun h => h.lt_or_eq⟩

theorem rise_ready (q : Allows U.owner U.digit) (p : U.owner≤δ.val) :
    (rise δ).Ready U := ⟨rise_ok.mpr p,(q.mono p).2⟩

theorem Under.available (a : Under U s) (b : Lawful m s) (v : U.owner≤δ.val) :
    Available (rise δ) m s :=
  fun _ u => rise_ready (b.valid u) ((Moment.owner_le (a.1 _ u).le).trans v)

theorem Under.present (u : Fits U s) (v : U.owner≤δ.val) : ∃ d, Linked (rise δ) m s d :=
  (u.2.available u.1 v).present u.1

namespace ClosedRead
variable (t : Core δ)
include t

omit [Dimension B] in
theorem split (h₀ : Low δ h) (x : Graph.Pair B.rel h s d) : Low δ s ∧ Low δ d := by
  obtain ⟨_,r,_,b,e⟩ := x
  have z := t.trans h₀ ((e _).mpr (.inr rfl))
  exact ⟨t.trans z ((b _).mpr (.inl rfl)),t.trans z ((b _).mpr (.inr rfl))⟩

omit [Dimension B] in
theorem boxed : Low δ (box s d) ↔ Low δ s ∧ Low δ d :=
  ⟨fun q => split t q (box_spec ..),fun q => t.join q.1 q.2 (box_spec ..)⟩

omit [Dimension B] in
theorem first (q : Low δ h) : Low δ (fst h) := by
  unfold fst pick
  split
  · next p => exact (split t q p.choose_spec.1.choose_spec).1
  exact t.num _

omit [Dimension B] in
theorem second (q : Low δ h) : Low δ (snd h) := by
  unfold snd pick
  split
  · next p => exact (split t q p.choose_spec.1.choose_spec).2
  exact t.num _

omit [Dimension B] in
theorem item (q : Low δ h) (i : B.N) : Low δ (natAt h i) := by
  unfold natAt atObj pick
  split
  · next p => exact (t.lowers q p.choose_spec.1).2
  exact t.num _

omit [Dimension B] in
theorem state_low (q : Low δ h) (i : B.N) : Low δ (state h i) :=
  first t (item t (second t q) i)

omit [Dimension B] in
theorem ask_low (q : Low δ h) (i : B.N) : Low δ (ask h i) :=
  second t (second t (item t (second t q) i))

omit [Dimension B] in
theorem code (a : Ord B) :
    Low δ (ordCode B a) ↔ (rise δ).rev.Locus a := by
  rcases (Canonical.le_height B.H a).lt_or_eq with q|q
  · rw [code_ord_small q,boxed t,t.ordinal]
    exact ⟨fun h => .inl h.2,fun h => ⟨t.num _,h.resolve_right q.ne⟩⟩
  change a=brim B at q
  rw [q,code_top,boxed t]
  exact iff_of_true ⟨t.num _,t.num _⟩ (.inr rfl)


omit [Dimension B] in
theorem stored (k : ℕ) (f : Fin k→Ord B) :
    Low δ (tuple B k f) ↔ ∀ i, f i<δ.val ∨ f i=brim B := by
  induction k with
  | zero =>
    rw [tuple]
    exact iff_of_true (t.num _) (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [tuple,boxed t,code t,ih]
    exact ⟨fun ⟨x,q⟩ => Fin.cases x q,fun h => ⟨h 0,fun i => h i.succ⟩⟩

theorem label (U : Moment B (m+1)) :
    Low δ (packet U) ↔ (rise δ).rev.Ready U := by
  rw [packet,boxed t,boxed t,boxed t,code t,stored t]
  exact ⟨fun h => ⟨h.1.1,h.2.1⟩,fun h => ⟨⟨h.1,t.num _⟩,h.2,t.num _⟩⟩

theorem mobilize (q : Low δ s) (a : Framed m s) : Available (rise δ).rev m s := by
  intro i b
  exact (label t _).mp (t.lowers (second t q) (a.2.value b)).2

end ClosedRead

theorem framed_low (t : Rich δ) (a : Lawful m s) :
    Low δ s ↔ Available (rise δ).rev m s := by
  refine ⟨fun q => ClosedRead.mobilize t.toCore q a.framed,fun h => ?_⟩
  have b := a.framed.2.low t (k:=B.A.raw.S (tip B.A (sheet s)))
    (fun i l => (lt_next B.A _ _).mpr (a.stem.max _ l))
  have q := b.mpr (fun i l => (ClosedRead.label t.toCore _).mpr (h _ l))
  have e : Low δ (plate (sheet s) (snd s)) :=
    (ClosedRead.boxed t.toCore).mpr ⟨t.num _,q⟩
  exact a.framed.1.symm ▸ e

theorem Linked.low (q : Linked (rise δ) m s d) (t : Rich δ) (a : Lawful m s) : Low δ d :=
  (framed_low t (q.lawful a)).mpr q.rev.ready

theorem low_present (t : Core δ) (a : Lawful m s) (q : Low δ s) :
    ∃ d, Linked (rise δ) m d s := by
  obtain ⟨d,p⟩ := (ClosedRead.mobilize t q a.framed).present a
  exact ⟨d,p.rev⟩

#print axioms framed_low
#print axioms low_present
end
end YNext.Inside.Language.Multi
