import YNext.GameCommuting

/-! Low readout of arbitrary old codes. Even malformed entries
return low values because every default is an old natural number. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B} {a b c : Ord B}

open Hull (Low Rich Core)


def rise (δ : Hull.Gate B) : Exchange B := ⟨δ.val,δ.val,brim B,le_rfl,δ.property.2.le⟩

theorem rise_ok : (rise δ).Locus a ↔ a≤δ.val := ⟨le_of_lt_or_eq,fun h => h.lt_or_eq⟩

theorem rise_ready : (rise δ).Ready U ↔ U.owner≤δ.val :=
  ⟨fun h => rise_ok.mp h.1,fun l => ⟨rise_ok.mpr l,rise_ok.mpr (U.below.trans l)⟩⟩

theorem Under.available (a : Under U s) (v : U.owner≤δ.val) : Available (rise δ) m s :=
  fun _ u => rise_ready.mpr ((Moment.owner_le (a.1 _ u).le).trans v)

theorem Under.present (u : Fits U s) (v : U.owner≤δ.val) : ∃ d, Linked (rise δ) m s d :=
  (u.2.available v).present u.1

namespace ClosedRead
variable (t : Core δ)
include t

theorem split (h₀ : Low δ h) (x : Graph.Pair B.rel h s d) : Low δ s ∧ Low δ d := by
  obtain ⟨_,r,_,b,e⟩ := x
  have z := t.trans h₀ ((e _).mpr (.inr rfl))
  exact ⟨t.trans z ((b _).mpr (.inl rfl)),t.trans z ((b _).mpr (.inr rfl))⟩

theorem boxed : Low δ (box s d) ↔ Low δ s ∧ Low δ d :=
  ⟨fun q => split t q (box_spec ..),fun q => t.join q.1 q.2 (box_spec ..)⟩

theorem first (q : Low δ h) : Low δ (fst h) := by
  unfold fst pick
  split
  · next p => exact (split t q p.choose_spec.1.choose_spec).1
  exact t.num _

theorem second (q : Low δ h) : Low δ (snd h) := by
  unfold snd pick
  split
  · next p => exact (split t q p.choose_spec.1.choose_spec).2
  exact t.num _

theorem item (q : Low δ h) (i : B.N) : Low δ (natAt h i) := by
  unfold natAt atObj pick
  split
  · next p => exact (t.lowers q p.choose_spec.1).2
  exact t.num _

theorem state_low (q : Low δ h) (i : B.N) : Low δ (state h i) :=
  first t (item t (second t q) i)

theorem ask_low (q : Low δ h) (i : B.N) : Low δ (ask h i) :=
  second t (second t (item t (second t q) i))

theorem code (a : Ord B) :
    Low δ (ordCode B a) ↔ (rise δ).rev.Locus a := by
  rcases (Canonical.le_height B.H a).lt_or_eq with q|q
  · rw [code_ord_small q,boxed t,t.ordinal]
    exact ⟨fun h => .inl h.2,fun h => ⟨t.num _,h.resolve_right q.ne⟩⟩
  change a=brim B at q
  rw [q,code_top,boxed t]
  exact iff_of_true ⟨t.num _,t.num _⟩ (.inr rfl)

theorem label (U : Moment B (m+1)) :
    Low δ (packet U) ↔ (rise δ).rev.Ready U := by
  rw [packet,boxed t,boxed t,boxed t,code t,code t]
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
end YNext.Inside.Language
