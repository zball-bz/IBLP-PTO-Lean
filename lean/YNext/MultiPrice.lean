import YNext.MultiPairStep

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
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}


/-! A leading segment of small coordinates followed by r top symbols.
Changing the first top to the closure height consumes only one of
these symbols, leaving all strictly earlier small keys in place. -/
def Reserve (A : Key B) (r : ℕ) :=
  r≤dim B ∧ ∀ i : Fin (dim B), dim B≤ i.val+r → ofLex A i=brim B

structure Lowers (δ : Hull.Gate B) (A C : Key B) : Prop where
  less : C<A
  before : Allows (brim B) A
  after : Allows (brim B) C
  preserves : ∀ W : Key B, Allows δ.val W → W<A → W<C

def atTop (b : Fin (m+1)) (A : Key B) (j : Fin 3) : Moment B (m+1) :=
  ⟨brim B,b,A,j⟩

def crown (B : Case n) [Dimension B] (b : Fin (m+1)) (c : Fin 3) : Moment B (m+1) :=
  atTop b (high B) c

theorem crown_origin (B : Case n) [Dimension B] (m : ℕ) :
    Origin (crown (m:=m) B 0 0) := ⟨rfl,rfl,rfl⟩

theorem next_top (b : Fin (m+1)) (A : Key B) : Adj (atTop b A 0) (atTop b A 1) :=
  ⟨rfl,.inr ⟨rfl,rfl,rfl⟩⟩

theorem crown_next (B : Case n) [Dimension B] (b : Fin (m+1)) :
    Adj (crown B b 0) (crown B b 1) := next_top _ _

theorem Reserve.full (B : Case n) [Dimension B] : Reserve (high B) (dim B) :=
  ⟨le_rfl,fun _ _ => rfl⟩

theorem Reserve.restrict (p : Reserve A d₀) {k : ℕ} (l : k≤d₀) : Reserve A k :=
  ⟨l.trans p.1,fun i h => p.2 i (h.trans (Nat.add_le_add_left l _))⟩

theorem Reserve.next (p : Reserve A (d₀+1)) (u : Allows δ.val A) :
    ∃ C, Lowers δ A C ∧ Reserve C d₀ := by
  let I := {j : Fin (dim B) | ofLex A j=brim B}
  have bound := p.1
  let j : Fin (dim B) := ⟨dim B-(d₀+1),by omega⟩
  have h : I.Nonempty := ⟨j,p.2 j (by unfold j;dsimp;omega)⟩
  let k := wellFounded_lt.min I h
  have tip : ofLex A k=brim B := wellFounded_lt.min_mem I h
  have early (i) (e : i<k) : ofLex A i<δ.val :=
    (u.2 i).resolve_right (fun b => wellFounded_lt.not_lt_min I (show i∈I from b) e)
  have limit : k.val≤dim B-(d₀+1) := by
    have v : j∈I := p.2 j (by unfold j;dsimp;omega)
    exact show k≤j from not_lt.mp (wellFounded_lt.not_lt_min I v)
  have high_at (i) (t : k≤ i) : ofLex A i=brim B :=
    le_antisymm (Canonical.le_height _ _) (tip.symm.trans_le (u.1 t))
  let C : Key B := toLex (fun i => if i=k then δ.val else ofLex A i)
  have head : ofLex C k=δ.val := if_pos rfl
  have keep (i) (e : i≠k) : ofLex C i=ofLex A i := if_neg e
  have valid : Allows (brim B) C := by
    refine ⟨?_,fun i => (Canonical.le_height B.H _).lt_or_eq⟩
    intro i l e
    by_cases x : i=k
    · subst i;rw [head]
      rcases e.eq_or_lt with rfl|e
      · rw [head]
      rw [keep _ e.ne',high_at _ e.le];exact δ.property.2.le
    rw [keep _ x]
    by_cases y : l=k
    · subst l;rw [head];exact (early _ (lt_of_le_of_ne e x)).le
    rw [keep _ y];exact u.1 e
  refine ⟨C,⟨⟨k,fun i t => keep _ t.ne,head.trans_lt (δ.property.2.trans_eq tip.symm)⟩,
    u.mono δ.property.2.le,valid,?_⟩,Nat.le_of_succ_le bound,?_⟩
  · rintro W a ⟨i,b,c⟩
    have e : i≤k := by
      by_contra! l
      have x : brim B≤ofLex W i := (tip.symm.trans (b _ l).symm).trans_le (a.1 l.le)
      exact c.not_ge ((Canonical.le_height _ _).trans x)
    refine ⟨i,fun s z => (b _ z).trans (keep _ (z.trans_le e).ne).symm,?_⟩
    change ofLex W i<ofLex A i at c
    change ofLex W i<ofLex C i
    rcases e.eq_or_lt with rfl|e
    · rw [tip] at c
      rw [head]
      exact (a.2 _).resolve_right c.ne
    rw [keep _ e.ne];exact c
  intro i e
  have h : k< i := Fin.lt_def.mpr (by omega)
  rw [keep _ h.ne',high_at _ h.le]

#print axioms Reserve.next
end
end YNext.Inside.Language.Multi
