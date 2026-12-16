import ZThree.GammaTransport

/-!
A marker may lie outside the hull. A simultaneous witnessing
request handles that case: the witness must meet the whole finite
constraint at a single condition, together with its actual gamma
membership at that rank.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Function Space Clock
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G g z : Obj D} {φ ψ : Query}
    {X : Type} {τ : Input D X} {b i x d : X → Obj D}

def RowValue (A : Space D) (g b i d p : Obj D) :=
  InRank A b i ∧ Read g (pair b i) d p

def Candidate (W : Scope D) (K A : Space D) (P G g : Obj D)
    (ψ : Query) (b i x d p : Obj D) :=
  before d b ∧ RowValue A g b i d p ∧
  ψ.Below P (level A) b (BoundedSymbols W K A G g b i) (values i x d) p

def Recognized (W : Scope D) (K A : Space D) (G g : Obj D) (ψ : Query)
    (t b i x d p : Obj D) :=
  before d b ∧ RowValue A g b i d p ∧
  ψ.Restricted t b (BoundedSymbols W K A G g b i) (values i x d) p

omit [OrderedBasis D] in
theorem marked_values (a : Mark W τ i) (u : Mark W τ x) (v : Mark W τ d) :
    Marked W τ (fun w => values (i w) (x w) (d w)) := by
  intro j
  dsimp only [values]
  split_ifs <;> assumption

namespace Panel
variable (H : Panel W K A P G φ g z)
include H

theorem row_stable (b i d : Obj D) : Regular P (RowValue A g b i d) := by
  by_cases k : InRank A b i
  · have v := H.rows.stable H.toGauge H.upper (ordinal_ord _) H.stored _ (mem_clock.mpr k)
    exact (const_regular P _).conj (regular_read v d)
  exact (const_regular _ False).congr fun _ _ => iff_of_false id fun m => k m.1

theorem row_assertion (a : Mark W τ b) (u : Mark W τ i) (v : Mark W τ d)
    (k : Track W (level A) τ) :
    Assertion W (level A) (omegaObj D) P τ (fun x => RowValue A g (b x) (i x) (d x))
      (fun _ x => RowValue A g (b x) (i x) (d x)) :=
  Assertion.atom H.setup H.force.has H.positions k
    ((H.flag a.fst u.fst).and
      (access_plain (Mark.const H.stored) a.fst u.fst v.fst (Mark.snd _ _)))
    (fun _ _ => H.row_stable _ _ _)

theorem candidate_assertion (a : Mark W τ b) (u : Mark W τ i) (v : Mark W τ x)
    (h : Mark W τ d) (k : Track W (level A) τ) (ψ : Query) :
    Assertion W (level A) (omegaObj D) P τ
      (fun w => Candidate W K A P G g ψ (b w) (i w) (x w) (d w))
      (fun t w => Recognized W K A G g ψ t (b w) (i w) (x w) (d w)) :=
  (Assertion.constant H.setup (Plain.before h a) P).and H.setup
    ((H.row_assertion a u h k).and H.setup
      (H.assertion_below a u k (marked_values u v h) ψ))

end Panel

def FoundIn (W : Scope D) (K A : Space D) (P G g : Obj D) (ψ : Query)
    (t p b i x : Obj D) :=
  ∀ q, Stronger P p q → ∀ r, Stronger P q r →
    (∃ y, mem y (level A) ∧ Candidate W K A P G g ψ b i x y r) →
      ∃ y, mem y t ∧ Recognized W K A G g ψ t b i x y q

theorem Panel.found (H : Panel W K A P G φ g z)
    (a : Mark W τ b) (u : Mark W τ i) (v : Mark W τ x)
    (k : Track W (level A) τ) (ψ : Query) :
    Achievable W (level A) (omegaObj D) P (fun t p => ∀ w, WithinSet t τ w →
      FoundIn W K A P G g ψ t p (b w) (i w) (x w)) := by
  have c := H.candidate_assertion a.fst u.fst v.fst (Mark.snd _ _) (k.up H.setup) ψ
  have d := c.ex H.setup H.force.has H.positions k
  refine d.ready.weaken ?_
  intro t _ e p _ h w f q l r m y
  have z := Decision.and_dense (H:=fun j => Candidate W K A P G g ψ (b w) (i w) (x w) j)
    (A:=fun j => mem j (level A)) P (fun j b => (c.stable (w,j) ((f.up e).bind b)).keep)
  exact (h _ f _ l _ m).mp (z.pos m.1 y)

def FindAll (W : Scope D) (K A : Space D) (P G g : Obj D) (ψ : Query) (t p : Obj D) :=
  ∀ b i x, (mem b t ∨ b=ordinal A) → mem i t → mem x t → FoundIn W K A P G g ψ t p b i x

theorem Panel.search (H : Panel W K A P G φ g z) (ψ : Query) :
    Achievable W (level A) (omegaObj D) P (FindAll W K A P G g ψ) := by
  let τ := TwoArgs D
  let u := Mark.left (D:=D) W
  let v := Mark.right (D:=D) W
  have k := Track.two H.setup
  have a := H.found (Mark.const H.upper) u v k ψ
  have b := H.found (Mark.snd W τ) u.fst v.fst (k.up H.setup) ψ
  refine (a.and H.setup b).weaken ?_
  rintro t _ _ p _ ⟨d,q⟩ x i j (m|rfl) r s
  · exact q _ ((in_two r s).bind m)
  exact d _ (in_two r s)

#print axioms Panel.search
end GapStudy.ThreeSort.Local.Obj
