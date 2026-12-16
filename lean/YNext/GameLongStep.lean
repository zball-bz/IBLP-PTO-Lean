import YNext.GameTwo

/-! The 02 long row resets to slot zero. Its physical tableau is
still the original three-point row. We specialize the verified
append and reassembly lemmas to precisely this slot. -/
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
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m}

variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}

open Hull (Core Low Rich)
variable {δ : Hull.Gate B}

variable {n₀ p₀ q₀ : B.N}


open scoped Arith.Moves in
def longRow (A : World) (s i : A.N) := addRow A s (threeRow A s i) 0 0 0 0

theorem longRow_def : Arith.DefBinary longRow :=
  fun _ _ _ h t => addRow_def h (threeRow_def h t) zero_def zero_def zero_def zero_def

theorem view_longRow (p : Number B Γ x) (q : Number B Γ y) :
    Number B Γ (fun z => longRow B.A (x z) (y z)) := binary longRow_def p q

theorem long_silent (x : Triple B.A i j) : Silent B.A i (longRow B.A i j) := by
  have e := three_read B.A j (tip B.A i) (nxt B.A i)
  apply full_refs x.live e.1 x.reach e.2.2.2.1
  · intro b h l
    rcases (three_member ..).mp h with rfl|rfl|rfl
    · exact x.edge.left
    · exact x.edge.right
    exact (l.false).elim
  · exact .inl rfl
  · exact fun _ => rfl
  exact fun h => (x.cold h).elim

theorem long_transfer (x : Triple B.A i j) (g : Gate B.A k (longRow B.A i j))
    (v : Receipt B.A i k r) :
    done B.A k (Arith.size B.A (append B.A (raw B.A i) (threeRow B.A i j)))=
      append B.A (raw B.A r) (threeRow B.A r (φ B.A k j)) := by
  have b := added x.live (threeRow B.A i j) 0 0 0 0
  have e := plain_three B.A k (nxt B.A i) j (tip B.A i) v.verified v.cap (g.more b)
    (g.atFirst b (three_read ..).1)
  rw [append_size]
  rw [←v.rows,←v.endLine,←v.cold x.cold] at e
  exact e

theorem long_receive (x : Triple B.A i j) (g : Gate B.A k (longRow B.A i j))
    (v : Receipt B.A i k r) (b : Blue B.A i k r) :
    Triple B.A r (φ B.A k j) := by
  have w := added x.live (threeRow B.A i j) 0 0 0 0
  have f := b _ x.edge.right ((zero_bound _ _).trans_lt x.edge.lt)
    (x.slot.trans_ne (pos_one B.A).ne')
  refine ⟨v.out,?_,mt v.tipHot.mp x.cold,?_,?_⟩
  · rw [v.cold x.cold];exact (v.icon x.edge.right).slot.trans x.slot
  · rw [v.cold x.cold];exact v.single x.edge f
  rw [←long_transfer x g v,append_size]
  exact v.verified.done v.cap (g.more w)

theorem long_step (x : Triple B.A i j) (g : Gate B.A k (longRow B.A i j))
    (v : Receipt B.A i k r) (b : Blue B.A i k r)
    (q : Supply B.A k (longRow B.A i j) p₀) (l : LowCopy B.A k i p₀ r) :
    Step B.A (longRow B.A i j) k p₀ (longRow B.A r (φ B.A k j)) :=
  let t := long_receive x g v b
  copied_silent (long_silent x) (long_silent t) (added x.live _ _ _ _ _) (added t.live _ _ _ _ _)
    v g q l (long_transfer x g v)

#print axioms long_step
end
end YNext.Inside.Language
