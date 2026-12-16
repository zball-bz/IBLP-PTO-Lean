import GapNext.IterateAccept

/-! The universal order is parameterized by a finite specification. The number encoding and the bounded computation predicate are shared with the two-block construction. -/
namespace GapStudy.GapNext.Iterate.Spec
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
open Ceiling
open Ceiling.Universal (hit hit_pr S length entry entry_pr digit value_digit edge)
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}

noncomputable section
variable (T : Spec)

def trace (e x y w : ℕ) :=
  hit T.index e e w.unpair.1 ∧
  hit e.unpair.1 x x w.unpair.2.unpair.1 ∧
  hit e.unpair.1 y y w.unpair.2.unpair.2.unpair.1 ∧
  hit e.unpair.2 x y w.unpair.2.unpair.2.unpair.2

theorem trace_sound (h : T.trace e x y w) :
    standard T.index e e ∧ Numeric.Edge Raw.standardModel e x y := by
  rw [Standard.decode]
  exact ⟨⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2.1⟩,⟨_,h.2.2.2⟩⟩

theorem trace_exists (p : standard T.index e e)
    (h : Numeric.Edge Raw.standardModel e x y) : ∃ w, T.trace e x y w := by
  rw [Standard.decode] at h
  obtain ⟨⟨a,m⟩,⟨b,l⟩,⟨c,t⟩⟩ := h
  obtain ⟨d,u⟩ := p
  exact ⟨Nat.pair d (Nat.pair a (Nat.pair b c)),by
    simp only [trace,Nat.unpair_pair];exact ⟨u,m,l,t⟩⟩

def valid (z : ℕ) :=
  ∀ i, i<length z → i+1<length z →
    T.trace (entry z 0).unpair.1 (entry z (i+1)).unpair.2 (entry z i).unpair.2
      (entry z (length z+i))

variable {X : Type} [Primcodable X] {q a v r : X → ℕ}

theorem trace_pr (h : Primrec q) (x : Primrec a) (y : Primrec v) (t : Primrec r) :
    PrimrecPred (fun z => T.trace (q z) (a z) (v z) (r z)) := by
  have d := Primrec.fst.comp (Primrec.unpair.comp h)
  have c := Primrec.snd.comp (Primrec.unpair.comp h)
  have p := Primrec.unpair.comp t
  have k := Primrec.unpair.comp (Primrec.snd.comp p)
  have l := Primrec.unpair.comp (Primrec.snd.comp k)
  exact (hit_pr (Primrec.const _) h h (Primrec.fst.comp p)).and
    ((hit_pr d x x (Primrec.fst.comp k)).and ((hit_pr d y y (Primrec.fst.comp l)).and
    (hit_pr c x y (Primrec.snd.comp l))))

theorem valid_pr : PrimrecPred T.valid := by
  have l : Primrec length := Primrec.fst.comp Primrec.unpair
  unfold valid
  apply Checker.Gate.forall_pr l
  have a := Primrec.fst (α:=ℕ) (β:=ℕ)
  have z := Primrec.snd (α:=ℕ) (β:=ℕ)
  have b := l.comp z
  have t := Primrec.succ.comp a
  have h := T.trace_pr
    (Primrec.fst.comp (Primrec.unpair.comp (Universal.entry_pr.comp z (Primrec.const 0))))
    (Primrec.snd.comp (Primrec.unpair.comp (Universal.entry_pr.comp z t)))
    (Primrec.snd.comp (Primrec.unpair.comp (Universal.entry_pr.comp z a)))
    (Universal.entry_pr.comp z (Primrec.nat_add.comp b a))
  exact ((Primrec.nat_lt.comp t b).and h.not).not.of_eq fun _ => by simp

#print axioms valid_pr
end
end GapStudy.GapNext.Iterate.Spec
