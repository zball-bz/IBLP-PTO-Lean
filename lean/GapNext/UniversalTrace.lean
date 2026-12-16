import GapNext.WitnessSound

/-! One finite string carries a request in its first visible digit. A hidden strip after the visible string certifies the request and the individual comparisons, so no unbounded search occurs in the comparison of nodes. -/
namespace GapStudy.GapNext.Ceiling.Universal
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function Geo Ordinal
open Nat.Partrec (Code)
open scoped Classical
variable {N : Type} {W : ℕ → N → N → Prop}
  {i j k e n b x y z u v w : ℕ} {f g : ℕ → ℕ}


noncomputable section

def hit (i x y t : ℕ) :=
  Code.evaln t (Denumerable.ofNat Code i) (Nat.pair x y) = some 1

theorem holds : standard i x y ↔ ∃ t, hit i x y t := Iff.rfl

def trace (e x y w : ℕ) :=
  hit Checker.index e e w.unpair.1 ∧
  hit e.unpair.1 x x w.unpair.2.unpair.1 ∧
  hit e.unpair.1 y y w.unpair.2.unpair.2.unpair.1 ∧
  hit e.unpair.2 x y w.unpair.2.unpair.2.unpair.2

theorem trace_sound (h : trace e x y w) :
    standard Checker.index e e ∧ Numeric.Edge Raw.standardModel e x y := by
  rw [Standard.decode]
  exact ⟨⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2.1⟩,⟨_,h.2.2.2⟩⟩

theorem trace_exists (p : standard Checker.index e e)
    (h : Numeric.Edge Raw.standardModel e x y) : ∃ w, trace e x y w := by
  rw [Standard.decode] at h
  obtain ⟨⟨a,m⟩,⟨b,l⟩,⟨c,t⟩⟩ := h
  obtain ⟨d,u⟩ := p
  exact ⟨Nat.pair d (Nat.pair a (Nat.pair b c)),by
    simp only [trace,Nat.unpair_pair];exact ⟨u,m,l,t⟩⟩

abbrev S := RawModel.standardModel
abbrev length := Raw.len S
abbrev entry := Raw.digit S

def valid (z : ℕ) :=
  ∀ i, i<length z → i+1<length z →
    trace (entry z 0).unpair.1 (entry z (i+1)).unpair.2 (entry z i).unpair.2
      (entry z (length z+i))

variable {X : Type} [Primcodable X] {q a v r : X → ℕ}

theorem entry_pr : Primrec₂ entry := by
  have t : Primrec₂ Checker.tails := Primrec.nat_rec (g:=fun _ (p : ℕ × ℕ) => p.2.unpair.2)
    Primrec.id ((Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.snd))).to₂)
  have p : Primrec (fun z : ℕ × ℕ => z.1.unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)
  refine Primrec₂.of_eq ((Primrec.fst.comp (Primrec.unpair.comp (t.comp p Primrec.snd))).to₂) ?_
  exact fun _ _ => (Checker.lookup_std _ _).symm

theorem hit_pr (h : Primrec q) (x : Primrec a) (y : Primrec v) (t : Primrec r) :
    PrimrecPred (fun z => hit (q z) (a z) (v z) (r z)) :=
  standard_test.comp ((h.pair (x.pair y)).pair t)

theorem trace_pr (h : Primrec q) (x : Primrec a) (y : Primrec v) (t : Primrec r) :
    PrimrecPred (fun z => trace (q z) (a z) (v z) (r z)) := by
  have d := Primrec.fst.comp (Primrec.unpair.comp h)
  have c := Primrec.snd.comp (Primrec.unpair.comp h)
  have p := Primrec.unpair.comp t
  have k := Primrec.unpair.comp (Primrec.snd.comp p)
  have l := Primrec.unpair.comp (Primrec.snd.comp k)
  exact (hit_pr (Primrec.const _) h h (Primrec.fst.comp p)).and
    ((hit_pr d x x (Primrec.fst.comp k)).and ((hit_pr d y y (Primrec.fst.comp l)).and
    (hit_pr c x y (Primrec.snd.comp l))))

theorem valid_pr : PrimrecPred valid := by
  have l : Primrec length := Primrec.fst.comp Primrec.unpair
  unfold valid
  apply Checker.Gate.forall_pr l
  have a := Primrec.fst (α:=ℕ) (β:=ℕ)
  have z := Primrec.snd (α:=ℕ) (β:=ℕ)
  have b := l.comp z
  have t := Primrec.succ.comp a
  have h := trace_pr
    (Primrec.fst.comp (Primrec.unpair.comp (entry_pr.comp z (Primrec.const 0))))
    (Primrec.snd.comp (Primrec.unpair.comp (entry_pr.comp z t)))
    (Primrec.snd.comp (Primrec.unpair.comp (entry_pr.comp z a)))
    (entry_pr.comp z (Primrec.nat_add.comp b a))
  exact ((Primrec.nat_lt.comp t b).and h.not).not.of_eq fun _ => by simp

#print axioms valid_pr
end
end GapStudy.GapNext.Ceiling.Universal
