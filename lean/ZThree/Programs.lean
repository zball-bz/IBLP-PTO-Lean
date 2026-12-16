import ZThree.Search

/-! All Raw program symbols are read correctly at *every* numerical
argument, not only on standard numerals. This connects concrete
arithmetical predicates, including actual diagram expansion, to
bounded set formulas in the interpretation.
-/
namespace GapStudy.ThreeSort.Local.Obj.ProgramRead
open Function Space OneY.PairPTO.ACA OneY.PairPTO.Calibration
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {R S : Obj D → Obj D → Prop} {c d : Nat.Partrec.Code}

def Left (x y : Obj D) := ∃ u, Here u ∧ pack y u x
def Right (x y : Obj D) := ∃ u, Here u ∧ pack u y x

theorem left (n : Numerical W) : Reads W .left Left := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m z v
    exact plain_pack n (m.pull k) v (m.pull h)
  intro i j
  let B := D.B.ar.raw
  rw [B.left_eq]
  constructor
  · rintro ⟨u,p,q⟩
    obtain ⟨x,rfl⟩ := (numbers _).mp p
    obtain rfl := (pack_eq _ _ _ _).mp q
    exact (B.left_pair _ _).symm
  rintro rfl
  exact ⟨_,nat_mem _ (B.right i),(pack_eq _ _ _ _).mpr (B.pair_unpair i)⟩

theorem right (n : Numerical W) : Reads W .right Right := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m z v
    exact plain_pack n v (m.pull k) (m.pull h)
  intro i j
  let B := D.B.ar.raw
  rw [B.right_eq]
  constructor
  · rintro ⟨u,p,q⟩
    obtain ⟨x,rfl⟩ := (numbers _).mp p
    obtain rfl := (pack_eq _ _ _ _).mp q
    exact (B.right_pair _ _).symm
  rintro rfl
  exact ⟨_,nat_mem _ (B.left i),(pack_eq _ _ _ _).mpr (B.pair_unpair i)⟩

def Combine (R S : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ u, Here u ∧ ∃ v, Here v ∧ R x u ∧ S x v ∧ pack u v y

theorem combine (n : Numerical W) (p : Reads W c R) (q : Reads W d S) :
    Reads W (.pair c d) (Combine R S) := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m u t
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Z κ ρ l v r
    let e := m.trans l
    have a := e.pull h
    have b := l.pull t
    exact (p.low a b).and ((q.low a r).and (plain_pack n b r (e.pull k)))
  intro i j
  rw [D.B.ar.raw.pair_eq]
  constructor
  · rintro ⟨u,m,v,l,h,k,t⟩
    obtain ⟨a,rfl⟩ := (numbers _).mp m
    obtain ⟨b,rfl⟩ := (numbers _).mp l
    exact ⟨_,_,(p.eval _ _).mp h,(q.eval _ _).mp k,((pack_eq _ _ _ _).mp t).symm⟩
  rintro ⟨u,v,h,k,rfl⟩
  exact ⟨_,nat_mem _ u,_,nat_mem _ v,(p.eval _ _).mpr h,(q.eval _ _).mpr k,
    (pack_eq _ _ _ _).mpr rfl⟩

def Compose (R S : Obj D → Obj D → Prop) (x y : Obj D) :=
  ∃ z, Here z ∧ S x z ∧ R z y

theorem compose (n : Numerical W) (p : Reads W c R) (q : Reads W d S) :
    Reads W (.comp c d) (Compose R S) := by
  constructor
  · intro X τ x y h k
    refine Plain.existsPart false (Mark.const n.omega) ?_
    intro Y υ π m z t
    exact (q.low (m.pull h) t).and (p.low t (m.pull k))
  intro x y
  rw [D.B.ar.raw.comp_eq]
  constructor
  · rintro ⟨z,m,h,t⟩
    obtain ⟨i,rfl⟩ := (numbers _).mp m
    exact ⟨i,(q.eval _ _).mp h,(p.eval _ _).mp t⟩
  rintro ⟨i,h,t⟩
  exact ⟨_,nat_mem _ i,(q.eval _ _).mpr h,(p.eval _ _).mpr t⟩

theorem programs (n : Numerical W) (c : Nat.Partrec.Code) : ∃ R, Reads W c R := by
  induction c with
  | zero =>
    refine ⟨fun _ y => y=natObj D D.B.zero,
      ⟨fun _ _ _ _ _ y => Plain.eq y (Mark.const n.zero),?_⟩⟩
    intro i j
    exact (nat_inj D).eq_iff.trans (D.B.ar.raw.zero_eq i j).symm
  | succ =>
    exact ⟨Prev,prev_low,fun i j => (numeral_next D i j).trans
      (eq_comm.trans (D.B.ar.raw.succ_eq _ _).symm)⟩
  | left => exact ⟨_,left n⟩
  | right => exact ⟨_,right n⟩
  | pair _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,combine n h k⟩
  | comp _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,compose n h k⟩
  | prec _ _ ih jh =>
    obtain ⟨_,h⟩ := ih
    obtain ⟨_,k⟩ := jh
    exact ⟨_,prec n h k⟩
  | rfind' _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,search n h⟩

theorem relation (n : Numerical W) (c : Nat.Partrec.Code) :
    ∃ R : Obj D → Obj D → Prop, LocalRelation W R ∧
      ∀ i j, R (natObj D i) (natObj D j) ↔ M.pred (indexOf c) i j := by
  obtain ⟨S,h⟩ := programs n c
  exact ⟨fun x y => Inputs S x y (natObj D D.B.one),
    fun _ _ _ _ a b => input_test n h.low a b
      (Mark.const (Scope.down n.omega (nat_mem _ _))),fun i j =>
      (h.input i j _).trans (D.B.ar.raw.test c i j).symm⟩

#print axioms programs
#print axioms relation
end GapStudy.ThreeSort.Local.Obj.ProgramRead
