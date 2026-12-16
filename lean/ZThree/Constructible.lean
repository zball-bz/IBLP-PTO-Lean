import ZThree.OldNumbers

/-!
Closure of the canonical real class under the actual pairing
used by the new relation codes. The computation is uniform for
the ambient numerical sort as well as the inner constructible one.
-/
namespace GapStudy.ThreeSort.Local.Ground
open OmegaY.PTO.Gap OmegaY.PTO.Gap.SetTree SetTree.Build
open GapStudy.ThreeSort.Inner
variable {M : Model} (B : Ground M) {x y z : M.R} {X : Type} {Γ : Local.Ctx M X}

theorem constructible {P : Obj B.ar → Prop} (s : Relative.Unary P)
    (h : ∀ i, M.lower i x ↔ P (num B.ar i)) : B.C x := by
  obtain ⟨v,l,g⟩ := Relative.Unary.separate s (omega_L _)
  have e : B.asSet x = v :=
    (B.real_eq x v).mpr ⟨fun _ m => ((g _).mp m).1,
      fun i => (g _).trans ((and_iff_right (Count.is_num _ _)).trans (h i).symm)⟩
  rw [C,e];exact l

noncomputable def numeral (i : M.N) : M.R := (B.low.singles.nums i).choose

theorem numeral_mem (i n : M.N) : M.lower n (B.numeral i) ↔ n = i :=
  (B.low.singles.nums i).choose_spec n

theorem numeral_inj : Function.Injective B.numeral := by
  intro i j h
  exact (B.numeral_mem j i).mp (h ▸ (B.numeral_mem i i).mpr rfl)

theorem numeral_def {n : X → M.N} {r : X → M.R} (p : Term Γ.num n) (q : Term Γ.real r) :
    Simple Γ (fun x => B.numeral (n x) = r x) := by
  refine (Local.allN (R:=fun x i => i = n x ↔ M.lower i (r x)) ?_).congr ?_
  · intro Y Δ π m i t
    exact (Simple.eq t (m.num p)).iff (Simple.mem t (m.real q))
  intro x
  exact ⟨fun h => M.real_ext fun i => (B.numeral_mem _ _).trans (h i),
    fun e i => by rw [← e]; exact (B.numeral_mem _ _).symm⟩

theorem c_num (i : M.N) : B.C (B.numeral i) := by
  refine B.constructible (P:=fun z => z = num B.ar i)
    (fun t => Relative.Def.eq t (Relative.Term.const (num_L _ _))) ?_
  exact fun n => (B.numeral_mem i n).trans (SetTree.injective _).eq_iff.symm

def slot (x : M.R) (a : M.N) (z : Obj B.ar) :=
  ∃ u, mem u (B.asSet x) ∧ Count.pair (num B.ar a) u z

theorem slot_def (s : B.C x) (a : M.N) : Relative.Unary (B.slot x a) := by
  intro X Γ z h
  exact Relative.exMem (Relative.Term.const s) fun _ m _ y =>
    Count.pair_def (Relative.Term.const (num_L _ _)) y (h.comp m)

theorem slot_read (x : M.R) (a i : M.N) :
    B.slot x a (num B.ar i) ↔ ∃ n, B.pack a n = i ∧ M.lower n x := by
  constructor
  · rintro ⟨u,m,h⟩
    obtain ⟨n,rfl⟩ := (numbers _ _).mp (B.real_sub x u m)
    exact ⟨n,(Count.pair_eq _ _ _ _).mp h,(B.read_mem _ _).mp m⟩
  rintro ⟨n,h,m⟩
  exact ⟨_,(B.read_mem _ _).mpr m,(Count.pair_eq _ _ _ _).mpr h⟩

theorem c_pair (p : B.C x) (q : B.C y) : B.C (B.pair x y) := by
  refine B.constructible (P:=fun z => B.slot x B.zero z ∨ B.slot y B.one z)
    (fun t => (B.slot_def p _ t).or (B.slot_def q _ t)) ?_
  intro i
  rw [B.slot_read,B.slot_read]
  exact B.read _ _ _

theorem c_row (p : B.C x) (a : M.N) (h : ∀ i, M.lower i y ↔ M.lower (B.pack a i) x) :
    B.C y := by
  let R := fun z => ∃ u, mem u (B.asSet x) ∧ Count.pair (num B.ar a) z u
  have e : Relative.Unary R := by
    intro X Γ z t
    exact Relative.exMem (Relative.Term.const p) fun _ m _ u =>
      Count.pair_def (Relative.Term.const (num_L _ _)) (t.comp m) u
  refine B.constructible e fun i => (h i).trans ?_
  constructor
  · intro m
    exact ⟨_,(B.read_mem _ _).mpr m,(Count.pair_eq _ _ _ _).mpr rfl⟩
  rintro ⟨u,m,s⟩
  obtain ⟨j,rfl⟩ := (numbers _ _).mp (B.real_sub _ _ m)
  rw [pack,(Count.pair_eq _ _ _ _).mp s]
  exact (B.read_mem _ _).mp m

theorem c_pair_iff : B.C (B.pair x y) ↔ B.C x ∧ B.C y :=
  ⟨fun h => ⟨B.c_row h B.zero (fun i => (B.left x y i).symm),
    B.c_row h B.one (fun i => (B.right x y i).symm)⟩,fun h => B.c_pair h.1 h.2⟩

#print axioms c_num
#print axioms c_pair
#print axioms c_pair_iff
end GapStudy.ThreeSort.Local.Ground
