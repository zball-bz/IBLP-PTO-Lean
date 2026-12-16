import ThreeSort.Tower

/-! Realize an arbitrary three-sorted Henkin structure by an ordinary
nonempty ambient structure with three disjoint tags. This direction
checks that the compiler has imposed no hidden fullness conditions. -/
namespace GapStudy.ThreeSort
open Function

structure Iso (M L : Model) where
  n : M.N ≃ L.N
  r : M.R ≃ L.R
  f : M.F ≃ L.F
  rel : ∀ i x y, L.pred i (n x) (n y) ↔ M.pred i x y
  low : ∀ x y, L.lower (n x) (r y) ↔ M.lower x y
  high : ∀ x y, L.upper (r x) (f y) ↔ M.upper x y

namespace Iso
variable {M L : Model} (e : Iso M L)

def env (ρ : Env M) : Env L := ⟨e.n ∘ ρ.n,e.r ∘ ρ.r,e.f ∘ ρ.f⟩

theorem env_onto (η : Env L) : ∃ ρ, e.env ρ = η :=
  ⟨⟨e.n.symm ∘ η.n,e.r.symm ∘ η.r,e.f.symm ∘ η.f⟩,by simp [env,Function.comp_def]⟩

def val : (k : Kind) → M.Val k ≃ L.Val k
  | .num => e.n
  | .real => e.r

def out : (k : Kind) → M.Out k ≃ L.Out k
  | .num => e.r
  | .real => e.f

theorem tag_mem (k : Kind) (x : M.Val k) (y : M.Out k) :
    L.belongs k (e.val k x) (e.out k y) ↔ M.belongs k x y := by
  cases k
  · exact e.low _ _
  exact e.high _ _

theorem cons_map {A B : Type} (f : A → B) (v : ℕ → A) (a : A) :
    f ∘ cons v a = cons (f ∘ v) (f a) := by
  funext i
  cases i <;> rfl

theorem env_bind (ρ : Env M) (k : Kind) (x : M.Val k) :
    e.env (ρ.bind k x) = (e.env ρ).bind k (e.val k x) := by
  cases k <;> simp [env,Env.bind,val] <;> exact cons_map _ _ _

theorem env_top (ρ : Env M) (a : M.F) :
    e.env (ρ.top a) = (e.env ρ).top (e.f a) := by
  simp [env,Env.top,cons_map]

theorem low_eval (p : Low) (ρ : Env M) : p.eval (e.env ρ) ↔ p.eval ρ := by
  induction p generalizing ρ with
  | eq => exact e.n.injective.eq_iff
  | rel => exact e.rel _ _ _
  | mem => exact e.low _ _
  | elem => exact e.high _ _
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k p ih =>
    rw [Low.eval,Low.eval,←(e.val k).forall_congr_right]
    exact forall_congr' fun x => by rw [←e.env_bind,ih]

theorem full_eval (p : Full) (ρ : Env M) : p.eval (e.env ρ) ↔ p.eval ρ := by
  induction p generalizing ρ with
  | low p => exact e.low_eval p ρ
  | neg _ ih => exact not_congr (ih _)
  | and _ _ ih jh => exact and_congr (ih _) (jh _)
  | all k _ ih =>
    rw [Full.eval,Full.eval,←(e.val k).forall_congr_right]
    exact forall_congr' fun x => by rw [←e.env_bind,ih]
  | allF _ ih =>
    rw [Full.eval,Full.eval,←e.f.forall_congr_right]
    exact forall_congr' fun a => by rw [←e.env_top,ih]

include e in
theorem valid (p : Full) :
    (∀ η : Env L, p.eval η) ↔ ∀ ρ : Env M, p.eval ρ := by
  constructor
  · exact fun t ρ => (e.full_eval p ρ).mp (t (e.env ρ))
  intro t η
  obtain ⟨ρ,rfl⟩ := e.env_onto η
  exact (e.full_eval p ρ).mpr (t ρ)

theorem realizes (k : Kind) (p : Full) (ρ : Env M) :
    Realizes k (e.env ρ) (fun η => p.eval η) ↔ Realizes k ρ (fun η => p.eval η) := by
  unfold Realizes
  rw [←(e.out k).exists_congr_right]
  refine exists_congr fun y => ?_
  rw [←(e.val k).forall_congr_right]
  exact forall_congr' fun x => by simp only [e.tag_mem,←e.env_bind,e.full_eval]

include e in
theorem ca (k : Kind) (p : Full) :
    Comprehension L k p ↔ Comprehension M k p := by
  constructor
  · exact fun t ρ => (e.realizes k p ρ).mp (t (e.env ρ))
  intro t η
  obtain ⟨ρ,rfl⟩ := e.env_onto η
  exact (e.realizes k p ρ).mpr (t ρ)

include e in
theorem full_ca : FullCA L ↔ FullCA M :=
  forall_congr' fun k => forall_congr' fun p => e.ca k p

include e in
theorem level_ca (d : ℕ) : LevelCA L d ↔ LevelCA M d :=
  forall_congr' fun k => forall_congr' fun p => imp_congr_right fun _ => e.ca k p.full

end Iso

namespace Tagged
variable (M : Model)

inductive Carrier (M : Model) where
  | n (x : M.N)
  | r (x : M.R)
  | f (x : M.F)

def assign : ℕ → Carrier M → Carrier M → Prop
  | 0, .n _, _ | 1, .r _, _ | 2, .f _, _ => True
  | 3, .n i, .r x => M.lower i x
  | 4, .r x, .f c => M.upper x c
  | k+5, .n x, .n y => M.pred k x y
  | _, _, _ => False

def injN (x : M.N) : dom (assign M) 0 := ⟨.n x,trivial⟩
def injR (x : M.R) : dom (assign M) 1 := ⟨.r x,trivial⟩
def injF (x : M.F) : dom (assign M) 2 := ⟨.f x,trivial⟩

theorem ontoN : Surjective (injN M) := by
  rintro ⟨x,h⟩
  cases x with
  | n x => exact ⟨x,rfl⟩
  | _ => exact False.elim h

theorem ontoR : Surjective (injR M) := by
  rintro ⟨x,h⟩
  cases x with
  | r x => exact ⟨x,rfl⟩
  | _ => exact False.elim h

theorem ontoF : Surjective (injF M) := by
  rintro ⟨x,h⟩
  cases x with
  | f x => exact ⟨x,rfl⟩
  | _ => exact False.elim h

theorem inhab : Nonempty (Carrier M) := M.num.map Carrier.n

theorem sorted : Sorted (assign M) := by
  refine ⟨M.num.map (injN M),M.real.map (injR M),M.fam.map (injF M),?_,?_⟩
  · intro x y h
    obtain ⟨a,rfl⟩ := ontoR M x
    obtain ⟨b,rfl⟩ := ontoR M y
    exact congrArg (injR M) (M.real_ext fun i => h (injN M i))
  intro x y h
  obtain ⟨a,rfl⟩ := ontoF M x
  obtain ⟨b,rfl⟩ := ontoF M y
  exact congrArg (injF M) (M.fam_ext fun r => h (injR M r))

noncomputable def iso : Iso M (model (sorted M)) where
  n := Equiv.ofBijective (injN M) ⟨fun _ _ h => Carrier.n.inj (congrArg Subtype.val h),ontoN M⟩
  r := Equiv.ofBijective (injR M) ⟨fun _ _ h => Carrier.r.inj (congrArg Subtype.val h),ontoR M⟩
  f := Equiv.ofBijective (injF M) ⟨fun _ _ h => Carrier.f.inj (congrArg Subtype.val h),ontoF M⟩
  rel := by
    intro i x y
    change assign M (5+i) (.n x) (.n y) ↔ _
    rw [Nat.add_comm]
    rfl
  low := fun _ _ => Iff.rfl
  high := fun _ _ => Iff.rfl

open OneY.PairPTO.ACA.Second

theorem statement_back (p : Full) :
    Valid (assign M) (fun _ => True) (statement p) ↔ ∀ ρ : Env M, p.eval ρ :=
  (statement_iff (sorted M) ⟨fun _ => False,trivial⟩ p).trans ((iso M).valid p)

theorem ca_back (k : Kind) (p : Full) :
    Valid (assign M) (fun _ => True) (ca k p) ↔ Comprehension M k p :=
  (ca_iff (sorted M) ⟨fun _ => False,trivial⟩ _ _).trans ((iso M).ca k p)

#print axioms iso
#print axioms statement_back
#print axioms ca_back
end Tagged
end GapStudy.ThreeSort
