import ThreeSort.Compile

/-! Universal closure over free parameters, a tagged comprehension
sentence, and its exact interpretation. The output slot is not visible
in the predicate being comprehended. -/
namespace GapStudy.ThreeSort.Tagged
open OneY.PairPTO.ACA.Second Formula Function

variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {s : Slots} {m d : ℕ}
    {h : Sorted W} {ρ : Env (model h)}

def freeSlots (d : ℕ) : Slots :=
  ⟨fun i => d+2+3*i,fun i => d+2+3*i+1,fun i => d+2+3*i+2⟩

theorem free_fresh (d : ℕ) : (freeSlots d).fresh d := by
  intro i
  simp only [freeSlots]
  omega

def typed (W : ℕ → U → U → Prop) (s : Slots) (σ : ℕ → U) (m : ℕ) :=
  ∀ i, i < m → W 0 (σ (s.n i)) (σ (s.n i)) ∧ W 1 (σ (s.r i)) (σ (s.r i)) ∧
    W 2 (σ (s.f i)) (σ (s.f i))

def guards (s : Slots) : ℕ → Formula
  | 0 => .eq 0 0
  | n+1 => .and (guards s n) (.and (tag 0 (s.n n)) (.and (tag 1 (s.r n)) (tag 2 (s.f n))))

theorem guards_real (s : Slots) (m : ℕ) :
    (guards s m).Real W D σ ζ ↔ typed W s σ m := by
  induction m with
  | zero => simp [guards,typed,Real]
  | succ m ih =>
    rw [guards,Real,ih]
    simp only [typed,tag,Real]
    exact Nat.forall_lt_succ_right.symm

theorem agreement_typed (a : s.agrees h σ ρ m) : typed W s σ m := by
  intro i p
  obtain ⟨x,y,z⟩ := a i p
  rw [x,y,z]
  exact ⟨(ρ.n i).property,(ρ.r i).property,(ρ.f i).property⟩

theorem read_params (h : Sorted W) (a : typed W s σ m) :
    ∃ ρ, s.agrees h σ ρ m := by
  obtain ⟨n⟩ := h.N
  obtain ⟨r⟩ := h.R
  obtain ⟨f⟩ := h.F
  let ρ : Env (model h) :=
    ⟨fun i => if z : i < m then ⟨_,(a i z).1⟩ else n,
     fun i => if z : i < m then ⟨_,(a i z).2.1⟩ else r,
     fun i => if z : i < m then ⟨_,(a i z).2.2⟩ else f⟩
  exact ⟨ρ,fun i l => by simp [ρ,l]⟩

theorem write_params (ρ : Env (model h)) (d m : ℕ) :
    ∃ σ, (freeSlots d).agrees h σ ρ m := by
  let σ := fun i : ℕ =>
    let a := i - (d+2)
    if a % 3 = 0 then (ρ.n (a/3)).val else
      if a % 3 = 1 then (ρ.r (a/3)).val else (ρ.f (a/3)).val
  refine ⟨σ,fun i _ => ?_⟩
  have v (j : ℕ) (l : j < 3) : (d+2+3*i+j-(d+2)) % 3 = j ∧ (d+2+3*i+j-(d+2))/3 = i :=
    by omega
  have a := v 0 (by decide)
  have b := v 1 (by decide)
  have c := v 2 (by decide)
  simp only [Nat.add_zero] at a
  simp only [σ,freeSlots,a.1,a.2,b.1,b.2,c.1,c.2]
  simp

/-- For an open three-sorted formula this target is valid precisely
when all well-sorted environments satisfy the source. -/
def statement (p : Full) : Formula :=
  .imp (guards (freeSlots (depth p)) (width p)) (code p (freeSlots (depth p)))

theorem guarded {p : Formula} {P : Env (model h) → Prop} (ne : ∃ A, D A)
    (correct : ∀ {σ : ℕ → U} {ζ : ℕ → U → Prop} {ρ : Env (model h)},
      (freeSlots d).agrees h σ ρ m → (p.Real W D σ ζ ↔ P ρ)) :
    Valid W D (.imp (guards (freeSlots d) m) p) ↔ ∀ ρ, P ρ := by
  constructor
  · intro t ρ
    obtain ⟨σ,a⟩ := write_params ρ d m
    obtain ⟨A,u⟩ := ne
    exact (correct a).mp ((real_imp _ _).mp (t σ (fun _ => A) (fun _ => u))
      ((guards_real _ _).mpr (agreement_typed a)))
  intro v σ ζ _
  apply (real_imp _ _).mpr
  intro b
  obtain ⟨ρ,a⟩ := read_params h ((guards_real _ _).mp b)
  exact (correct a).mpr (v ρ)

theorem statement_iff (h : Sorted W) (ne : ∃ A, D A) (p : Full) :
    Valid W D (statement p) ↔ ∀ ρ : Env (model h), p.eval ρ :=
  guarded (P:=fun ρ => p.eval ρ) ne fun a => code_real p (free_fresh _) a

def both (p q : Formula) : Formula := .and (.imp p q) (.imp q p)

theorem both_real (p q : Formula) :
    (both p q).Real W D σ ζ ↔ (p.Real W D σ ζ ↔ q.Real W D σ ζ) := by
  rw [both,Real,real_imp,real_imp]
  exact iff_iff_implies_and_implies.symm

/-- The quantified output y is slot 0, the argument x is above all bound slots. -/
def body (k : Kind) (p : Full) : Formula :=
  .ex 0 (.and (tag (KindIndex k + 1) 0)
    (sortedAll (KindIndex k) (depth p+2)
      (both (.rel (3+KindIndex k) (depth p+2) 0) (code p ((freeSlots (depth p+1)).push k (depth p+2))))))

def ca (k : Kind) (p : Full) : Formula :=
  .imp (guards (freeSlots (depth p+1)) (width p)) (body k p)

theorem guards_first (s : Slots) (m : ℕ) : (guards s m).firstOrder := by
  induction m <;> simp [guards,firstOrder,tag, *]

theorem ca_first (k : Kind) (p : Full) : (ca k p).firstOrder := by
  simp [ca,Formula.imp,body,tag,sortedAll,both,Formula.all,firstOrder,guards_first,code_first]

theorem body_real (k : Kind) (p : Full) :
    (body k p).Real W D σ ζ ↔ ∃ y : dom W (KindIndex k+1), ∀ x : dom W (KindIndex k),
      W (3+KindIndex k) x.val y.val ↔
      (code p ((freeSlots (depth p+1)).push k (depth p+2))).Real W D
        (update (update σ 0 y.val) (depth p+2) x.val) ζ := by
  simp (disch:=omega) only [body,Real,tag,update_self,sortedAll_real,both_real,update_of_ne,
    dom,Subtype.exists,Subtype.forall,exists_prop]

theorem ca_real (k : Kind) (p : Full) (a : (freeSlots (depth p+1)).agrees h σ ρ (width p)) :
    (body k p).Real W D σ ζ ↔ Realizes k ρ (fun η => p.eval η) := by
  have f := free_fresh (depth p+1)
  have g := f.push k
  rw [body_real]
  cases k with
  | num =>
    refine exists_congr fun y : dom W 1 => forall_congr' fun x : dom W 0 => iff_congr Iff.rfl ?_
    exact code_real p g (((a.change f (by omega : 0 < depth p+1+2) y.val).change f (by omega : depth p+2 < depth p+1+2) x.val).upN
      (update_self _ _ _))
  | real =>
    refine exists_congr fun y : dom W 2 => forall_congr' fun x : dom W 1 => iff_congr Iff.rfl ?_
    exact code_real p g (((a.change f (by omega : 0 < depth p+1+2) y.val).change f (by omega : depth p+2 < depth p+1+2) x.val).upR
      (update_self _ _ _))

theorem ca_iff (h : Sorted W) (ne : ∃ A, D A) (k : Kind) (p : Full) :
    Valid W D (ca k p) ↔ Comprehension (model h) k p :=
  guarded (P:=fun ρ => Realizes k ρ (fun η => p.eval η)) ne fun a => ca_real k p a

#print axioms statement_iff
#print axioms ca_first
#print axioms ca_iff
end GapStudy.ThreeSort.Tagged
