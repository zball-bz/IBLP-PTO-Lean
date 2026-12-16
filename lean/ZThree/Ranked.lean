import ZThree.Atoms

/-!
Quantifier accounting for arbitrary finite conjunctions. Prefixes are
interleaved without increasing the block budget. This uses nonempty
domains and renaming of independent arguments, not a family-valued
choice principle.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap.SetTree (Term)
open Function
variable {M : Model} {X Y : Type}
    {Γ : Ctx M X} {Δ : Ctx M Y} {π : Y → X} {P Q : X → Prop}
    {s t : List Bool} {b c : Bool} {i j : ℕ}

def Def (b : Bool) (i : ℕ) (Γ : Ctx M X) (P : X → Prop) :=
  ∃ s : List Bool, blocks b s ≤ i ∧ Code Γ s P

abbrev Univ (i : ℕ) (Γ : Ctx M X) (P : X → Prop) := Def true i Γ P
abbrev Exist (i : ℕ) (Γ : Ctx M X) (P : X → Prop) := Def false i Γ P

def Both (i : ℕ) (Γ : Ctx M X) (P : X → Prop) :=
  ∀ b : Bool, Def b i Γ P

theorem Simple.toDef (p : Simple Γ P) (b : Bool) (i : ℕ) : Def b i Γ P :=
  ⟨[],by simp [blocks],p⟩

theorem zero {Γ : Ctx M X} : Def b 0 Γ P ↔ Simple Γ P := by
  constructor
  · rintro ⟨_|⟨c,s⟩,l,p⟩
    · exact p
    simp only [blocks,List.cons_ne_nil,if_false] at l
    omega
  exact fun p => p.toDef _ _

theorem first_cost (b c : Bool) (s : List Bool) :
    blocks b (c::s) = max 1 (blocks c s) + (if b=c then 0 else 1) := by
  cases s <;> simp [blocks,flips]
  split <;> omega

theorem shift_cost (b c : Bool) (s : List Bool) : blocks c s ≤ blocks b s + 1 := by
  cases s with
  | nil => simp [blocks]
  | cons u t =>
    rw [first_cost,first_cost b]
    split <;> split <;> omega

theorem flip_cost (b : Bool) (s : List Bool) :
    blocks (!b) (s.map Bool.not) = blocks b s := by simp [blocks,flip_not]

theorem Def.comp (a : Def b i Γ P) (m : Map Δ Γ π) : Def b i Δ (P ∘ π) := by
  obtain ⟨s,l,e⟩ := a
  exact ⟨s,l,e.comp m⟩

theorem Def.congr (p : Def b i Γ P) (h : ∀ x, P x ↔ Q x) : Def b i Γ Q :=
  (show P=Q from funext fun x => propext (h x)) ▸ p

theorem Def.weaken (p : Def b i Γ P) (h : i ≤ j) : Def b j Γ P := by
  obtain ⟨s,l,e⟩ := p
  exact ⟨s,l.trans h,e⟩

theorem Def.shift (p : Def b i Γ P) (c : Bool) : Def c (i+1) Γ P := by
  obtain ⟨s,l,e⟩ := p
  exact ⟨s,(shift_cost b c s).trans (Nat.succ_le_succ l),e⟩

theorem Def.neg (p : Def b i Γ P) : Def (!b) i Γ (fun x => ¬ P x) := by
  obtain ⟨s,l,e⟩ := p
  exact ⟨_,by rw [flip_cost];exact l,e.flip⟩

private theorem charge (l : blocks b (c::s) ≤ i) (m : blocks b t ≤ i)
    (a : c=b ∨ t.head? ≠ some b) :
    ∃ j, blocks c s ≤ j ∧ blocks c t ≤ j ∧
      ∀ u, blocks c u ≤ j → blocks b (c::u) ≤ i := by
  by_cases p : c=b
  · subst c
    rw [first_cost,if_pos rfl] at l
    refine ⟨i,by omega,m,?_⟩
    intro u q
    rw [first_cost,if_pos rfl]
    omega
  rw [first_cost,if_neg (Ne.symm p)] at l
  refine ⟨i-1,by omega,?_,?_⟩
  · cases t with
    | nil => simp [blocks]
    | cons r t =>
      have h : r ≠ b := fun e => (a.resolve_left p) (by simp [e])
      have u : r=c := by cases r <;> cases c <;> cases b <;> simp_all
      subst r
      rw [first_cost,if_neg (Ne.symm p)] at m
      rw [first_cost,if_pos rfl]
      omega
  intro u q
  rw [first_cost,if_neg (Ne.symm p)]
  omega

private theorem leading (l : blocks b (c::s) ≤ i) (m : blocks b t ≤ i)
    (a : c=b ∨ t.head? ≠ some b) (p : Code Γ (c::s) P) (q : Code Γ t Q)
    (next : ∀ {j} {R : X × M.F → Prop}, blocks c s ≤ j → blocks c t ≤ j →
      Code Γ.upF s R → Code Γ.upF t (Q ∘ Prod.fst) →
      Def c j Γ.upF (fun x => R x ∧ Q x.1)) :
    Def b i Γ (fun x => P x ∧ Q x) := by
  obtain ⟨j,ls,lt,k⟩ := charge l m a
  obtain ⟨R,prev,e⟩ := p.openHead
  obtain ⟨u,h,w⟩ := next ls lt prev (q.comp (Map.upF _))
  refine ⟨_,k u h,(Code.bind (R:=fun x y => R x y ∧ Q x) w c).congr ?_⟩
  intro x
  exact (qand M.fam c (R x) (Q x)).trans (and_congr (e x).symm Iff.rfl)

private theorem combine (n : ℕ) (size : s.length + t.length ≤ n) (l : blocks b s ≤ i) (m : blocks b t ≤ i)
    (p : Code Γ s P) (q : Code Γ t Q) :
    Def b i Γ (fun x => P x ∧ Q x) := by
  induction n generalizing X s t b i with
  | zero =>
    cases s <;> cases t <;> simp only [List.length_cons,List.length_nil] at size <;> try omega
    exact (Simple.and p q).toDef _ _
  | succ n ih =>
   cases s with
   | nil =>
    cases t with
    | nil => exact (Simple.and p q).toDef _ _
    | cons d t =>
      exact (leading m l (.inr (by simp)) q p
        (fun u v e f => ih (by simp at size ⊢;omega) u v e f)).congr (fun _ => and_comm)
   | cons c s =>
    by_cases e : c=b ∨ t.head? ≠ some b
    · exact leading l m e p q (fun u v w z => ih (by simp at size ⊢;omega) u v w z)
    cases t with
    | nil => exact (e (.inr (by simp))).elim
    | cons d t =>
      have h : d=b := by simpa [List.head?,not_or] using
        (show ¬ (d::t).head? ≠ some b from fun z => e (.inr z))
      exact (leading m l (.inl h) q p
        (fun u v w z => ih (by simp at size ⊢;omega) u v w z)).congr (fun _ => and_comm)


theorem Def.and (p : Def b i Γ P) (q : Def b i Γ Q) : Def b i Γ (fun x => P x ∧ Q x) := by
  obtain ⟨s,l,a⟩ := p
  obtain ⟨t,m,d⟩ := q
  exact combine _ le_rfl l m a d

theorem Def.or (p : Def b i Γ P) (q : Def b i Γ Q) : Def b i Γ (fun x => P x ∨ Q x) := by
  have u := (p.neg.and q.neg).neg
  rw [Bool.not_not] at u
  exact u.congr fun _ => by tauto

theorem Def.bind {R : X → M.F → Prop} (p : Def b (i+1) Γ.upF (fun t => R t.1 t.2)) :
    Def b (i+1) Γ (fun x => quantify b (R x)) := by
  obtain ⟨s,l,e⟩ := p
  exact ⟨_,by rw [first_cost,if_pos rfl];omega,e.bind b⟩

theorem allF {R : X → M.F → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.fam f → Univ (i+1) Δ (fun y => R (π y) (f y))) :
    Univ (i+1) Γ (fun x => ∀ y, R x y) :=
  Def.bind (b:=true) (R:=R) (p _ (Map.upF Γ) Prod.snd (.inl (.inl rfl)))

theorem exF {R : X → M.F → Prop}
    (p : ∀ {Y : Type} {Δ : Ctx M Y} (π : Y → X), Map Δ Γ π →
      ∀ f, Term Δ.fam f → Exist (i+1) Δ (fun y => R (π y) (f y))) :
    Exist (i+1) Γ (fun x => ∃ y, R x y) :=
  Def.bind (b:=false) (R:=R) (p _ (Map.upF Γ) Prod.snd (.inl (.inl rfl)))

#print axioms Def.and
#print axioms Def.or
#print axioms allF
#print axioms exF
end GapStudy.ThreeSort.Local
