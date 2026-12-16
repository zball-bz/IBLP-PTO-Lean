import ZThree.TraceBill

/-! A finite external slot cutoff is distinct from an internally
finite trace. For any fixed cutoff, boundedly many markers per
slot can be checked without adding a quantifier block. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space Clock Terms
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K A : Space D} {P G b i d t p : Obj D} {φ : Query} {H : Gauge W K P G}
    {X : Type} {τ : Input D X} {x y : X → Obj D} {n r : ℕ}

theorem tag_prev (n : ℕ) (j : Obj D) :
    mem j (tag D n) ↔ ∃ m, m<n ∧ tag D m=j := by
  induction n with
  | zero =>
    exact iff_of_false (nat_zero _) (fun ⟨_,m,_⟩ => (Nat.not_lt_zero _ m))
  | succ n ih =>
    have e : mem j (tag D (n+1)) ↔ mem j (tag D n) ∨ j=tag D n := nat_succ _ _
    rw [e,ih]
    constructor
    · rintro (⟨m,l,q⟩|rfl)
      · exact ⟨m,Nat.lt_succ_of_lt l,q⟩
      exact ⟨n,Nat.lt_succ_self _,rfl⟩
    rintro ⟨m,l,q⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
    · exact .inr q.symm
    exact .inl ⟨m,l,q⟩

abbrev Cell (D : Basis M) := Obj D → Obj D → Prop
abbrev Matrix (D : Basis M) := ℕ → Cell D

def Price (W : Scope D) (r : ℕ) (F : Cell D) :=
  Grade W false r (extra (OneArg D)) (fun z => F z.1 z.2)

def Pays (F : Matrix D) (n : ℕ) (t p : Obj D) :=
  ∀ j, j<n → ∀ x, before x t → Hit t (tag D j) x → F j x p

def Budget (W : Scope D) (F : Matrix D) (n : ℕ) :=
  ∀ j, j<n → Price W (max 1 j) (F j)

variable {F : Matrix D} {Q : Cell D}

theorem Price.read (h : Price W r Q) (a : Mark W τ x) (b : Mark W τ y) :
    Grade W false r τ (fun z => Q (x z) (y z)) :=
  (show Grade W false r _ _ from h).comp ((Subst.one a).bind b)

theorem all_price (s : Rules W r) (w : Numerical W)
    (m : Mark W τ x) (q : Mark W τ y) (c : ∀ j, j<n → Price W r (F j)) :
    Grade W false r τ (fun u => Pays F n (x u) (y u)) := by
  induction n with
  | zero =>
    exact ((Plain.eq m m).grade _ _).congr fun _ _ =>
      ⟨fun _ _ l => (Nat.not_lt_zero _ l).elim,fun _ => rfl⟩
  | succ n ih =>
    have a : Grade W false r τ (fun u =>
        ∀ z, before z (x u) → Hit (x u) (tag D n) z → F n z (y u)) := by
      refine s.forallPart true m ?_
      intro Y υ π k z t
      have d := hit_plain (k.pull m) (Mark.const (Scope.down w.omega (tag_mem D n))) t
      exact (s.either (d.neg.grade _ _) ((c n (Nat.lt_succ_self _)).read t (k.pull q))).congr
        fun _ _ => by tauto
    refine (s.both (ih fun _ l => c _ (Nat.lt_succ_of_lt l)) a).congr ?_
    intro u _
    constructor
    · rintro ⟨h,t⟩ j l
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|l
      · exact t
      exact h _ l
    exact fun h => ⟨fun _ l => h _ (Nat.lt_succ_of_lt l),h _ (Nat.lt_succ_self _)⟩

theorem pays_iff (a : before t b)
    (k : ∀ j, j<n → ∀ x, before x b → (F j x p ↔ Gamma W K P G φ b (tag D j) x p)) :
    Timed (tag D n) t ∧ Pays F n t p ↔ Charged W K P G φ b (tag D n) t p := by
  constructor
  · rintro ⟨h,r⟩ j u x w l
    have y := h j u x w l
    obtain ⟨m,d,rfl⟩ := (tag_prev _ _).mp y
    exact ⟨y,(k _ d _ (trans w a)).mp (r _ d _ w l)⟩
  intro h
  exact ⟨fun _ l _ m e => (h _ l _ m e).1,
    fun _ l _ m e => (k _ l _ (trans m a)).mpr (h _ e.fields.1 _ m e).2⟩

#print axioms all_price
#print axioms pays_iff
end GapStudy.ThreeSort.Local.Obj.Lab
