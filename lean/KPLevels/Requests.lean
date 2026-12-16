import KPLevels.Result

/-! Finitely many Skolem requirements, each with two inputs.
Internal tuples supply longer parameter lists. The family of
requirements is external and fixed. The generated closure is
taken through every internal finite depth. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}

theorem Core.numeral_exists (H : Core V) (k : ℕ) : ∃u, Check.NatAt V k u := by
  induction k with
  | zero =>
    obtain ⟨u,_,f⟩ := H.least.1.1
    exact ⟨u,f⟩
  | succ k ih =>
    obtain ⟨u,m⟩ := ih
    obtain ⟨v,q⟩ := H.kp.successor u
    exact ⟨v,u,m,q⟩

noncomputable def Core.num (H : Core V) (k : ℕ) : U := (H.numeral_exists k).choose

theorem Core.num_mem (H : Core V) (k : ℕ) : Mem V (H.num k) H.omega :=
  H.tag _ (H.numeral_exists k).choose_spec

theorem Core.num_inj (H : Core V) : Injective H.num := by
  intro i j l
  have p : Check.NatAt V i (H.num i) := (H.numeral_exists i).choose_spec
  rw [l] at p
  exact H.different_tags p (H.numeral_exists j).choose_spec

structure Request (V : Relation U) where
  accepts : U → U → U → Prop
  check : ∀ {X : Type} {Γ : Set (X → U)} {f0 f1 f2 : X → U},
    Term Γ f0 → Term Γ f1 → Term Γ f2 →
    Def V Γ (fun z => accepts (f0 z) (f1 z) (f2 z))

theorem check_accepts (Q : Request V) (u : Term Γ f0) (v : Term Γ f1) (w : Term Γ f2) :
    Def V Γ (fun z => Q.accepts (f0 z) (f1 z) (f2 z)) := Q.check u v w

def CoversRequest (V : Relation U) (c d : U) (Q : Request V) :=
  ∀ x, Mem V x d → ∀y, Mem V y d →
    (∃z, Mem V z c ∧ Q.accepts x y z) → ∃z, Mem V z d ∧ Q.accepts x y z

def Meets (V : Relation U) (c d : U) (S : List (Request V)) :=
  ∀ Q, Q ∈ S → CoversRequest V c d Q

def Ask (H : Core V) (j : ℕ) (S : List (Request V)) (r x y z : U) :=
  ∃ n : Fin S.length, r=H.num (j+n.val) ∧ S[n].accepts x y z

theorem ask_cases (H : Core V) (j : ℕ) (S : List (Request V)) (Q : Request V) :
    Ask H j (Q :: S) r x y z ↔ (r=H.num j ∧ Q.accepts x y z) ∨ Ask H (j+1) S r x y z := by
  constructor
  · rintro ⟨⟨n,h⟩,m,a⟩
    cases n with
    | zero => exact .inl ⟨m,a⟩
    | succ k =>
      refine .inr ⟨⟨k,by simpa using h⟩,?_,a⟩
      simpa [Nat.add_assoc,Nat.add_comm 1] using m
  rintro (⟨m,a⟩|⟨⟨n,h⟩,m,a⟩)
  · exact ⟨⟨0,by simp⟩,m,a⟩
  exact ⟨⟨n+1,by simpa using h⟩,by simpa [Nat.add_assoc,Nat.add_comm 1] using m,a⟩

theorem check_Ask (H : Core V) (j : ℕ) (S : List (Request V)) (u : Term Γ f0)
    (v : Term Γ f1) (w : Term Γ f2) (t : Term Γ f3) :
    Def V Γ (fun z => Ask H j S (f0 z) (f1 z) (f2 z) (f3 z)) := by
  induction S generalizing j with
  | nil =>
    refine (Def.eq (V:=V) u u).neg.congr ?_
    intro z
    exact iff_of_false (fun f => f rfl) (fun ⟨n,_⟩ => Fin.elim0 n)
  | cons Q S ih =>
    exact (((Def.eq u (.const _)).and (Q.check v w t)).or (ih (j+1))).congr
      fun _ => (ask_cases H j S Q).symm

theorem ask_exact (H : Core V) {S : List (Request V)} (n : Fin S.length) :
    Ask H 0 S (H.num n.val) x y z ↔ S[n].accepts x y z := by
  constructor
  · rintro ⟨k,h,t⟩
    have e : n=k := Fin.ext (by simpa using H.num_inj h)
    exact e.symm ▸ t
  exact fun k => ⟨n,by simp,k⟩

#print axioms check_Ask
end
end GapStudy.Separation
