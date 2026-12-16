import ZThree.SlotReflection

/-! Number terms on object assignments, with a total decoder.
The decoder is zero outside the number object. Quantifiers over
numbers can therefore reuse the ordinary bounded binder. -/
namespace GapStudy.ThreeSort.Local.Obj.Lab
open Function Space
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {K : Space D} {P G : Obj D} {X Y : Type} {τ : Input D X} {υ : Input D Y}
    {H : Gauge W K P G} {x y : X → Obj D} {a b : X → M.N}

noncomputable def digit (x : Obj D) : M.N := by
  classical
  exact if h : Here x then ((numbers _).mp h).choose else D.B.zero

theorem digit_eq {z : Obj D} (h : Here z) : natObj D (digit z)=z := by
  classical
  rw [digit,dif_pos h]
  exact ((numbers _).mp h).choose_spec

@[simp] theorem digit_num (D : Basis M) [OrderedBasis D] (i : M.N) : digit (natObj D i)=i :=
  nat_inj D (digit_eq (nat_mem _ _))

theorem digit_iff {z w : Obj D} :
    natObj D (digit z)=w ↔ (Here z ∧ z=w) ∨ (¬Here z ∧ top D=w) := by
  by_cases h : Here z
  · simp only [digit_eq h,h,not_true,false_and,true_and,or_false]
  classical
  rw [digit,dif_neg h]
  simp only [h,false_and,not_false_eq_true,true_and,false_or,top]

abbrev Numeric (H : Gauge W K P G) (τ : Input D X) (f : X → M.N) :=
  Datum H τ (fun z => natObj D (f z))

theorem Datum.digit (d : Datum H τ x) : Numeric H τ (fun z => Lab.digit (x z)) := by
  refine ⟨fun _ _ => Scope.down H.numbers.omega (nat_mem _ _),
    fun _ h _ _ => (inside_ordinal.mpr h).down (nat_mem _ _),?_,?_⟩
  · refine d.fst.price (R:=fun (u : X × Obj D) y => natObj D (Lab.digit y)=u.2) ?_
    have t := Mark.snd W (extra τ)
    have k := (Mark.snd W τ).fst
    have c := Plain.mem t (Mark.const H.numbers.omega)
    exact (((c.and (Plain.eq t k)).or (c.neg.and
      (Plain.eq (Mark.const H.numbers.zero) k))).delta _).congr fun _ _ => digit_iff.symm
  intro Γ ρ m
  refine ⟨fun z => (Γ.site z).numeral _,?_⟩
  intro Δ π k y t
  have v := (d.read m).comp k
  have c := v.here
  exact Engine.Static.congr ((c.and (v.eq t.term)).or
    (c.neg.and ((Engine.Term.tag 0).eq t.term))) fun _ => digit_iff.symm

theorem Numeric.eq (u : Numeric H τ a) (v : Numeric H τ b) :
    Ground H τ (fun z => a z=b z) :=
  Ground.cast (Datum.eq u v) fun _ _ => (nat_inj D).eq_iff

theorem Numeric.rel (u : Numeric H τ a) (v : Numeric H τ b) (n : ℕ) :
    Ground H τ (fun z => M.pred n (a z) (b z)) := by
  obtain ⟨R,g,e⟩ := program_index H.numbers n
  refine ground ?_ (fun m => (u.read m).numeric (v.read m) n)
  exact (u.binary (F:=R) v fun s t => (g s t).delta _).congr fun _ _ => e _ _

theorem Statement.existsNum {Q : Generic W K P → Query → Obj D → X → M.N → Prop}
    (d : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 (digit z.2))) :
    Statement H τ (fun v φ b z => ∃ n, Q v φ b z n) := by
  refine (Statement.some (Q:=fun v φ b z x => Q v φ b z (digit x)) false Datum.omega d).congr ?_
  intro v φ b m z e
  exact ⟨fun ⟨_,_,t⟩ => ⟨_,t⟩,fun ⟨i,t⟩ =>
    ⟨_,nat_mem D i,by rw [digit_num];exact t⟩⟩

theorem Statement.allNum {Q : Generic W K P → Query → Obj D → X → M.N → Prop}
    (d : Statement H (extra τ) (fun v φ b z => Q v φ b z.1 (digit z.2))) :
    Statement H τ (fun v φ b z => ∀ n, Q v φ b z n) :=
  (Statement.existsNum (Q:=fun v φ b z i => ¬Q v φ b z i) d.neg).neg.congr
    fun _ _ _ _ _ _ => by simp

#print axioms Datum.digit
#print axioms Statement.allNum
end GapStudy.ThreeSort.Local.Obj.Lab
