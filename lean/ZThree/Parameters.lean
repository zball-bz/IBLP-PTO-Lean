import ZThree.Support

/-! A variable assignment may formally have infinitely many entries.
Only the finitely many mentioned by a fixed formula have to be
transported into the ambient history. -/
namespace GapStudy.ThreeSort.Local.Obj
open OneY.PairPTO.ACA.Second Formula
open Function Space OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Reduct (width)
variable {M : Model} {D : Basis M} {A : Space D}
    {X Y : Type} {Γ : Ctx M X} {S : X → Space D} {ι : X → Y}
    {τ : Input D Y} {P : Y → Prop} {b : Bool} {r : ℕ} {p : Formula}

theorem backed (a : ℕ → Y → Obj D) (h : ∀ i, BoundedDef.Term τ (a i))
    (b : Obj D) (n : ℕ) :
    ∃ A, Inside A b ∧ ∀ i, i < n → a i ∈ τ ∨ ∃ v, Inside A v ∧ ∀ y, a i y=v := by
  induction n with
  | zero =>
    obtain ⟨A,t,rfl⟩ := rep b
    exact ⟨A,⟨_,rfl⟩,fun i u => by omega⟩
  | succ n ih =>
    obtain ⟨A,s,t⟩ := ih
    rcases h n with w|⟨v,e⟩
    · refine ⟨A,s,fun i l => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
      · exact .inl w
      exact t _ u
    obtain ⟨B,k,m⟩ := extend A v
    refine ⟨B,s.up k,fun i l => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|u
    · exact .inr ⟨v,m,e⟩
    exact (t _ u).imp_right fun ⟨x,a,f⟩ => ⟨x,a.up k,f⟩

theorem cost_of_formula (k : Levy b r p) (a : ℕ → Y → Obj D)
    (h : ∀ i, BoundedDef.Term τ (a i))
    (e : ∀ y, Val p (fun i => a i y) ↔ P y) : Cost b r τ P := by
  by_cases n : Nonempty Y
  · obtain ⟨y⟩ := n
    let v := a 0 y
    obtain ⟨A,s,t⟩ := backed a h v (width p)
    refine ⟨A,?_⟩
    intro X Γ S ι u m q
    let ρ := fun x i => if i < width p then a i (ι x) else v
    have w : Assigned Γ S ρ := by
      intro i
      by_cases l : i < width p
      · simp only [ρ,if_pos l]
        rcases t i l with j|⟨z,c,d⟩
        · exact q _ j
        simp only [d]
        exact (Address.fixed c).up m
      simp only [ρ,if_neg l]
      exact (Address.fixed s).up m
    refine (translate k u w).congr fun x => Iff.trans ?_ (e _)
    exact (Ren.identity p).transfer (fun i g => if_pos (BoundedDef.free_lt g)) (fun _ _ => rfl)
  obtain ⟨H,_⟩ := Height.empty D.B
  exact ⟨ofHeight D H,fun {_ _ _ f} _ _ _ =>
    ((Simple.bot _).toDef _ _).congr fun x => (n ⟨f x⟩).elim⟩

theorem cost_of_bounded (p : BoundedDef.Def (relation D) τ P) (b : Bool) (r : ℕ) :
    Cost b r τ P := by
  obtain ⟨φ,m,a,h,e⟩ := p
  exact cost_of_formula (.base m b r) a h e

theorem cost_unary (k : Levy b r p) (σ : ℕ → Obj D) (i : ℕ) :
    Unary b r (fun x => Val p (update σ i x)) := by
  refine cost_of_formula k (fun j x => update σ i x j) ?_ (fun _ => Iff.rfl)
  intro j
  by_cases e : j=i
  · simp only [e,update_self]
    exact .inl rfl
  simp only [update_of_ne e]
  exact BoundedDef.Term.const _

theorem cost_binary (k : Levy b r p) (σ : ℕ → Obj D) (i j : ℕ) :
    Binary b r (fun x y => Val p (update (update σ i x) j y)) := by
  refine cost_of_formula k (fun l w => update (update σ i w.1) j w.2 l) ?_ (fun _ => Iff.rfl)
  intro l
  by_cases h : l=j
  · simp only [h,update_self]
    exact .inl (.inr rfl)
  simp only [update_of_ne h]
  by_cases e : l=i
  · simp only [e,update_self]
    exact .inl (.inl rfl)
  simp only [update_of_ne e]
  exact BoundedDef.Term.const _

#print axioms cost_of_bounded
#print axioms cost_binary
end GapStudy.ThreeSort.Local.Obj
