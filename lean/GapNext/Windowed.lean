import GapNext.LocalBudget

/-! An initial interval of addresses with a bounded second block.
Only the first ordinal digit is cut. The zero block is untouched. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

open BoundedDef
noncomputable section

def Live (H : HeadData V) (b : Limit H) (i : Index H k) :=
  (ofLex i).1 = zNum H ∨
    (ofLex i).1 = bump H (zNum H) ∧ ofLex (ofLex i).2 0 < b.val

variable {b : Limit H} {i j : Index H k}

theorem below_zero (n : Num V) :
    ¬ cast H n < cast H (zNum H) := (num_zero H _).not_gt

theorem below_one {n : Num V} (l : cast H n < cast H (bump H (zNum H))) :
    n = zNum H := by
  rw [bump_cast,lt_next_iff] at l
  letI := numOrder H
  exact (cast_strict H).injective (l.antisymm (num_zero H n))

theorem Live.down (h : Live H b j) (l : i ≤ j) : Live H b i := by
  letI := numOrder H
  rcases l.lt_or_eq with l | rfl
  · rcases Prod.Lex.lt_iff.mp l with p | ⟨e,m,u,w⟩
    · rcases h with a|⟨a,_⟩
      · exact (below_zero (ofLex i).1 (a ▸ p)).elim
      exact .inl (below_one (a ▸ p))
    rcases h with a|⟨a,r⟩
    · exact .inl (e.trans a)
    refine .inr ⟨e.trans a,?_⟩
    rcases (Fin.zero_le m).eq_or_lt with rfl|t
    · exact w.trans r
    exact (u 0 t).trans_lt r
  exact h

theorem Live.high (h : Live H b i) : Live H b (finish H i) := by
  rcases h with t | ⟨t,n⟩
  · exact .inl t
  refine .inr ⟨t,?_⟩
  by_cases e : (0 : Fin (k+1)) = Fin.last k
  · rw [e,← last.eq_def,finish,last_set]
    rw [e] at n
    exact b.property.2 _ n
  simpa only [finish,setLast,ofLex_toLex,Pi.toLex_apply,if_neg e] using n

theorem Live.middle (h : Live H b i) : Live H b (table H i) :=
  h.high.down (table_lt_finish H _).le
theorem Live.low (h : Live H b i) : Live H b (start H i) :=
  h.middle.down (start_lt_table H _).le
theorem Live.succ (h : Live H b i) : Live H b (advance H i) :=
  h.low.down (advance_le H (before_start H _))
theorem Live.max (h : Live H b i) (d : Live H b j) : Live H b (max i j) :=
  (max_choice i j).elim (fun e => e.symm ▸ h) (fun e => e.symm ▸ d)

theorem Live.mono {c : Limit H} (h : Live H b i) (l : b.val ≤ c.val) : Live H c i :=
  h.imp id fun a => ⟨a.1,a.2.trans_le l⟩

theorem readable (H : HeadData V) (b : Limit H) (k : ℕ) : Readable H k (Live H b) := by
  intro X Γ f t u
  have digitEq (n : Num V) : Def V Γ (fun x => (ofLex (f x)).1 = n) :=
    (Def.eq t (Term.const n.val)).congr fun _ => Subtype.val_inj
  exact (digitEq _).or ((digitEq _).and (Def.mem (u 0) (Term.const (digit H b.val))))

/-- Restrict a definability test to the part of the context satisfying its guard. -/
theorem guarded {Γ : Set (X → U)} {Q : X → Prop} (p : Def V Γ Q)
    {P : Subtype Q → Prop} (r : Def V (Pull Γ Subtype.val) P) :
    Def V Γ (fun x => ∃ e : Q x, P ⟨x,e⟩) := by
  have adm : Def V Γ (fun x => ∃ y : Subtype Q, y.val=x) :=
    p.congr fun _ => ⟨fun e => ⟨⟨_,e⟩,rfl⟩,fun ⟨y,h⟩ => h ▸ y.property⟩
  refine (Def.image _ adm r).congr fun x => ?_
  exact ⟨fun ⟨⟨_,e⟩,rfl,h⟩ => ⟨e,h⟩,fun ⟨e,h⟩ => ⟨⟨_,e⟩,rfl,h⟩⟩

#print axioms Live.high
#print axioms readable
#print axioms guarded
end
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

