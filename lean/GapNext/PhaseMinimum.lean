import GapNext.WSpan

/-! A first boundedly detectable phase exists. Two numerical coordinates
are minimized only after the stage itself has been minimized. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed
open OneY.PairPTO.ACA.Second Reduct Formula Function Names Levels.History Certificates
open _root_.OmegaY.PTO.Gap.Thin.Canonical (numOrder)
open NameCode (Symbol)
attribute [local instance] indexOrder
variable {U X W : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}

open BoundedDef Uniform

theorem minimum_phase {R : Phase H k → Prop}
    (d : ∀ {Y : Type} {Γ : Set (Y → U)} (i : Y → Phase H k), TermPhase H Γ i →
      Def V Γ (fun y => R (i y))) (a : ∃ i, R i) :
    letI := numOrder H
    ∃ i, R i ∧ ∀ j, j < i → ¬ R j := by
  letI := numOrder H
  let q (i : Index H k) (n t : Num V) := R (toLex (i,toLex (n,t)))
  have read : Readable H k (fun i => ∃ n t, q i n t) := by
    intro X Γ i u v
    have r := d (Γ:=up (up Γ nat) nat) (fun x : (X × Num V) × Num V =>
      toLex (i x.1.1,toLex (x.1.2,x.2)))
      ⟨(u.fst _).fst _,fun j => ((v j).fst _).fst _,(Term.snd _ _).fst _,Term.snd _ _⟩
    exact (r.ex (BoundedDef.numbers H)).ex (BoundedDef.numbers H)
  obtain ⟨p,r⟩ := a
  obtain ⟨i,⟨n,t,s⟩,m⟩ := least_address (H:=H) (k:=k) (P:=fun i => ∃ n t, q i n t) read
    ⟨(ofLex p).1,(ofLex (ofLex p).2).1,(ofLex (ofLex p).2).2,r⟩
  have e := d (Γ:=up {nat} nat) (fun z : Num V × Num V => toLex (i,toLex (z.1,z.2)))
    ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),(show Term {nat} (nat (V:=V)) from .inl rfl).fst _,
      Term.snd _ _⟩
  obtain ⟨n,⟨t,s⟩,l⟩ := choose_min H (BoundedDef.numbers H) (P:=fun n => ∃ t, q i n t)
    (e.ex (BoundedDef.numbers H)) ⟨n,t,s⟩
  have h := d (Γ:={nat}) (fun z : Num V => toLex (i,toLex (n,z)))
    ⟨Term.const (ofLex i).1.val,fun j => Term.const (digit H (ofLex (ofLex i).2 j)),Term.const n.val,.inl rfl⟩
  obtain ⟨t,f,u⟩ := choose_min H (BoundedDef.numbers H) (P:=q i n) h ⟨t,s⟩
  refine ⟨_,f,?_⟩
  intro p b c
  let j := (ofLex p).1
  let w := (ofLex (ofLex p).2).1
  let z := (ofLex (ofLex p).2).2
  have a : q j w z := c
  rcases Prod.Lex.lt_iff.mp b with r | ⟨r,e⟩
  · exact m j r ⟨w,z,a⟩
  rw [show j=i from r] at a
  rcases Prod.Lex.lt_iff.mp e with r | ⟨r,e⟩
  · exact l w r ⟨z,a⟩
  rw [show w=n from r] at a
  exact u z e a

#print axioms minimum_phase
end OmegaY.PTO.Gap.Thin.HeadClock.Windowed

