import ZThree.DoubleLimit

/-! Simultaneous boundedness of all inputs for each instance in
the selected cut. The negative case uses the very same input in
the union. No choice of a family of witnesses is involved. -/
namespace GapStudy.ThreeSort.Double
open Function
variable {M : Model} {k : Kind} {p q : Front} {ρ η : Env M} {r n m : ℕ}
variable {S : ℚ → M.F → Prop} {f : ℕ → ℚ}

def covers (P : M.F → Prop) (ρ : Env M) (k : Kind) (p q : Front) :=
  ∀ x, read P (ρ.bind k x) p ∨ read P (ρ.bind k x) q

def trial (S : ℚ → M.F → Prop) (c : Checks M) (i : ℚ) :=
  covers (S i) (fromList c.2.2.2) c.1 c.2.1 c.2.2.1

theorem fair_checks [Countable M.N] [Countable M.R] [Countable M.F] (S : ℚ → M.F → Prop) :
    ∃ f, Fair (trial S) f := by
  letI := checks_countable (M:=M)
  letI : Nonempty (Checks M) := ⟨.num,.leaf (.eq 0 0),.leaf (.eq 0 0),[]⟩
  exact fair_cut _

theorem trial_at (e : Fair (trial S) f) (ρ : Env M) (k : Kind) (p q : Front) (n : ℕ) :
    ∃ i, f n < i ∧ ((covers (S i) ρ k p q ∧ ∃ j, i<f j) ∨
      (¬covers (S i) ρ k p q ∧ ∀ j, f j < i)) := by
  obtain ⟨u,h⟩ := trim ρ (max (span p) (span q))
  obtain ⟨i,l,b⟩ := e.2 (k,p,q,u) n
  have eq : trial S (k,p,q,u) i ↔ covers (S i) ρ k p q :=
    forall_congr' fun x => or_congr
      (read_agree _ ((h.mono (Nat.le_max_left ..)).bind x))
      (read_agree _ ((h.mono (Nat.le_max_right ..)).bind x))
  rw [eq] at b
  exact ⟨i,l,b⟩

namespace Layers
variable (a : Layers M r S) (g : Fair (trial S) f)
include a g

theorem bounded (d : co (r+1) p) (h : co (r+1) q)
    (e : fixed (trace S f) ρ (max (span p) (span q)))
    (z : covers (trace S f) ρ k p q) :
    ∃ i j, i<f j ∧ fixed (S i) ρ (max (span p) (span q)) ∧ covers (S i) ρ k p q := by
  obtain ⟨n,u⟩ := a.contained g.1 e
  obtain ⟨i,l,b⟩ := trial_at g ρ k p q n
  have w := u.mono (a.nested l.le)
  rcases b with ⟨b,j,s⟩|⟨b,t⟩
  · exact ⟨i,j,s,w,b⟩
  have inc : ∀ x, trace S f x → S i x := by
    rintro x ⟨j,c⟩
    exact a.nested (t j).le _ c
  exact (b fun x => (z x).imp
    ((a.transport g.1 d ((w.decrease (Nat.le_max_left ..)).bind x)
      ((e.decrease (Nat.le_max_left ..)).bind x)).2 inc)
    ((a.transport g.1 h ((w.decrease (Nat.le_max_right ..)).bind x)
      ((e.decrease (Nat.le_max_right ..)).bind x)).2 inc)).elim

theorem output (d : co (r+1) p) (h : co (r+1) q)
    (e : fixed (trace S f) ρ (max (span p) (span q)))
    (z : decides (trace S f) ρ k p q) :
    finds (trace S f) (trace S f) ρ k p := by
  obtain ⟨i,j,l,w,v⟩ := a.bounded g d h e (k:=k)
    (fun x => or_iff_not_imp_right.mpr (z x).mpr)
  have inc := a.enter i (f:=f) ⟨j,l.le⟩
  have ep := Nat.le_max_left (span p) (span q)
  have eq := Nat.le_max_right (span p) (span q)
  obtain ⟨y,c,b⟩ := a.outputs l k p ρ (w.decrease ep)
  refine ⟨y,?_,fun x => (b x).trans ⟨?_,?_⟩⟩
  · cases k with
    | num => trivial
    | real => exact ⟨j,c⟩
  · exact (a.transport g.1 d ((w.decrease ep).bind x) ((e.decrease ep).bind x)).1 inc
  intro t
  exact (v x).resolve_right fun y => (z x).mp t
    ((a.transport g.1 h ((w.decrease eq).bind x) ((e.decrease eq).bind x)).1 inc y)

end Layers
#print axioms Layers.bounded
#print axioms Layers.output
end GapStudy.ThreeSort.Double
