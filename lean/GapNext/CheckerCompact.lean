import GapNext.CheckerCertificate

/-! Finite obstruction for a fixed countable family of truth-bit tests. Only the standard natural numbers are used in this compactness argument. -/
namespace GapStudy.GapNext.Ceiling.Checker
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap Formula Function
variable {N : Type} {W : ℕ → N → N → Prop} {R : Raw W}
  {B P Q : N → Prop} {e r b m n : N} {i j k l : ℕ}


namespace Gate
variable (g : Gate)

def Sat (e : ℕ) := ∃ P : ℕ → Prop, ∀ r, g.eval Raw.standardModel e r P

variable {g : Gate} {e : ℕ}

theorem finite_model (h : ¬g.denied e) (n : ℕ) :
    ∃ P : ℕ → Prop, ∀ r, r<n → g.eval Raw.standardModel e r P := by
  have w : ∃ m, ∀ r, r<n → g.fits Raw.standardModel e r m := by
    choose f z using g.bound e
    exact ⟨(Finset.range n).sup f,fun r v => z r _ (Finset.le_sup (Finset.mem_range.mpr v))⟩
  obtain ⟨m,q⟩ := w
  by_contra! p
  exact h ⟨n,m,q,fun b _ => p (bits Raw.standardModel b)⟩

structure Stem (g : Gate) (e n : ℕ) where
  val : ℕ → Prop
  alive : ∀ l, ∃ P : ℕ → Prop, (∀ i, i<n → (P i ↔ val i)) ∧
    ∀ r, r<l → g.eval Raw.standardModel e r P

namespace Stem
variable {n : ℕ}

theorem extends_one (w : Stem g e n) :
    ∃ v : Stem g e (n+1), ∀ i, i<n → (w.val i ↔ v.val i) := by
  by_cases p : ∀ l, ∃ P : ℕ → Prop, (∀ i, i<n → (P i↔w.val i)) ∧ P n ∧
      ∀ r, r<l → g.eval Raw.standardModel e r P
  · refine ⟨⟨fun i => i=n ∨ w.val i,?_⟩,?_⟩
    · intro l
      obtain ⟨P,h,t,v⟩ := p l
      refine ⟨P,?_,v⟩
      intro i m
      rcases (Nat.le_of_lt_succ m).lt_or_eq with f|rfl
      · exact (h _ f).trans (or_iff_right f.ne).symm
      exact iff_of_true t (.inl rfl)
    exact fun i l => (or_iff_right l.ne).symm
  push Not at p
  obtain ⟨l,t⟩ := p
  refine ⟨⟨fun i => i≠n ∧ w.val i,?_⟩,?_⟩
  · intro k
    obtain ⟨P,h,v⟩ := w.alive (max k l)
    have q : ¬P n := by
      intro e
      obtain ⟨r,p,z⟩ := t P h e
      exact z (v _ (p.trans_le (le_max_right ..)))
    refine ⟨P,?_,fun r p => v _ (p.trans_le (le_max_left ..))⟩
    intro i m
    rcases (Nat.le_of_lt_succ m).lt_or_eq with f|rfl
    · exact (h _ f).trans (and_iff_right f.ne).symm
    exact iff_of_false q (fun a => a.1 rfl)
  exact fun i l => (and_iff_right l.ne).symm

noncomputable def sequence (h : ¬g.denied e) (n : ℕ) : Stem g e n :=
  Nat.rec (motive:=Stem g e) (⟨fun _ => True,fun l =>
    (finite_model h l).imp (fun _ p => ⟨fun i l => (Nat.not_lt_zero i l).elim,p⟩)⟩)
    (fun _ s => s.extends_one.choose) n

theorem stable (h : ¬g.denied e) {i j k : ℕ} (p : i<j) (l : j≤k) :
    (sequence h j).val i ↔ (sequence h k).val i := by
  induction l with
  | refl => rfl
  | step t ih => exact ih.trans ((sequence h _).extends_one.choose_spec _ (p.trans_le t))

end Stem

theorem compact (h : ¬g.Sat e) : g.denied e := by
  by_contra f
  apply h
  refine ⟨fun i => (Stem.sequence f (i+1)).val i,?_⟩
  intro r
  obtain ⟨m,l⟩ := g.bound e r
  obtain ⟨P,a,v⟩ := (Stem.sequence f m).alive (r+1)
  apply (agree (l _ le_rfl) (P:=P) _).mp (v r (Nat.lt_succ_self _))
  rw [standard_less]
  exact fun i h => (a i h).trans (Stem.stable f (Nat.lt_succ_self _) h).symm

#print axioms compact
end Gate
end GapStudy.GapNext.Ceiling.Checker
