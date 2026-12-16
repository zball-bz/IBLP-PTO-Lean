import GapBridge.PowerLower

/-!
Ordered sums of uniformly decidable blocks with a final point.
Adapted from OneYTruth/Gap/GOneSum.lean, GOneSumLaw.lean and GOneSumTransfer.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/

namespace OmegaY.PTO.Gap.BlockSum
open OneY.PairPTO OneY.PairPTO.Calibration OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Ordinal
open GOneSum (pt partition)
variable (F : ℕ → ℕ → ℕ → Prop)

def within (u y : ℕ) := F u.unpair.1 u.unpair.2 y
def cmp (x y : ℕ) :=
  0 < x ∧ (y = 0 ∨ (x-1).unpair.1 < (y-1).unpair.1 ∨
    (x-1).unpair.1=(y-1).unpair.1 ∧ within F (x-1) (y-1).unpair.2)

theorem block (r s x y : ℕ) : cmp F (pt r x) (pt s y) ↔
    r < s ∨ r = s ∧ F r x y := by
  simp [cmp,pt,within]

theorem final_point (r x : ℕ) : cmp F (pt r x) 0 := ⟨Nat.succ_pos _,.inl rfl⟩

section
variable [∀ r, IsWellOrder ℕ (F r)]

theorem induction (P : ℕ → Prop) (step : ∀ x, (∀ y, cmp F y x → P y) → P x) : ∀ x, P x := by
  have parts (r : ℕ) : ∀ x, P (pt r x) := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro x
      induction x using (IsWellFounded.wf (r:=F r)).induction with
      | h x prev =>
        apply step
        intro y h
        rcases partition y with rfl|⟨s,z,rfl⟩
        · exact (Nat.lt_irrefl _ h.1).elim
        rcases (block F _ _ _ _).mp h with l|⟨rfl,e⟩
        · exact ih _ l z
        exact prev _ e
  intro x
  rcases partition x with rfl|⟨r,y,rfl⟩
  · apply step
    intro y h
    rcases partition y with rfl|⟨r,z,rfl⟩
    · exact (Nat.lt_irrefl _ h.1).elim
    exact parts r z
  exact parts r y

instance ordered : IsWellOrder ℕ (cmp F) where
  wf := ⟨induction F (Acc (cmp F)) (fun x h => Acc.intro x h)⟩
  trichotomous x y p q := by
    rcases partition x with rfl|⟨r,x,rfl⟩ <;> rcases partition y with rfl|⟨s,y,rfl⟩
    · rfl
    · exact (q (final_point F _ _)).elim
    · exact (p (final_point F _ _)).elim
    have e := Nat.le_antisymm
      (Nat.le_of_not_gt fun h => q ((block F _ _ _ _).mpr (.inl h)))
      (Nat.le_of_not_gt fun h => p ((block F _ _ _ _).mpr (.inl h)))
    subst s
    
    exact congrArg (pt r) (Std.Trichotomous.trichotomous (r:=F r) x y
      (fun h => p ((block F _ _ _ _).mpr (.inr ⟨rfl,h⟩)))
      (fun h => q ((block F _ _ _ _).mpr (.inr ⟨rfl,h⟩))))



theorem block_le (r : ℕ) : type (F r) ≤ typein (cmp F) 0 := by
  have ranks (x : ℕ) : typein (F r) x ≤ typein (cmp F) (pt r x) := by
    induction x using (IsWellFounded.wf (r:=F r)).induction with
    | h x ih =>
      apply le_of_forall_lt
      intro a l
      obtain ⟨y,rfl⟩ := typein_surj _ (l.trans (typein_lt_type _ _))
      have e := (typein_lt_typein _).mp l
      exact (ih y e).trans_lt ((typein_lt_typein _).mpr
        ((block F _ _ _ _).mpr (.inr ⟨rfl,e⟩)))
  apply le_of_forall_lt
  intro a l
  obtain ⟨x,rfl⟩ := typein_surj (F r) l
  exact (ranks x).trans_lt ((typein_lt_typein _).mpr (final_point F _ _))

end

theorem cmp_pr (h : PrimrecRel (within F)) : PrimrecRel (cmp F) := by
  have t : Primrec (fun z : ℕ × ℕ => z.1) := Primrec.fst
  have u : Primrec (fun z : ℕ × ℕ => z.2) := Primrec.snd
  have i := Primrec.nat_sub.comp t (Primrec.const 1)
  have j := Primrec.unpair.comp (Primrec.nat_sub.comp u (Primrec.const 1))
  have a := Primrec.fst.comp (Primrec.unpair.comp i)
  have b := Primrec.fst.comp j
  exact (Primrec.nat_lt.comp (Primrec.const 0) t).and
    ((Primrec.eq.comp u (Primrec.const 0)).or ((Primrec.nat_lt.comp a b).or
      ((Primrec.eq.comp a b).and (h.comp i (Primrec.snd.comp j)))))

open GOneSum (cell law real_law slot cell_def row_def)
open Raw Transfer Function
section
variable {N : Type} {W : ℕ → N → N → Prop} {P : N → Prop}

theorem earlier {J L : ℕ} (m : Transfer standard W P) (S : Raw W)
    (j : standard J = cmp F) (l : standard L = within F) (r s x y : N)
    (e : W J (cell S r x) (cell S s y)) :
    W lessIndex r s ∨ r = s ∧ W L (S.pair r x) y := by
  have nat (σ : ℕ → ℕ) : (law J L).Real standard (fun _ => False) σ := by
    apply (real_law Raw.standardModel J L σ).mpr
    rintro ⟨⟨a,b⟩,⟨c,d⟩,t⟩
    rw [j,b,d,a,c] at t
    rw [l,a,standard_less]
    change _ ∨ _ ∧ within F (Nat.pair _ _) _
    simpa only [within,Nat.unpair_pair] using (block F (σ 0) (σ 4) (σ 1) (σ 5)).mp t
  let σ : ℕ → N
    | 0 => r
    | 1 => x
    | 2 => S.pair r x
    | 3 => cell S r x
    | 4 => s
    | 5 => y
    | 6 => S.pair s y
    | _ => cell S s y
  have u := m.truth (law J L) (by simp [law,GOneSum.slot,arr,alt,Fml.Pure]) nat σ
  exact (real_law S J L σ).mp u ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,e⟩

theorem bottom_excluded {J : ℕ} (m : Transfer standard W P) (S : Raw W)
    (j : standard J = cmp F) (y : N) : ¬W J S.zero y := by
  have h := m.truth (arr (.rel zeroIndex 0 0) (.neg (.rel J 0 1)))
    (by simp [arr,Fml.Pure]) (by
      intro σ
      rw [real_arr,Fml.Real,Raw.standardModel.zero_graph,Fml.Real,Fml.Real,j]
      intro e t
      have l := t.1
      rw [e] at l
      exact Nat.lt_irrefl 0 l) (fun i => if i = 0 then S.zero else y)
  exact (real_arr _ _ _).mp h ((S.zero_graph _ _).mpr rfl)

end
variable {N : Type} [Nonempty N] {W : ℕ → N → N → Prop} {D : (N → Prop) → Prop}

theorem induction_sum {J L : ℕ} (m : ModelOf numberTruth W D) (S : Raw W)
    (pred : ∀ i, i = S.zero ∨ ∃ j, S.S j = i) (j : standard J = cmp F) (l : standard L = within F)
    (blocks : ∀ r, Induct D (fun x y => W L (S.pair r x) y)) :
    Induct D (W J) := by
  intro P h step
  have tr := m.transfer P
  have split (u : N) : u = S.zero ∨ ∃ r x, u = cell S r x := by
    rcases pred u with e|⟨v,rfl⟩
    · exact .inl e
    exact .inr ⟨S.left v,S.right v,by rw [cell,S.pair_unpair]⟩
  have all (r : N) : ∀ x, P (cell S r x) := by
    refine m.ti _ (m.closed h (row_def S)) ?_ r
    intro s prev
    have d := (Definable.predicate W P).subst
      ((cell_def S).comp (DefFn.const W P s) (DefFn.id W P))
    apply blocks s _ (m.closed h d)
    intro y small
    apply step
    intro v lv
    rcases split v with rfl|⟨i,x,rfl⟩
    · exact (bottom_excluded F tr S j _ lv).elim
    rcases earlier F tr S j l i s x y lv with e|⟨rfl,e⟩
    · exact prev i e x
    exact small x e
  intro u
  rcases split u with rfl|⟨s,y,rfl⟩
  · apply step
    intro v l
    rcases split v with rfl|⟨r,x,rfl⟩
    · exact (bottom_excluded F tr S j _ l).elim
    exact all r x
  exact all s y



#print axioms block_le
#print axioms induction_sum
end OmegaY.PTO.Gap.BlockSum
