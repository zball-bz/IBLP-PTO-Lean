import Refutation.Saturation

/-! One stack frame per alternating family block, including an
empty leading universal block when the prefix starts existentially. -/
namespace GapStudy.Refutation
open ThreeSort

inductive Body where
  | base (p : Low)
  | pi (n : ℕ) (child : Body)
  deriving DecidableEq, Repr

def alls : ℕ → Full → Full
  | 0, p => p
  | n+1, p => .allF (alls n p)

def Body.form : Body → Full
  | .base p => .low p
  | .pi n d => alls n (.neg d.form)

def Body.depth : Body → ℕ
  | .base _ => 0
  | .pi _ d => d.depth + 1

def group (b : Bool) : Front → ℕ × Body
  | .leaf p => (0,.base (if b then p.neg else p))
  | .bind c p =>
    let t := group c p
    if b = c then (t.1+1,t.2) else (0,.pi (t.1+1) t.2)

def pack (b : Bool) (p : Front) : Body := .pi (group b p).1 (group b p).2

theorem group_depth (b : Bool) (p : Front) : (group b p).2.depth = flips b p.signs := by
  induction p generalizing b with
  | leaf p => rfl
  | bind c p ih =>
    simp only [group,Front.signs,flips]
    split <;> simp only [Body.depth,ih] <;> omega

theorem pack_depth {r : ℕ} (p : Front) (e : p.level ≤ r+1) :
    (pack true p).depth ≤ r+1 := by
  rw [pack,Body.depth,group_depth]
  cases p with
  | leaf => exact Nat.succ_le_succ (Nat.zero_le _)
  | bind b p =>
    simp only [Front.level,blocks,Front.signs,List.cons_ne_nil,if_false] at e ⊢
    omega

namespace Vec

def over {N R F : Type} (a : Vec N R F) : ℕ → (ℕ → F) → Vec N R F
  | 0, _ => a
  | k+1, x => (a.fam (x 0)).over k (x ∘ Nat.succ)

theorem map_over {N R F A B C : Type} (a : Vec N R F) (k : ℕ) (x : ℕ → F)
    (f : N → A) (g : R → B) (h : F → C) :
    (a.over k x).map f g h = (a.map f g h).over k (h ∘ x) := by
  induction k generalizing a x with
  | zero => rfl
  | succ k ih =>
    rw [over,over,ih]
    simp [map,fam,Function.comp_assoc]

end Vec

namespace Worlds
variable {S : Site} (M : Worlds S) {w v : S.W} {a : M.Args w} {p : Full}

theorem full_dneg : M.full a (.neg (.neg p)) ↔ M.full a p := by
  constructor
  · intro h
    apply M.full_reg
    intro v f
    by_contra e
    exact h f fun _ g b => e ⟨_,g,by rwa [move_comp]⟩
  intro t v f e
  exact e (S.unit v) (by rw [move_unit];exact M.full_keep f t)

theorem group_correct (b : Bool) (p : Front) (a : M.Args w) :
    M.full a (pack b p).form ↔ M.full a (if b then p.full else p.full.neg) := by
  induction p generalizing b w a with
  | leaf p =>
    cases b
    · exact Iff.rfl
    exact M.full_dneg (a:=a) (p:=.low p)
  | bind c p ih =>
    have t : M.full a (.allF (pack c p).form) ↔
        M.full a (.allF (if c then p.full else p.full.neg)) :=
      forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ih _ _
    have n : M.full a (.neg (.allF (pack c p).form)) ↔
        M.full a (.neg (.allF (if c then p.full else p.full.neg))) :=
      forall_congr' fun _ => forall_congr' fun _ => not_congr
        (forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => ih _ _)
    cases b <;> cases c
    · exact t.trans M.full_dneg.symm
    · exact n
    · exact n
    exact t

theorem move_over (f : S.Hom w v) (a : M.Args w) (k : ℕ) (x : ℕ → M.F.D w) :
    M.move f (a.over k x) = (M.move f a).over k (M.F.push f x) :=
  Vec.map_over _ _ _ _ _ _

theorem alls_iff (k : ℕ) (p : Full) (a : M.Args w) :
    M.full a (alls k p) ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : ℕ → M.F.D v),
      M.full ((M.move f a).over k x) p := by
  induction k generalizing w a with
  | zero =>
    obtain ⟨z⟩ := M.fam w
    exact ⟨fun e _ f _ => M.full_keep f e,fun h => by
      simpa only [alls,Vec.over,move_unit] using h (S.unit w) (fun _ => z)⟩
  | succ k ih =>
    constructor
    · intro h v f x
      have d := (ih _).mp (h f (x 0)) (S.unit v) (x ∘ Nat.succ)
      rwa [move_unit] at d
    intro h v f x
    apply (ih _).mpr
    intro u g y
    have d := h (S.comp f g) (cons y (M.F.map g x))
    rw [move_comp,Vec.over] at d
    rw [move_fam]
    exact d

theorem block_iff (k : ℕ) (p : Body) (a : M.Args w) :
    M.full a (Body.pi k p).form ↔ ∀ ⦃v⦄ (f : S.Hom w v) (x : ℕ → M.F.D v),
      ¬ M.full ((M.move f a).over k x) p.form := by
  rw [Body.form,M.alls_iff]
  constructor
  · intro t v f x
    simpa only [move_unit] using t f x (S.unit v)
  intro t v f x u g
  rw [M.move_over,← move_comp]
  exact t _ _

#print axioms group_correct
#print axioms block_iff
end Worlds
end GapStudy.Refutation
