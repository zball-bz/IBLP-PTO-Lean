import ThreeSort.Sorts
import OneYTruth.ACA.Comprehension

/-! Encoding in the ordinary first-order sublanguage. Bound variables
are allocated downwards, so renaming of free parameters never captures
an outer binder. Slots 0 and 1 are reserved for comprehension. -/
namespace GapStudy.ThreeSort.Tagged
open OneY.PairPTO.ACA.Second Formula Function
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {s : Slots} {m d : ℕ}
    {h : Sorted W} {ρ : Env (model h)}

def sortedAll (k a : ℕ) (p : Formula) := Formula.all a (.imp (tag k a) p)

theorem sortedAll_real (k a : ℕ) (p : Formula) :
    (sortedAll k a p).Real W D σ ζ ↔
      ∀ x : dom W k, p.Real W D (update σ a x.val) ζ := by
  simp only [sortedAll,real_all,real_imp,tag,Real,update_self,dom,Subtype.forall]

/-- The maximum depth of binders below each node. -/
def lowDepth : Low → ℕ
  | .neg p => lowDepth p
  | .and p q => max (lowDepth p) (lowDepth q)
  | .all _ p => lowDepth p+1
  | _ => 0

def depth : Full → ℕ
  | .low p => lowDepth p
  | .neg p => depth p
  | .and p q => max (depth p) (depth q)
  | .all _ p | .allF p => depth p+1

/-- A uniform bound on all relative variable indices, including indices
that might be bound. No analysis of the free-variable set is required. -/
def lowWidth : Low → ℕ
  | .eq i j | .rel _ i j | .mem i j | .elem i j => max i j+1
  | .neg p | .all _ p => lowWidth p
  | .and p q => max (lowWidth p) (lowWidth q)

def width : Full → ℕ
  | .low p => lowWidth p
  | .neg p | .all _ p | .allF p => width p
  | .and p q => max (width p) (width q)

def lowCode : Low → Slots → Formula
  | .eq i j, s => .eq (s.n i) (s.n j)
  | .rel p i j, s => .rel (5+p) (s.n i) (s.n j)
  | .mem i j, s => .rel 3 (s.n i) (s.r j)
  | .elem i j, s => .rel 4 (s.r i) (s.f j)
  | .neg p, s => .neg (lowCode p s)
  | .and p q, s => .and (lowCode p s) (lowCode q s)
  | .all k p, s => sortedAll (KindIndex k) (lowDepth p+2) (lowCode p (s.push k (lowDepth p+2)))

def code : Full → Slots → Formula
  | .low p, s => lowCode p s
  | .neg p, s => .neg (code p s)
  | .and p q, s => .and (code p s) (code q s)
  | .all k p, s => sortedAll (KindIndex k) (depth p+2) (code p (s.push k (depth p+2)))
  | .allF p, s => sortedAll 2 (depth p+2) (code p (s.top (depth p+2)))

theorem low_first (p : Low) (s : Slots) : (lowCode p s).firstOrder := by
  induction p generalizing s <;> simp [lowCode,sortedAll,Formula.imp,Formula.all,firstOrder,tag, *]

theorem code_first (p : Full) (s : Slots) : (code p s).firstOrder := by
  induction p generalizing s <;> simp [code,sortedAll,Formula.imp,Formula.all,firstOrder,tag,low_first, *]

theorem sorted_lower {child : Slots → Formula} {pred : Env (model h) → Prop}
    (k : Kind) (z : s.fresh (d+1)) (a : s.agrees h σ ρ m)
    (hyp : ∀ {σ : ℕ → U} {s : Slots} {ρ : Env (model h)},
      s.fresh d → s.agrees h σ ρ m → ((child s).Real W D σ ζ ↔ pred ρ)) :
    (sortedAll (KindIndex k) (d+2) (child (s.push k (d+2)))).Real W D σ ζ ↔
      ∀ x, pred (ρ.bind k x) := by
  rw [sortedAll_real]
  cases k with
  | num =>
    refine forall_congr' fun x : dom W 0 => hyp (z.push _) ?_
    exact (a.change z (Nat.lt_succ_self (d+2)) x.val).upN (update_self _ _ _)
  | real =>
    refine forall_congr' fun x : dom W 1 => hyp (z.push _) ?_
    exact (a.change z (Nat.lt_succ_self (d+2)) x.val).upR (update_self _ _ _)

theorem low_real (p : Low) (z : s.fresh (lowDepth p)) (a : s.agrees h σ ρ (lowWidth p)) :
    (lowCode p s).Real W D σ ζ ↔ p.eval ρ := by
  induction p generalizing s σ ρ with
  | eq i j =>
    rw [lowCode,Real,Low.eval,(a i (by rw [lowWidth];omega)).1,(a j (by rw [lowWidth];omega)).1]
    exact ⟨Subtype.ext,congrArg Subtype.val⟩
  | rel k i j =>
    rw [lowCode,Real,Low.eval,(a i (by rw [lowWidth];omega)).1,(a j (by rw [lowWidth];omega)).1]
    rfl
  | mem i j =>
    rw [lowCode,Real,Low.eval,(a i (by rw [lowWidth];omega)).1,(a j (by rw [lowWidth];omega)).2.1]
    rfl
  | elem i j =>
    rw [lowCode,Real,Low.eval,(a i (by rw [lowWidth];omega)).2.1,(a j (by rw [lowWidth];omega)).2.2]
    rfl
  | neg p ih => exact not_congr (ih z a)
  | and p q ih jh =>
    rw [lowWidth] at a
    rw [lowDepth] at z
    exact and_congr (ih (z.weaken (Nat.le_max_left _ _)) (a.weaken (Nat.le_max_left _ _)))
      (jh (z.weaken (Nat.le_max_right _ _)) (a.weaken (Nat.le_max_right _ _)))
  | all k p ih =>
    exact sorted_lower (child:=lowCode p) (pred:=fun η => p.eval η) k
      (d:=lowDepth p) (m:=lowWidth p) z a (fun l v => ih l v)

theorem code_real (p : Full) (z : s.fresh (depth p)) (a : s.agrees h σ ρ (width p)) :
    (code p s).Real W D σ ζ ↔ p.eval ρ := by
  induction p generalizing s σ ρ with
  | low p => exact low_real p z a
  | neg p ih => exact not_congr (ih z a)
  | and p q ih jh =>
    rw [width] at a
    rw [depth] at z
    exact and_congr (ih (z.weaken (Nat.le_max_left _ _)) (a.weaken (Nat.le_max_left _ _)))
      (jh (z.weaken (Nat.le_max_right _ _)) (a.weaken (Nat.le_max_right _ _)))
  | all k p ih =>
    exact sorted_lower (child:=code p) (pred:=fun η => p.eval η) k
      (d:=depth p) (m:=width p) z a (fun l v => ih l v)
  | allF p ih =>
    rw [depth] at z
    rw [width] at a
    rw [code,sortedAll_real,Full.eval]
    refine forall_congr' fun x : dom W 2 => ih z.top ?_
    exact (a.change z (Nat.lt_succ_self (depth p+2)) x.val).upF (update_self _ _ _)

#print axioms code_first
#print axioms code_real
end GapStudy.ThreeSort.Tagged
