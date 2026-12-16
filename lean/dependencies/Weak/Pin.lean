import Weak.Strip

/-! Conditional statements about arbitrary ordinals, with no ordinal
for an arithmetic theory postulated here. -/
namespace IBLP.Shift.Weak
open WF030
variable {T V X : Diagram} {k : ℕ}

theorem nested_cut (p : Path IBLP.D X) (q : Path IBLP.D T)
    (low : R (op X k)≤R T) (up : R T<R X) : op X k <+: T := by
  have s := sound030.ofPath p
  have t := p.next k (s.always k)
  rcases unroll (TR.order_path p q up.le) with eq|⟨_,j,d⟩
  · exact (up.ne (congrArg R eq.symm)).elim
  rcases Nat.le_total j k with h|h
  · exact TR.force_prefix t ((Path.ofPrefix (s.nested h)).trans d) (List.prefix_refl _) low
  exact TR.force_prefix t d (s.nested h) low

theorem pin_child (p : Path IBLP.D X) (α : Ordinal.{0})
    (low : R (op X k)<α) (up : α<R X) :
    ∃! T, Path IBLP.D T ∧ R T=α ∧ op X k <+: T ∧ (op X k).length<T.length := by
  obtain ⟨Y,t,_,w⟩ := strict_path p up
  have pre := nested_cut p t (low.le.trans w.ge) (w ▸ (show α < R X from up))
  have ne : op X k≠Y := fun g => low.ne ((congrArg R g).trans w)
  have lt := Nat.lt_of_not_ge (fun d => ne (pre.eq_of_length_le d))
  exact ⟨Y,⟨t,w,pre,lt⟩,fun Z d => TR.same_rank d.1 t (d.2.1.trans w.symm)⟩

def index : ℕ → ℕ
  | 0 => 0
  | i+1 => i+2

theorem strips_at (j : ℕ) : op pivotD (index j)=strips (j+1) := by
  cases j with
  | zero => rw [index,init,zero,raw,List.dropLast_concat]
  | succ j => exact actual j

theorem strips_in (j : ℕ) : Path IBLP.D (strips (j+1)) := by
  have p := TR.seed_path 0
  rw [←strips_at]
  exact p.next _ ((sound030.ofPath p).always _)

theorem length_at (j : ℕ) : (strips (j+1)).length=3*(j+1)+3 := by rw [size,root]

theorem rises (j : ℕ) : R (strips (j+1)) < R (strips (j+2)) := by
  apply proper_lt (sound030.ofPath (strips_in (j+1)))
  · rw [strips.eq_2 (j+1)];exact List.prefix_append _ _
  intro u
  have t := congrArg List.length u
  rw [length_at,length_at (j+1)] at t;omega

theorem limit : R pivotD=⨆ j : ℕ, R (strips (j+2)) := by
  have h : 0<(active pivotD).pivot := by rw [init,active_raw];exact Nat.zero_lt_succ _
  rw [expand_lim (sound030.ofPath (TR.seed_path 0)) h]
  simp_rw [actual]

theorem stable_prefix (j : ℕ) (α : Ordinal.{0}) (low : R (strips (j+1))<α)
    (high : α<R pivotD) :
    ∃! T, Path IBLP.D T ∧ R T=α ∧ strips (j+1) <+: T ∧ 3*(j+1)+3<T.length := by
  rw [←length_at j,←strips_at]
  exact pin_child (TR.seed_path _) _ (by rw [strips_at];exact low) high

theorem sparse_prefix (k : ℕ) (α : Ordinal.{0})
    (low : R (op IBLP.B k)<α) (high : α<R IBLP.B) :
    ∃! T, Path IBLP.D T ∧ R T=α ∧ op IBLP.B k <+: T ∧
      (op IBLP.B k).length<T.length :=
  pin_child Path.belowB _ low high

#print axioms nested_cut
#print axioms limit
#print axioms stable_prefix
#print axioms sparse_prefix
end IBLP.Shift.Weak
