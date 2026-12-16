import GapNext.TwinShape

/-! Proper low descendants of a child form a contiguous subtable. Only entries on the two upper triangles of a table count as data. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

def Agree (n : ℕ) (D E : Scores) : Prop :=
  ∀ {i x y}, i<2 → x≤y → y<n → D i x y=E i x y

theorem Agree.refl (n : ℕ) (D : Scores) : Agree n D D := fun _ _ _ => rfl
theorem Agree.symm (h : Agree n D E) : Agree n E D := fun i l v => (h i l v).symm
theorem Agree.trans {F : Scores} (h : Agree n D E) (g : Agree n E F) : Agree n D F :=
  fun i l v => (h i l v).trans (g i l v)
theorem Agree.trim (h : Agree n D E) (l : m≤n) : Agree m D E := fun i p r => h i p (r.trans_le l)
theorem Agree.star (h : Agree n D E) (e : Star D n x y) : Star E n x y :=
  ⟨e.lt,e.last,e.hit.trans_eq (h (by decide) e.lt.le e.last)⟩
theorem Agree.pair (h : Agree n D E) (e : Pair n D a t z) : Pair n E a t z :=
  ⟨h.star e.first,h.star e.last,e.lt,e.low.trans_eq (h (by decide) e.lt.le e.last.last)⟩
theorem Agree.second (h : Agree n D E) (e : Second n D z) : Second n E z := by
  obtain ⟨a,t,e⟩ := e
  exact ⟨a,t,h.pair e⟩

def slice (D : Scores) (z : ℕ) : Scores := fun i x y => D i (z+1+x) (z+1+y)
def width (n : ℕ) (D : Scores) (z : ℕ) :=
  Nat.findGreatest (fun t => 0<D 0 z (z+t)) (n-(z+1))

theorem width_bound (l : z<n) (D : Scores) : z+1+width n D z ≤ n := by
  have h : width n D z≤n-(z+1) := Nat.findGreatest_le _
  omega

theorem width_lt (l : z<n) (D : Scores) : width n D z < n := by
  have := width_bound l D
  omega

theorem width_ge (l : z≤x) (v : x<n) (p : 0<D 0 z x) : x≤z+width n D z := by
  have e : 0<D 0 z (z+(x-z)) := by rwa [Nat.add_sub_of_le l]
  have m : x-z≤width n D z := Nat.le_findGreatest (by omega) e
  omega

theorem Core.width_pos (d : Core n D) (v : z<n) : 0<D 0 z (z+width n D z) :=
  Nat.findGreatest_spec (P:=fun t => 0<D 0 z (z+t)) (Nat.zero_le (n-(z+1))) (show 0<D 0 z (z+0) from d.low.diag v)

theorem Core.descendant (d : Core n D) (v : z<n) (p : z≤x) (r : x≤z+width n D z) :
    0<D 0 z x :=
  d.reach p r (by have := width_bound v D;omega) (d.width_pos v)

theorem Core.maximal (d : Core n D) (v : z<n) (l : z+1+m≤n) (p : 0<D 0 z (z+m))
    (q : ∀ x, z+m<x → x<n → D 0 z x=0) : width n D z=m := by
  have s := width_ge (Nat.le_add_right z m) (show z+m<n by omega) p
  have e := width_bound v D
  have g := d.width_pos v
  exact le_antisymm (le_of_not_gt fun h => g.ne' (q _ (by omega) (by omega))) (by omega)

theorem inside_last (s : z≤u) (t : 0<D 0 z u) :
    width (u+1) D z=u-z := by
  have v := width_bound (show z<u+1 by omega) D
  have w : u≤z+width (u+1) D z := width_ge s (show u<u+1 by omega) t
  omega

theorem Core.trim_width (d : Core n D) (p : z<m) (q : m≤n) :
    width m D z ≤ width n D z := by
  have w := (d.trim q).width_pos p
  have h := width_ge (Nat.le_add_right _ _) (show z+width m D z<n by
    have := width_bound p D;omega) w
  omega

theorem Agree.width_le (h : Agree n D E) (d : Core n D) (v : z<n) :
    width n D z≤width n E z := by
  have k := width_bound v D
  have g := width_ge (Nat.le_add_right z (width n D z)) (show z+width n D z<n by omega)
    ((d.width_pos v).trans_eq (h (by decide) (Nat.le_add_right _ _) (by omega)))
  omega

theorem Agree.slice (h : Agree n D E) (p : z+1+m≤n) : Agree m (Twin.slice D z) (Twin.slice E z) :=
  fun i l v => h i (Nat.add_le_add_left l _) (by omega)

#print axioms Core.maximal
end Twin
end GapStudy.GapNext.Leaf
