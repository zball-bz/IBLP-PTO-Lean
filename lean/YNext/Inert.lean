import YNext.Preserve

/-! From the untrimmed calculation to the unmodified algorithm.
No choice of a different star convention or completion rule is made. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

open WF030

theorem clean_more (g : Clean X) (v : GoodStars X) : Clean W := by
  intro i p h
  refine ⟨?_,?_,fun _ => ?_⟩
  · rcases a.old_or_new ⟨p,h⟩ with ⟨u,b⟩|⟨j,d,t,rfl⟩
    · exact (a.kept_row u b).kind
    exact (a.straight d t).kind
  · rcases a.old_or_new ⟨p,h⟩ with ⟨u,b⟩|⟨j,d,t,rfl⟩
    · rw [a.kept p b];exact (g _ p u.2).2.1
    rw [a.here d t,transfer,List.pairwise_map]
    have y := a.live d t
    apply ((g _ y.1 y.2).2.1.filter _).imp_of_mem
    intro x z hx hz xz
    rcases xz.eq_or_lt with rfl|l
    · exact le_rfl
    have ok {x} (m : x ∈ (line X j).marks) :=
      a.dom d t ((v _ y.1 y.2 _ m).data (a.row y).sh).1
    exact (a.order (ok (List.mem_filter.mp hx).1) (ok (List.mem_filter.mp hz).1) l).le
  exact (a.preserve.row ⟨p,h⟩).center.father.le

theorem clean_raw (q : Path D X) (m : ℕ) : Clean (copies X m) := by
  have s := sound030.ofPath q
  have d := Complete.bare ⟨s,s.indexed⟩ a.ready
  induction m with
  | zero => exact clean q
  | succ m ih =>
    exact (a.iter m).clean_more ih (star_all d (fun _ h t => (s.indexed _ h t).window) m)

theorem extends_raw (m : ℕ) : X.dropLast <+: (copies X m).dropLast := by
  induction m with
  | zero => exact List.prefix_refl _
  | succ m ih =>
    obtain ⟨_,e⟩ := (a.iter m).ready.start
    rw [copies,e]
    exact ih.trans (List.prefix_append _ _)

theorem exact_expand (q : Path D X) (m : ℕ) :
    IBLP.expand X m=(copies X m).dropLast := by
  have f := a.iter m
  have g := (a.clean_raw q m).initial f.rows (List.dropLast_prefix _)
  have h := f.rows.dropLast
  have d := List.prefix_iff_eq_append.mp (a.extends_raw m)
  rw [List.length_dropLast] at d
  rw [IBLP.expand,dry (by rw [d];exact g) (by rw [d];exact h),d]

theorem exact_fs (q : Path D X) (m : ℕ) : fs X m=(copies X m).dropLast := by
  rw [fs,if_neg (Nat.ne_of_gt a.pos),a.exact_expand q]

theorem exact_op (q : Path D X) (m : ℕ) :
    op X (m+2)=(copies X (m+1)).dropLast := by
  rw [←fs_succ,a.exact_fs q]
end Cut

theorem Audit.next (a : Audit X) (q : Path IBLP.D X) (m : ℕ) : Audit (op X m) := by
  by_cases h : m=0 ∨ (active X).pivot=0
  · rw [op,if_pos h]
    exact a.trim (List.dropLast_prefix _)
  have b := a.start (WF030.sound030.ofPath q) (by omega)
  rw [op,if_neg h]
  split
  · rw [b.exact_expand q 1]
    exact (b.iter 1).toAudit.trim ((List.take_prefix _ _).trans (List.dropLast_prefix _))
  rw [b.exact_expand q]
  exact (b.iter _).toAudit.trim (List.dropLast_prefix _)

theorem Audit.descend (a : Audit X) (q : Path IBLP.D X) (r : Path X Y) : Audit Y := by
  induction r with
  | here => exact a
  | next g n _ ih => exact ih.next (q.trans g) n

#print axioms Cut.exact_expand
#print axioms Cut.exact_fs
#print axioms Audit.descend
end YNext
