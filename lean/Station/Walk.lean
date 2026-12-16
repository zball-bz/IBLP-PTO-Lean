import Station.Reserve

/-! A walk is a literal list of single reads. In a read we allow a
temporary vertical row from an auxiliary station into a positive
station. No restriction rule is applied to this temporary row. -/
namespace GapStudy.Station
open IBLP

structure Loose (m : ℕ) (B : Book) (s u i v j : ℕ) (f : Fn) : Prop where
  grade : s ≤ m+1
  inc : Increasing i j f
  levels : u ≤ v
  horiz : u=v → i<j ∧ s ≤ m ∧ ∀ x, x < i → f x=x
  vert : u<v → Live m B s u i

inductive Walk (m : ℕ) (B : Book) (s : ℕ) :
    ℕ → ℕ → ℕ → ℕ → Fn → Prop where
  | row {u i v j f} : Direct m B s u i v j f → Walk m B s u i v j f
  | read {u i v j w k f g} : Walk m B s v j w k g → Direct m B s u i v j f →
      (v=w ∨ u<v) → Walk m B s u i w k (g ∘ f)
  | shift {u i v j k f g} : Walk m B s u j v k g → Direct m B s u i u j f →
      u<v → Walk m B s v (g i) v k (jump (g i) k)
  | replace {u i v j f g} : Walk m B s u i v j f → Agree i f g → Walk m B s u i v j g

variable {m i j k n s t u v w x y z r a b c : ℕ} {f g h : Fn} {B E : Book}

theorem Wire.loose (p : Wire m B s u i v j f) : Loose m B s u i v j f :=
  ⟨p.grade,p.inc,p.levels,p.horiz,fun e => (p.vert e).2⟩

namespace Loose
variable (p : Loose m B s u i v j f)
include p
theorem progress (e : u=v) : i<j := (p.horiz e).1
theorem small (e : u=v) (t : x < i) : f x=x := (p.horiz e).2.2 _ t
theorem old (e : u=v) : Agree i f (jump i j) := by
  intro x a
  rcases a.eq_or_lt with rfl|l
  · exact p.inc.last.trans (jump_at (p.progress e).le).symm
  exact (p.small e l).trans (jump_old j l).symm

theorem comp (q : Loose m B s v j w k g) : Loose m B s u i w k (g ∘ f) := by
  have e := p.levels
  have l := q.levels
  refine ⟨p.grade,p.inc.trans q.inc,e.trans l,?_,?_⟩
  · intro h
    have a : u=v := by omega
    have b : v=w := by omega
    exact ⟨(p.progress a).trans (q.progress b),(p.horiz a).2.1,fun _ h =>
      (q.small b (p.inc.early h)).trans (p.small a h)⟩
  intro t
  rcases e.eq_or_lt with rfl|l
  · exact (q.vert t).earlier (p.progress rfl) _
  exact p.vert l

theorem agree (e : Agree i f g) : Loose m B s u i v j g :=
  ⟨p.grade,p.inc.of_agree e,p.levels,
    fun l => ⟨p.progress l,(p.horiz l).2.1,fun _ h => (e _ h.le).symm.trans (p.small l h)⟩,p.vert⟩

end Loose

namespace Walk

theorem loose (p : Walk m B s u i v j f) : Loose m B s u i v j f := by
  induction p with
  | row r => exact r.wire.loose
  | read _ a _ ih => exact a.wire.loose.comp ih
  | shift _ a _ ih => exact (Wire.across _ _ (a.wire.horiz rfl).2.1
      (ih.inc.early (a.wire.progress rfl))).loose
  | replace _ e ih => exact ih.agree e

theorem hEq (p : Walk m B s u i u j f) (d : Loose m B s u i u j g) :
    Walk m B s u i u j g := p.replace ((p.loose.old rfl).trans (d.old rfl).symm)

/-- A horizontal outer row changes only the last station of any
walk made at its source. -/
theorem outerH (p : Walk m B s u i v j f) (a : Walk m B s v j v k g) :
    Walk m B s u i v k (g ∘ f) := by
  induction p with
  | row r => exact a.read r (.inl rfl)
  | read _ d b ih => exact (ih a).read d b
  | @shift v' i v j t f' g' p d b ih =>
    have h := p.loose.inc.early (d.wire.progress rfl)
    have p' := (ih a).shift d b
    rw [Function.comp_apply,a.loose.small rfl h] at p'
    exact p'.hEq ((Wire.across _ _ (d.wire.horiz rfl).2.1 h).loose.comp a.loose)
  | replace _ e ih => exact (ih a).replace (fun x l => congrArg g (e x l))

end Walk
#print axioms Walk.outerH
end GapStudy.Station
