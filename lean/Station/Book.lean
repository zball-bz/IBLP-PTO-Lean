import Station.Indices

/-! An address records the actual route through the last ordinary cell,
including the segmentation and the row at each point. Later cells
cannot affect this identity. Completed segments are read separately. -/
namespace GapStudy.Station
open IBLP GapStudy.Refutation
variable {m i j s t r u v n : ℕ}

structure Page where
  stop : ℕ
  atN : ℕ → ℕ
  row : ℕ → Line
  deriving Inhabited

abbrev Book := ℕ → Page

def Page.trim (p : Page) (n : ℕ) : Page :=
  ⟨n,fun i => if i≤n then p.atN i else 0,fun i => if i≤n then p.row i else default⟩

theorem Page.trim_trim (p : Page) (h : i ≤ j) : (p.trim j).trim i = p.trim i := by
  unfold trim
  congr 1 <;> funext z <;> split
  · exact if_pos (by omega : z≤j)
  · rfl
  · exact if_pos (by omega : z≤j)
  rfl

theorem Page.same {p q : Page} (e : p.stop=q.stop)
    (a : ∀ i, p.atN i=q.atN i) (h : ∀ i, p.row i=q.row i) : p=q := by
  obtain ⟨l,t,z⟩ := p
  obtain ⟨l',t',z'⟩ := q
  have v : l=l' := e
  have t2 : t=t' := funext a
  have t3 : z=z' := funext h
  rw [v,t2,t3]

def Book.limit (B : Book) (u n : ℕ) : Book :=
  fun s => if s<u then B s else if s=u then (B u).trim n else default

namespace Book
variable {B E : Book}

@[simp] theorem low (B : Book) (n : ℕ) (h : s<u) : limit B u n s=B s := by rw [limit,if_pos h]
@[simp] theorem at_end (B : Book) (u n : ℕ) :
    limit B u n u=(B u).trim n := by simp [limit]

theorem limit_low (B : Book) (n : ℕ) (h : s<u) (l : ℕ) :
    limit (limit B u n) s l = limit B s l := by
  funext i
  by_cases p : i<s
  · rw [low _ _ p,low _ _ (p.trans h),low _ _ p]
  simp only [limit,if_neg p]
  split
  · rfl
  rfl

theorem limit_self (B : Book) (u : ℕ) (h : i ≤ j) :
    limit (limit B u j) u i = limit B u i := by
  funext s
  rcases lt_trichotomy s u with p|rfl|p
  · rw [low _ _ p,low _ _ p,low _ _ p]
  · rw [at_end,at_end,at_end,Page.trim_trim _ h]
  simp [limit,p.ne',show ¬s<u by omega]

theorem limit_congr (old : ∀ l, l<u → B l=E l)
    (a : ∀ i, i≤n → (B u).atN i=(E u).atN i)
    (r : ∀ i, i≤n → (B u).row i=(E u).row i) :
    limit B u n = limit E u n := by
  funext s
  rcases lt_trichotomy s u with p|rfl|p
  · rw [low _ _ p,old s p,low _ _ p]
  · rw [at_end,at_end]
    refine Page.same ?_ ?_ ?_
    · rfl
    · intro i
      dsimp [Page.trim]
      split
      · exact a _ (by assumption)
      rfl
    intro i
    dsimp [Page.trim]
    split
    · exact r _ (by assumption)
    rfl
  simp [limit,p.ne',show ¬s<u by omega]

end Book

structure Mark (m : ℕ) where
  level : ℕ
  column : ℕ
  book : Book

def key (m : ℕ) (B : Book) (u i : ℕ) : Mark m := ⟨u,i,B.limit u (top m i)⟩

namespace Mark
variable {B : Book} {x y z : Mark m}

def prev (x y : Mark m) :=
  x.level < y.level ∧ 0 < x.column ∧ peak m x.column < (y.book x.level).stop ∧
    x = key m y.book x.level x.column

def same (x y : Mark m) :=
  x.level=y.level ∧ 0 < x.column ∧ x.column < y.column ∧
    x = key m y.book y.level x.column

theorem prev_prev (a : prev x y) (b : prev y z) : prev x z := by
  have t : y.book x.level = z.book x.level :=
    (congrArg (fun w => w.book x.level) b.2.2.2).trans (Book.low _ _ a.1)
  have e : key m y.book x.level x.column = key m z.book x.level x.column := by
    have p := congrArg Mark.book b.2.2.2
    rw [p,key,key]
    exact congrArg (Mark.mk _ _) (Book.limit_low _ _ a.1 _)
  exact ⟨a.1.trans b.1,a.2.1,by rw [← t]; exact a.2.2.1,a.2.2.2.trans e⟩

theorem prev_same (a : prev x y) (b : same y z) : prev x z := by
  have v := a.1.trans_eq b.1
  have t : y.book x.level = z.book x.level :=
    (congrArg (fun w => w.book x.level) b.2.2.2).trans (Book.low _ _ v)
  refine ⟨v,a.2.1,by rw [← t]; exact a.2.2.1,a.2.2.2.trans ?_⟩
  rw [congrArg Mark.book b.2.2.2,key,key]
  exact congrArg (Mark.mk _ _) (Book.limit_low _ _ v _)

theorem same_prev (a : same x y) (b : prev y z) : prev x z := by
  have l := a.2.2.1
  have k : peak m x.column < peak m y.column := Nat.succ_lt_succ (top_strict _ l)
  refine ⟨a.1.trans_lt b.1,a.2.1,by rw [a.1];exact k.trans b.2.2.1,a.2.2.2.trans ?_⟩
  rw [a.1,congrArg Mark.book b.2.2.2,key,key]
  exact congrArg (Mark.mk _ _) (Book.limit_self _ _ (top_mono l.le))

theorem same_same (a : same x y) (b : same y z) : same x z := by
  have l := a.2.2.1
  refine ⟨a.1.trans b.1,a.2.1,l.trans b.2.2.1,a.2.2.2.trans ?_⟩
  rw [b.1,congrArg Mark.book b.2.2.2,key,key]
  exact congrArg (Mark.mk _ _) (Book.limit_self _ _ (top_mono l.le))

theorem earlier (b : same y z) (a : prev x z) : prev x y := by
  have l := a.1
  have t : y.book x.level = z.book x.level :=
    (congrArg (fun w => w.book x.level) b.2.2.2).trans (Book.low _ _ l)
  refine ⟨l.trans_eq b.1.symm,a.2.1,by rw [t];exact a.2.2.1,a.2.2.2.trans ?_⟩
  rw [congrArg Mark.book b.2.2.2,key,key]
  exact congrArg (Mark.mk _ _) (Book.limit_low _ _ l _).symm

end Mark

abbrev lineages (m : ℕ) : Lineage where
  A := Mark m
  prior := fun i => if i then Mark.same else Mark.prev
  previous := Mark.earlier
  split := fun p s => p.1.ne s.1
  trans := by
    intro i j a b c h l
    cases i <;> cases j
    · exact Mark.prev_prev h l
    · exact Mark.prev_same h l
    · exact Mark.same_prev h l
    exact Mark.same_same h l

end GapStudy.Station
