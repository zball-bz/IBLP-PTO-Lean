import Carry.Exact

/-! The windows strictly increase. The only comparison with one fewer
physical band which is still needed is the stated cofinality condition. -/
namespace OneY.PairPTO.Window
open Ordinal
variable {r H : ℕ}

theorem trim_model {K : ℕ} (f : ℕ → Point r K)
    (inc : ∀ {a b}, a<b → b<H+2 → lt (f a) (f b))
    (base : ∀ {i p}, Admits r H i p → p≤H → Use i (f p) (f H) (f (H+1))) :
    ∃ A : Model r H (Point r K) lt, A.init=f ∧ A.edge=Use := by
  classical
  refine ⟨⟨Use,f,inc,base,lt_trans,fun l e => e.weaker l,Use.trans,?_⟩,rfl,rfl⟩
  intro v c u k t _ cu _ mono _ tc ed
  let s := (Finset.range u).image v
  have mem (a) (l : a<u) : v a ∈ s :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr l)
  have lower (x) (m : x∈s) : lt x (v u) := by
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp m
    exact mono _ _ (Finset.mem_range.mp h) le_rfl
  obtain ⟨g,sm,low,fix,_,inside,ends⟩ := reflect s (mem _ cu) lower ed
  refine ⟨g ∘ v,fun a b ab l => sm _ (mem _ (ab.trans l)) _ (mem _ l)
    (mono _ _ ab l.le),fun a l => low _ (mem _ l),
    fun a l => fix _ (mem _ (l.trans cu)) (mono _ _ l cu.le),?_,?_⟩
  · intro i p x y _ _ px xy yu e
    exact inside i _ _ _ (mem _ (by omega)) (mem _ (xy.trans yu)) (mem _ yu) e
  intro i p x _ _ px xu req e
  exact ends i _ _ (mem _ (by omega)) (mem _ xu)
    (req.imp_right fun w => ⟨w.1,mono _ _ w.2 (by omega)⟩) e

theorem room (r H : ℕ) :
    ∃ A : Model r H (Point r (H+1)) lt, lt (A.init (H+1)) (right r (H+1)) := by
  let M := model r (H+1)
  have p : Admits r (H+1) r H := ⟨by omega,.inr (by omega)⟩
  have easy : H≤H+1 := Nat.le_succ _
  obtain ⟨g,inc,ends,_,_,last⟩ := M.answer M.init (H+1) (H+2) r H le_rfl
    (Nat.lt_succ_self _) (fun _ _ => rfl)
    (fun _ _ a b => M.start a (by omega)) p easy (M.base p easy)
  let f := fun j => if j<H then g j else if j=H then g (H+1) else M.init (H+1)
  have e : f H=g (H+1) := by simp [f]
  have d : f (H+1)=M.init (H+1) := by simp [f]
  have up : ∀ {a b}, a<b → b<H+2 → lt (f a) (f b) := by
    intro a b ab hi
    by_cases u : b<H
    · rw [show f a=g a from if_pos (by omega),show f b=g b from if_pos u]
      exact inc _ _ ab (by omega)
    rcases lt_or_eq_of_le (show b≤H+1 by omega) with l|q
    · rw [show b=H by omega,e,show f a=g a from if_pos (by omega)]
      exact inc _ _ (by omega) (by omega)
    rw [q,d]
    rcases lt_or_eq_of_le (show a≤H by omega) with l|l
    · rw [show f a=g a from if_pos l];exact ends _ (by omega)
    rw [l,e];exact ends _ (by omega)
  have base : ∀ {i t}, Admits r H i t → t≤H → Use i (f t) (f H) (f (H+1)) := by
    intro i t w tv
    obtain ⟨v,u⟩ := w
    rw [e,d]
    let j := if t<H then t else H+1
    have jv : j≤H+1 := by unfold j;split <;> omega
    have ju : Admits r (H+1) i j := by
      refine ⟨v,?_⟩;unfold j;rcases u with u|u
      · exact .inl u
      · right;rw [if_pos u];omega
    have lt : i<r ∨ i=r ∧ j<H := by unfold j;rcases u with u|u <;> split <;> omega
    have m : f t=g j := by unfold f j;split_ifs <;> first | rfl | omega
    rw [m]
    exact last i j (H+1) ju le_rfl jv (by omega) lt (M.base ju jv)
  obtain ⟨A,eq,_⟩ := trim_model f up base
  refine ⟨A,?_⟩
  rw [eq,d]
  have eq' : M.init (H+1)=left r (H+1) := Point.ext (orig_at _ _ (by omega))
  rw [eq']
  exact lt_initial _ _

theorem grows (r H : ℕ) : orderType r H<orderType r (H+1) := by
  obtain ⟨A,z⟩ := room r H
  have later : lt (A.embed (right r H)) (right r (H+1)) := by rwa [A.embed_right]
  apply lt_of_le_of_lt _ (typein_lt_type lt (right r (H+1)))
  let f : Point r H → {x : Point r (H+1) // lt x (right r (H+1))} :=
    fun x => ⟨A.embed x,by
      rcases top x with eq|l
      · rw [eq];exact later
      exact lt_trans (A.moves l) later⟩
  let e : (@lt r H) ↪r Subrel lt (fun x => lt x (right r (H+1))) :=
    ⟨⟨f,fun _ _ h => A.unique (congrArg Subtype.val h)⟩,A.faithful⟩
  exact e.ordinal_type_le

noncomputable def ceiling (r : ℕ) := ⨆ H : ℕ, orderType r H

theorem strict (r H : ℕ) : orderType r H<ceiling r :=
  (grows r H).trans_le (le_ciSup bddAbove_of_small _)

theorem upper (r : ℕ) : ceiling r ≤ seedRank (r+3) :=
  ciSup_le fun h => (below r h).le

theorem cofinal (r : ℕ) :
    ceiling r ≤ seedRank (r+2) ↔ ∀ H, ∃ N, orderType r H ≤
      roundRank (s:=r+1) (Nat.zero_lt_succ _) N := by
  constructor
  · intro h H
    by_contra! e
    have a : seedRank (r+2) ≤ orderType r H :=
      (rounds_lub (Nat.zero_lt_succ r)).2 (by rintro _ ⟨n,rfl⟩;exact (e n).le)
    exact (strict r H).not_ge (h.trans a)
  intro h
  apply ciSup_le
  intro i
  obtain ⟨n,b⟩ := h i
  exact b.trans (roundRank_lt (Nat.zero_lt_succ r) n).le

#print axioms grows
#print axioms strict
#print axioms cofinal
end OneY.PairPTO.Window
