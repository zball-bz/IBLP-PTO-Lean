import Carry.Geometric

/-! One extra public root builds a full finite initial row at any width. -/
namespace OneY.PairPTO.Window.Stamp
variable {r H n x y p i : ℕ}

noncomputable def seed (r H : ℕ) := model r (H+1)

structure Chain (r H n : ℕ) (f : ℕ → Point r (H+1)) : Prop where
  pins : ∀ b, b<H+1 → f b=(seed r H).init b
  mono : ∀ {x y}, x<y → y<H+1+n → lt (f x) (f y)
  front : ∀ {x}, x<H+1+n → lt (f x) ((seed r H).init (H+1))
  each : ∀ {i p x y}, Admits r H i p → p≤x → H+1≤x → x<y → y<H+1+n →
           Use i (f p) (f x) (f y)
  last : ∀ {i p x}, Admits r H i p → p≤x → H+1≤x → x<H+1+n →
           Use i (f p) (f x) ((seed r H).init (H+1))

theorem chain (r H n : ℕ) : ∃ f, Chain r H n f := by
  classical
  let B := seed r H
  induction n with
  | zero =>
    exact ⟨B.init,fun _ _ => rfl,fun h l => B.start h (by omega),fun h => B.start h (by omega),
      by intros;omega,by intros;omega⟩
  | succ n ih =>
    obtain ⟨f,h⟩ := ih
    let m := H+1+n
    let c := B.init (H+1)
    let u := B.init (H+2)
    let s := insert c ((Finset.range m).image f)
    have cm : c∈s := Finset.mem_insert_self _ _
    have has (z) (l : z<m) : f z ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.mpr l))
    have cu : lt c u := B.start (by omega) (by omega)
    have bd : ∀ z ∈ s, lt z u := by
      intro z a
      rcases Finset.mem_insert.mp a with rfl|b
      · exact cu
      obtain ⟨x,p,rfl⟩ := Finset.mem_image.mp b
      exact lt_trans (h.front (Finset.mem_range.mp p)) cu
    have pay : Use r (B.init H) c u :=
      B.base ⟨Nat.lt_succ_self _,Or.inr (Nat.lt_succ_self _)⟩ (by omega)
    obtain ⟨g,sm,below,fixed,_,inside,ends⟩ := reflect s cm bd pay
    let w := fun x => if x<m then f x else g c
    have stay (x) (b : x<m) : w x=f x := if_pos b
    have hold (x) (b : x<m) : g (f x) = f x := fixed _ (has _ b) (h.front b)
    have fresh : w m=g c := if_neg (Nat.lt_irrefl _)
    have high (x) (b : x<m) : lt (f x) (g c) := by
      have := (show lt (g (f x)) (g c) from by
        exact sm _ (has _ b) _ cm (h.front b))
      rwa [hold _ b] at this
    refine ⟨w,?_,?_,?_,?_,?_⟩
    · intro x l
      exact (stay _ (by unfold m;omega)).trans (h.pins _ l)
    · intro x y xy by'
      change y<m+1 at by'
      rw [stay _ (by omega)]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ by') with a|rfl
      · rw [stay y a];exact h.mono xy a
      rw [fresh];exact high _ xy
    · intro x l
      change x<m+1 at l
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
      · rw [stay x a];exact h.front a
      rw [fresh];exact below _ cm
    · intro i p x y ad px ax xy l
      change y<m+1 at l
      have xm : x<m := by omega
      have pm := px.trans_lt xm
      rw [stay _ xm,stay _ pm]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
      · rw [stay y a];exact h.each ad px ax xy a
      have ret := inside i _ _ _ (has _ pm) (has _ xm) cm (h.last ad px ax xm)
      rw [hold _ pm,hold _ xm] at ret
      rwa [fresh]
    intro i p x ad px ax l
    change x<m+1 at l
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with a|rfl
    · rw [stay _ a,stay _ (px.trans_lt a)];exact h.last ad px ax a
    rw [fresh]
    by_cases eq : p=m
    · subst p
      have lo : i<r := ad.2.resolve_right (by unfold m;omega)
      have top : Use i c c u := pay.down lo
      rw [fresh]
      exact ends i _ _ cm cm (Or.inl lo) top
    have pl : p<m := by omega
    have req : i<r ∨ i=r ∧ lt (f p) (B.init H) := by
      rcases ad.2 with j|j
      · exact .inl j
      rcases (Nat.le_of_lt_succ ad.1).eq_or_lt with o|o
      · refine Or.inr ⟨o,?_⟩
        rw [h.pins _ (by omega)]
        exact B.start j (by omega)
      exact .inl o
    have top : Use i (f p) c u := by
      rcases ad.2 with lo|lo
      · exact (pay.down lo).weaker (h.front pl)
      rw [h.pins _ (by omega)]
      exact B.base ⟨ad.1,Or.inr (by omega)⟩ (by omega)
    have ans := ends i _ _ (has _ pl) cm req top
    rw [hold _ pl] at ans
    rwa [stay _ pl]

#print axioms chain
end OneY.PairPTO.Window.Stamp
