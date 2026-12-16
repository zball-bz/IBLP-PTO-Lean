import GapBridge.IterFormula

/-! Internal length induction establishes existence and uniqueness in the
one set-sized pool. Reading its agreeing fragments gives a single real. -/
namespace OmegaY.PTO.Gap.Thin.Tower
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct BoundedDef Function
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open _root_.OmegaY.PTO.Gap.Tower
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
  {Γ : Set (X → U)} {A : Raw (Tests V)} {k : ℕ}

variable {p e g g' Z : U} {t l l' r x : Num V}
    (fr : Frame V (fun _ => True))
    (pair : PairGraph.Defines H A.pair)
    (h : letI := numOrder H; KeyDecode.Numbers A)

theorem rule_agree (h : letI := numOrder H; KeyDecode.Numbers A)
    {f f' : Num V → Num V → Num V → Prop}
    (a : letI := numOrder H; ∀ v, v<t → ∀ s, f v s = f' v s) :
    (∃ w, A.S w=t ∧ action A (read V e) r (f w (A.S r)) x) ↔
      ∃ w, A.S w=t ∧ action A (read V e) r (f' w (A.S r)) x := by
  letI := numOrder H
  apply exists_congr
  intro u
  apply and_congr_right
  intro b
  rw [a u ((h.step u).trans_eq b) _]

include h in
theorem rule_same (a : letI := numOrder H; ∀ v, v<t → ∀ s,
    row A (read V g) v s = row A (read V g') v s) :
    rule A p e g t r x ↔ rule A p e g' t r x :=
  or_congr Iff.rfl (rule_agree h a)

include h in
theorem add_row (a : ValidUntil A p e H g l)
    (b : ∀ x, read V g' x ↔ output A p e H g l x) :
    ValidUntil A p e H g' (A.S l) := by
  letI := numOrder H
  have o (t s i) : row A (read V g') t s i ↔
      t<l ∧ row A (read V g) t s i ∨ t=l ∧ rule A p e g l s i := by
    rw [row,b,output,A.left_pair,A.right_pair,A.left_pair,A.right_pair];rfl
  have old (v) (lt : v<l) (s) : row A (read V g') v s = row A (read V g) v s :=
    funext fun x => propext (by rw [o];simp [lt,lt.ne])
  intro t d s x
  have le := (h.lt_succ _ _).mp d
  have rel : rule A p e g' t s x ↔ rule A p e g t s x :=
    rule_same h (fun v l => old v (lt_of_lt_of_le l le))
  rw [rel,o]
  rcases le.lt_or_eq with u|rfl
  · simp [u,u.ne,a t u s x]
  simp

include fr pair h in
theorem all_rows (z : Closed H (output A p e H) Z) (l : Num V) :
    ∃ g, Mem V g Z ∧ ValidUntil A p e H g l := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  letI := fr.sorts.num
  let P := fun l => ∃ g, Mem V g Z ∧ ValidUntil A p e H g l
  have d : Def V {nat} P :=
    PacketTower.exists_mem (Γ:={nat}) (P:=fun y => ValidUntil A p e H y.2 y.1) (Term.const Z)
      (valid_small p e pair h (Term.snd _ id)
        ((show Calc H {nat} (id : Num V → Num V) from Eval.number H (.inl rfl)).fst id))
  refine fr.aca.ti P (d.reals H) ?_ l
  intro v ih
  rcases h.pred v with a|⟨w,rfl⟩
  · subst v
    exact ⟨_,z.1,fun i b => (h.zero i ((h.agree _ _).mpr b)).elim⟩
  obtain ⟨g,m,u⟩ := ih _ ((h.agree _ _).mpr (h.step w))
  obtain ⟨r,t,v⟩ := z.2 g m w
  exact ⟨r,t,add_row h u v⟩

include fr pair h in
theorem coherent (a : ValidUntil A p e H g l) (b : ValidUntil A p e H g' l') :
    letI := numOrder H
    ∀ t, t<l → t<l' → ∀ s x, row A (read V g) t s x ↔ row A (read V g') t s x := by
  letI := numOrder H
  letI : Nonempty U := ⟨H.omega⟩
  letI := fr.sorts.num
  let P := fun t => t<l → t<l' → ∀ s x,
    row A (read V g) t s x ↔ row A (read V g') t s x
  have d : Def V {nat} P := by
    have t : Calc H {nat} (id : Num V → Num V) := Eval.number H (.inl rfl)
    refine (Eval.num_lt t (Eval.constant H l)).imp
      ((Eval.num_lt t (Eval.constant H l')).imp (GOneRead.all_num H ?_))
    intro Y Δ π m s v
    refine GOneRead.all_num H ?_
    intro Z Θ ρ n x w
    exact (row_small pair (Term.const g) ((m.trans n).num t)
      (n.num (Eval.number H v)) (Eval.number H w)).iff
      (row_small pair (Term.const g') ((m.trans n).num t)
        (n.num (Eval.number H v)) (Eval.number H w))
  apply fr.aca.ti P (d.reals H)
  intro u ih al bl s x
  rw [a _ al,b _ bl]
  apply rule_same h
  intro i lt r
  exact funext fun y => propext (ih i ((h.agree _ _).mpr lt) (lt.trans al) (lt.trans bl) r y)

include fr pair h in
theorem value (z : Closed H (output A p e H) Z) (a : ValidUntil A p e H g l)
    (low : letI := numOrder H; t < l) (s x : Num V) :
    row A (whole A p e H Z) t s x ↔ row A (read V g) t s x := by
  letI := numOrder H
  rw [row,whole,A.left_pair]
  constructor
  · rintro ⟨v,_,b,f⟩
    exact (coherent fr pair h b a t (h.step _) low s x).mp f
  intro q
  obtain ⟨v,m,b⟩ := all_rows fr pair h z (A.S t)
  exact ⟨v,m,b,(coherent fr pair h b a t (h.step _) low s x).mpr q⟩

include fr pair h in
theorem reads (z : Closed H (output A p e H) Z) :
    Iter A (read V p) (read V e) (whole A p e H Z) := by
  letI := numOrder H
  constructor
  · intro s x
    obtain ⟨g,_,v⟩ := all_rows fr pair h z (A.S A.zero)
    rw [value fr pair h z v (h.step _),v _ (h.step _),rule]
    simp [h.ne_zero]
  intro t s i
  obtain ⟨g,_,v⟩ := all_rows fr pair h z (A.S (A.S t))
  rw [value fr pair h z v (h.step _),v _ (h.step _),rule]
  have earlier : row A (whole A p e H Z) t (A.S s) = row A (read V g) t (A.S s) :=
    funext fun x => propext (value fr pair h z v ((h.step _).trans (h.step _)) _ x)
  rw [earlier]
  simp [h.ne_zero,h.inj.eq_iff]

theorem iterates (M : Model true k V)
    (F : Frame V (fun _ => True)) (pair : PairGraph.Defines M.toHeadData A.pair)
    (h : letI := numOrder M.toHeadData; KeyDecode.Numbers A) : Iteration A (Reals V) := by
  rintro _ ⟨p,_,rfl⟩ _ ⟨e,_,rfl⟩
  obtain ⟨Z,c⟩ := pool M (output_small p e pair h)
  exact ⟨_,whole_real p e pair h Z,reads F pair h c⟩

#print axioms iterates
end OmegaY.PTO.Gap.Thin.Tower
