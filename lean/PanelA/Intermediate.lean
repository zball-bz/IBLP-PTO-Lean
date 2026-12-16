import PanelA.Address

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable IBLP.WF030
open scoped Classical

theorem inner_rec : Primrec₂ (fun a i => encode
    (inner (History.diagram a) (Nat.unpair i).1 (Nat.unpair i).2)) :=
  let z := Primrec.unpair.comp (Primrec.snd (α:=ℕ))
  Primrec₂.mk (Primrec.encode.comp (History.PR.inner_pr.comp
    ((History.diagram_pr.comp Primrec.fst).pair (Primrec.fst.comp z)) (Primrec.snd.comp z)))

theorem path_rec : Primrec₂ (fun a i => pathAt (Nat.unpair a).1
    (nums (Nat.unpair a).2) (Nat.unpair i).1 (Nat.unpair i).2) :=
  let f := Primrec.unpair.comp (Primrec.fst (β:=ℕ))
  let z := Primrec.unpair.comp (Primrec.snd (α:=ℕ))
  Primrec₂.mk (Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (Primrec.list_cons.comp (Primrec.fst.comp f) (nums_rec.comp (Primrec.snd.comp f)))
    (Primrec.snd.comp z)) (Primrec.fst.comp z))

abbrev between (A : World) (X x y : A.N) := lift₂ inner_rec.to_comp A X (A.raw.pair x y)
abbrev atStep (A : World) (x l y i : A.N) :=
  lift₂ path_rec.to_comp A (A.raw.pair x l) (A.raw.pair y i)
abbrev side (A : World) (k i j : A.N) :=
  atStep A (φ A k (pivot A (row A (X A k) i))) (pad A k i)
    (φ A k (center A (row A (X A k) i))) j
abbrev mid (A : World) (k s t y : A.N) :=
  between A (raw A t) (φ A k (q A s y)) (φ A k y)
abbrev midLen (A : World) (k s t y : A.N) := len A (mid A k s t y)
abbrev part (A : World) (k s t y j : A.N) :=
  atStep A (φ A k (q A s y)) (mid A k s t y) (φ A k y) j
def width (A : World) (k s t i : A.N) :=
  if hot A s i then midLen A k s t (rho A s i) else 0

theorem between_def {Γ : Context} {x i j : Value Γ} (d : Term Γ x)
    (a : Term Γ i) (b : Term Γ j) : Term Γ (fun A w => between A (x A w) (i A w) (j A w)) :=
  lift₂_def _ d (a.pair b)
theorem atStep_def {Γ : Context} {x l y i : Value Γ} (d : Term Γ x)
    (a : Term Γ l) (b : Term Γ y) (c : Term Γ i) :
    Term Γ (fun A w => atStep A (x A w) (l A w) (y A w) (i A w)) :=
  lift₂_def _ (d.pair a) (b.pair c)
theorem side_def {Γ : Context} {k i j : Value Γ} (h0 : Term Γ k) (h1 : Term Γ i) (h2 : Term Γ j) :
    Term Γ (fun A w => side A (k A w) (i A w) (j A w)) := by
  unfold side
  route_form

theorem mid_def {Γ : Context} {k s t y : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ y) :
    Term Γ (fun A w => mid A (k A w) (s A w) (t A w) (y A w)) := by
  unfold mid
  route_form

theorem midLen_def {Γ : Context} {k s t y : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ y) :
    Term Γ (fun A w => midLen A (k A w) (s A w) (t A w) (y A w)) := by
  unfold midLen
  route_form

theorem part_def {Γ : Context} {k s t y j : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ y) (h4 : Term Γ j) :
    Term Γ (fun A w => part A (k A w) (s A w) (t A w) (y A w) (j A w)) := by
  unfold part
  route_form


theorem if_def {Γ : Context} {p : Pred Γ} {x y : Value Γ}
    {δ : ∀ A w, Decidable (p A w)} (a : Def Γ p) (b : Term Γ x) (c : Term Γ y) :
    Term Γ (fun A w => @ite _ (p A w) (δ A w) (x A w) (y A w)) := by
  intro Δ π m z k
  refine (((a.comp m).imp (b m k)).and ((a.comp m).neg.imp (c m k))).congr ?_
  intro A u
  by_cases l : p A (π A u) <;> simp only [l,if_true,if_false,not_true_eq_false,not_false_eq_true,
    false_implies,true_implies,and_true,true_and]

theorem width_def {Γ : Context} {k s t i : Value Γ} (a : Term Γ k) (b : Term Γ s)
    (c : Term Γ t) (d : Term Γ i) : Term Γ (fun A w =>
      width A (k A w) (s A w) (t A w) (i A w)) :=
  if_def (hot_def b d) (midLen_def a b c (rho_def b d)) zero_def

@[simp] theorem between_std (a x y : ℕ) :
    between genuine a x y=encode (inner (History.diagram a) x y) := by
  simp only [between,↓pair_std,eval_lift₂,Nat.unpair_pair]
@[simp] theorem atStep_std (x l y i : ℕ) :
    atStep genuine x l y i=pathAt x (nums l) y i := by
  simp only [atStep,↓pair_std,eval_lift₂,Nat.unpair_pair]

@[simp] theorem side_std (k i j : ℕ) : side genuine k i j=(blockAt k).side i j := by
  simp only [side,atStep_std,φ_std,pad_std,read_nums,row_std,pivot,center,eval_lift,
    rowCode,read_code]
  rfl

#print axioms side_std
#print axioms width_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
