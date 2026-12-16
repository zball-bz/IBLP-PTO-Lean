import ZThree.DoubleGuard

/-! The output variable is fresh even at the comparison of the
two defining predicates. The bounds on the formula depth and
on the three parameter widths are independent. -/
namespace GapStudy.ThreeSort.Double
open Function Tagged OneY.PairPTO.ACA.Second Formula
variable {U : Type} {W : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {h : Sorted W}
    {s : Slots} {ρ : Env (model h)} {j n d r : ℕ} {g t : Option ℕ}
    {k : Kind} {p q : Front}

def own (k : Kind) (t : Option ℕ) :=
  match k with
  | .num => test none 0
  | .real => test t 0

def write (g t : Option ℕ) (k : Kind) (p : Front) (d : ℕ) (s : Slots) : Formula :=
  .ex 0 (.and (tag (KindIndex k+1) 0) (.and (own k t)
    (sortedAll (KindIndex k) (d+2) (both (.rel (3+KindIndex k) (d+2) 0)
      (region g p (s.push k (d+2)))))))

theorem write_struct (g t : Option ℕ) (k : Kind) (p : Front) (d : ℕ) (s : Slots) :
    (write g t k p d s).Real W D σ ζ ↔
      ∃ y : dom W (KindIndex k+1), (own k t).Real W D (update σ 0 y.val) ζ ∧
      ∀ x : dom W (KindIndex k), W (3+KindIndex k) x.val y.val ↔
        (region g p (s.push k (d+2))).Real W D
          (update (update σ 0 y.val) (d+2) x.val) ζ := by
  simp (disch:=omega) only [write,Real,tag,update_self,sortedAll_real,both_real,update_of_ne,
    dom,Subtype.exists,Subtype.forall,exists_prop]

theorem write_real (g t : Option ℕ) (k : Kind) (p : Front) (i : depth p.full≤d)
    (w : s.fresh (d+1)) (e : s.agrees h σ ρ (span p)) :
    (write g t k p d s).Real W D σ ζ ↔ finds (keep h g) (keep h t) ρ k p := by
  have l := (w.push k).weaken i
  rw [write_struct]
  cases k with
  | num =>
    refine exists_congr fun y : dom W 1 => and_congr (iff_of_true rfl trivial) ?_
    refine forall_congr' fun x : dom W 0 => iff_congr Iff.rfl ?_
    exact region_real g p l (((e.change w (by omega : 0<d+1+2) y.val).change w
      (by omega : d+2<d+1+2) x.val).upN (update_self _ _ _))
  | real =>
    refine exists_congr fun y : dom W 2 => and_congr (test_iff t 0 y (update_self _ _ _)) ?_
    refine forall_congr' fun x : dom W 1 => iff_congr Iff.rfl ?_
    exact region_real g p l (((e.change w (by omega : 0<d+1+2) y.val).change w
      (by omega : d+2<d+1+2) x.val).upR (update_self _ _ _))

def checkPair (g : Option ℕ) (k : Kind) (p q : Front) (d : ℕ) (s : Slots) :=
  sortedAll (KindIndex k) (d+2)
    (both (region g p (s.push k (d+2))) (.neg (region g q (s.push k (d+2)))))

theorem checkPair_real (g : Option ℕ) (k : Kind) (p q : Front)
    (i : depth p.full≤d) (j : depth q.full≤d)
    (w : s.fresh (d+1)) (e : s.agrees h σ ρ (max (span p) (span q))) :
    (checkPair g k p q d s).Real W D σ ζ ↔ decides (keep h g) ρ k p q := by
  refine sorted_lower (W:=W) (D:=D) (ζ:=ζ)
    (child:=fun s => both (region g p s) (.neg (region g q s)))
    (pred:=fun η => read (keep h g) η p ↔ ¬read (keep h g) η q) k w e ?_
  intro σ s ρ f a
  rw [both_real,Real]
  exact iff_congr (region_real g p (f.weaken i) (a.weaken (Nat.le_max_left ..)))
    (not_congr (region_real g q (f.weaken j) (a.weaken (Nat.le_max_right ..))))

#print axioms write_real
#print axioms checkPair_real
end GapStudy.ThreeSort.Double
