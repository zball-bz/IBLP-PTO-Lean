import PanelCut.Questions

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

def extendWord (a : ℕ) (c : ℕ) :=
  let i := c.unpair.1
  let w := c.unpair.2
  let t := (nums a).take i
  encode (t++List.replicate (i-t.length) 0++[w])
theorem word_pr : Primrec₂ extendWord := by
  have i := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd (α:=ℕ)))
  have v := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd (α:=ℕ)))
  have t := Primrec.list_take.comp i (nums_rec.comp Primrec.fst)
  exact Primrec₂.mk (Primrec.encode.comp (Primrec.list_append.comp
    (Primrec.list_append.comp t (History.PR.replicate.comp (Primrec.nat_sub.comp i
      (Primrec.list_length.comp t)) (Primrec.const 0))) (Primrec.list_cons.comp v (Primrec.const []))))
abbrev patch (A : World) (l i x : A.N) := lift₂ word_pr.to_comp A l (A.raw.pair i x)
theorem patch_def {Γ : Context} {l i x : Value Γ} (a : Term Γ l) (b : Term Γ i) (c : Term Γ x) :
    Term Γ (fun A w => patch A (l A w) (i A w) (x A w)) := lift₂_def _ a (b.pair c)

theorem patch_std (l i x : ℕ) :
    nums (patch genuine l i x)=(nums l).take i ++List.replicate (i-((nums l).take i).length) 0++[x] := by
  rw [patch,pair_std,eval_lift₂]
  simp only [extendWord,Nat.unpair_pair,read_nums]

theorem len_fill (l i : ℕ) :
    ((nums l).take i ++List.replicate (i-((nums l).take i).length) 0).length=i := by
  rw [List.length_append,List.length_replicate,List.length_take]
  omega

theorem patch_read (A : World) : ∀ l i x j, (j=i → nth A (patch A l i x) j=x) ∧
    (j < i → nth A (patch A l i x) j=nth A l j) ∧ (i<j → nth A (patch A l i x) j=0) := by
  apply Arith.transfer (P:=fun A => ∀ l i x j, (j=i → nth A (patch A l i x) j=x) ∧
    (j < i → nth A (patch A l i x) j=nth A l j) ∧ (i<j → nth A (patch A l i x) j=0))
  · route_form
  intro l i x j
  rw [lt_std,lt_std,nth_std,nth_std,patch_std]
  refine ⟨?_,?_,?_⟩
  · rintro rfl
    rw [List.getElem?_append_right (len_fill l j).le,len_fill,Nat.sub_self]
    rfl
  · intro g
    rw [List.getElem?_append_left (by rw [len_fill];exact g)]
    rcases lt_or_ge j (nums l).length with b|b
    · rw [List.getElem?_append_left (by rw [List.length_take];exact lt_min_iff.mpr ⟨g,b⟩),List.getElem?_take_of_lt g]
    rw [List.getElem?_append_right (by rw [List.length_take];exact (min_le_right _ _).trans b),List.getElem?_eq_none b]
    simp [List.getElem?_replicate]
    split <;> rfl
  intro h
  rw [List.getElem?_eq_none (by rw [List.length_append,len_fill,List.length_singleton];exact h)]
  rfl

abbrev flag (A : World) (s i : A.N) := A.raw.left (flags A s i)
abbrev fire (A : World) (s i : A.N) := A.raw.left (A.raw.right (flags A s i))
abbrev entry (A : World) (n o h r : A.N) := A.raw.pair 1 (A.raw.pair n (A.raw.pair o (A.raw.pair h r)))
abbrev fork (A : World) (s i z : A.N) :=
  A.raw.pair (raw A s) (A.raw.pair i (patch A (table A s) i z))

def trim (A : World) (s i n o h r : A.N) :=
  normalizeBoard A (fork A s i (entry A n o h r))

theorem flag_def : DefBinary flag := fun _ _ _ a b => (node_def a b).right.left
theorem fire_def : DefBinary fire := fun _ _ _ a b => (node_def a b).right.right.left
theorem entry_def {Γ : Context} {n o h r : Value Γ} (h0 : Term Γ n) (h1 : Term Γ o) (h2 : Term Γ h) (h3 : Term Γ r) :
    Term Γ (fun A w => entry A (n A w) (o A w) (h A w) (r A w)) := by
  unfold entry
  route_form

theorem fork_def {Γ : Context} {s i z : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) (h2 : Term Γ z) :
    Term Γ (fun A w => fork A (s A w) (i A w) (z A w)) := by
  unfold fork
  route_form

theorem trim_def {Γ : Context} {s i n o h r : Value Γ} (h0 : Term Γ s) (h1 : Term Γ i) (h2 : Term Γ n) (h3 : Term Γ o) (h4 : Term Γ h) (h5 : Term Γ r) :
    Term Γ (fun A w => trim A (s A w) (i A w) (n A w) (o A w) (h A w) (r A w)) := by
  unfold trim
  route_form


#print axioms patch_read
#print axioms trim_def

end
end GapStudy.ThreeSort.Local.Arith.Moves
