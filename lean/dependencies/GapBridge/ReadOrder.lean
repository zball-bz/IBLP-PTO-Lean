import GapBridge.ReadKey

/-! Read the ordered coordinates through the bounded enumeration.
A finite digit used in a fitted key is strictly above the frozen prefix. -/
namespace OmegaY.PTO.Gap.Thin.ParamRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open ParameterRows (Edges Prices Restricted Allowed)
open GOneRead (L lcode point labels labels_inj number_point def_L projections decode_l
  shift wide pad pad_point pad_mono pad_bound pad_start pad_shift to_code down_equation strict lower drop_code)
variable {k : ℕ} {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : Edges H k} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}
noncomputable section

variable (h : letI := numOrder H; KeyDecode.Numbers A) {x y i p q : Num V}

theorem coord_lt (l : (readTable h R N e).Lt p q) :
    letI := numOrder H
    h.coord e p < h.coord e q := by
  letI := numOrder H
  change ∃ t, A.S t = p ∧ (A.zero = q ∨ ∃ b, A.S b = q ∧
    Sentence.decode (Tests V) (lcode A e) t b) at l
  rcases l with ⟨t,rfl,rfl|⟨b,rfl,l⟩⟩
  · rw [h.coord_zero,h.coord_succ]; exact WithTop.coe_lt_top _
  rw [h.coord_succ,h.coord_succ]
  exact WithTop.coe_lt_coe.mpr ((decode_l A e _ _).mp l).2

theorem coord_lt_back (gh : γ H < (e x).val)
    (fit : (readTable h R N e).Le p x)
    (l : letI := numOrder H; h.coord e p < h.coord e q) :
    (readTable h R N e).Lt p q := by
  letI := numOrder H
  change A.zero = p ∨ ∃ t, A.S t = p ∧ (t = x ∨
    Sentence.decode (Tests V) (lcode A e) t x) at fit
  rcases fit with rfl|⟨t,rfl,b⟩
  · rw [h.coord_zero] at l; exact (not_lt_of_ge le_top l).elim
  have gt : γ H < (e t).val := b.elim (fun a => a.symm ▸ gh)
    fun a => ((decode_l A e _ _).mp a).1
  refine ⟨t,rfl,?_⟩
  rcases h.pred q with z|⟨u,rfl⟩
  · exact .inl z.symm
  rw [h.coord_succ,h.coord_succ] at l
  exact .inr ⟨u,rfl,(decode_l A e _ _).mpr ⟨gt,WithTop.coe_lt_coe.mp l⟩⟩

theorem coord_limits (gh : γ H < (e x).val)
    (fit : (readTable h R N e).Le p x) (v : Axis H)
    (eq : letI := numOrder H; h.coord e p = ↑v) :
    γ H < v ∧ v ≤ (e x).val := by
  letI := numOrder H
  change A.zero = p ∨ ∃ t, A.S t = p ∧ (t = x ∨
    Sentence.decode (Tests V) (lcode A e) t x) at fit
  rcases fit with rfl|⟨t,rfl,b⟩
  · rw [h.coord_zero] at eq; exact (WithTop.coe_ne_top eq.symm).elim
  rw [h.coord_succ] at eq
  obtain rfl := WithTop.coe_injective eq
  rcases b with rfl|c
  · exact ⟨gh,le_rfl⟩
  exact ⟨((decode_l A e _ _).mp c).1,((decode_l A e _ _).mp c).2.le⟩

theorem key_fits (i : Num V) (gh : γ H < (e x).val)
    (f : (readTable h R N e).Fits p x) :
    PTO.Fits (attach (k:=k) H i (unpack h e p)) (e x).val := by
  letI := numOrder H
  have at_slot (j : Fin (k+1)) :=
    f (Sentence.num A j.val) ((h.agree _ _).mpr (h.numerals j.isLt))
  have bound (j : Fin (k+1)) (v : Axis H) (eq : unpack h e p j = ↑v) :
      γ H < v ∧ v ≤ (e x).val :=
    coord_limits h gh (at_slot j).1 v eq
  constructor
  · intro a b l
    rcases l.eq_or_lt with rfl|l
    · exact le_rfl
    cases b using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ l).elim
    | succ b =>
      cases a using Fin.cases with
      | zero =>
        change (↑(number H i) : WithTop (Axis H)) ≤ unpack h e p b
        cases eq : unpack h e p b with
        | top => exact le_top
        | coe v => exact WithTop.coe_le_coe.mpr ((number_lt H i).trans (bound b v eq).1).le
      | succ a =>
        change unpack h e p a ≤ unpack h e p b
        have u := h.numerals (show a.val < b.val from Fin.succ_lt_succ_iff.mp l)
        apply le_of_not_gt
        intro lt
        exact (at_slot b).2 _ ((h.agree _ _).mpr u)
          (coord_lt_back h gh (at_slot b).1 lt)
  · intro j v eq
    cases j using Fin.cases with
    | zero =>
      rw [attach_zero] at eq
      obtain rfl := WithTop.coe_injective eq
      exact ((number_lt H _).trans gh).le
    | succ j => exact (bound j v eq).2

theorem key_lt (l : (readTable h R N e).Earlier p q) :
    unpack (k:=k) h e p < unpack h e q := by
  letI := numOrder H
  obtain ⟨j,lt,d,pre⟩ := l
  obtain ⟨a,rfl⟩ := h.earlier (k+1) j ((h.agree _ _).mp lt)
  refine ⟨a,?_,coord_lt h d⟩
  intro v b
  exact congrArg (h.coord e) (pre _ ((h.agree _ _).mpr
    (h.numerals (show v.val < a.val from b))))

theorem key_eq (d : (readTable h R N e).Equal p q) :
    unpack (k:=k) h e p = unpack h e q := by
  letI := numOrder H
  funext j
  exact congrArg (h.coord e) (d (Sentence.num A j.val) ((h.agree _ _).mpr (h.numerals j.isLt)))

theorem high_fits (i : Num V) (gh : γ H < (e x).val)
    (d : (readTable h R N e).High p) :
    PTO.Fits (attach (k:=k) H i (unpack h e p)) (e x).val := by
  apply key_fits h (R:=R) (N:=N) i gh
  intro j b
  refine ⟨.inl (d j b),?_⟩
  intro v _ lt
  have l := coord_lt h lt
  change letI := numOrder H
         h.coord e (Digit A p j) < h.coord e (Digit A p v) at l
  letI := numOrder H
  have z : A.zero = Digit A p j := d j b
  rw [← z,h.coord_zero] at l
  exact (not_lt_of_ge le_top l).elim

theorem weaken (hi : E < a H) (rows : Restricted H N A R)
    (fit : (readTable h R N e).Fits p x)
    (smaller : (readTable h R N e).Earlier p q ∨ (readTable h R N e).Equal p q)
    (pos : atom h R N e i q x y) : atom h R N e i p x y := by
  letI := numOrder H
  obtain ⟨l,gh,w⟩ := pos
  have below := (e y).property.trans hi.le
  obtain ⟨_,xy,_,req⟩ := (rows _ below _ _).mp w
  have cmp : price (k:=k) H i (unpack h e p) ≤ price H i (unpack h e q) := by
    rcases smaller with a|a
    · exact (price_lower (.inr ⟨rfl,key_lt h a⟩)).le
    rw [key_eq h a]
  refine ⟨l,gh,(rows _ below _ _).mpr ⟨l,xy,key_fits h i gh fit,?_⟩⟩
  intro m D c v good sub
  exact req m D c v good fun j t u r => (sub j t u r).trans_le cmp

end
#print axioms key_lt
#print axioms key_fits
#print axioms weaken
end OmegaY.PTO.Gap.Thin.ParamRead
