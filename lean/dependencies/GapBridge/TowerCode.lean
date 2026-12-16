import GapBridge.Iteration

/-!
# Uniform primitive recursion for a tower of coefficient orders

Every recursive comparison on input (x,y) needs the previous table
only at indices strictly below max(x,y). A common finite square can
therefore be reused at every smaller height.
-/
namespace OmegaY.PTO.Gap.Tower
open OneY.PairPTO OneY.PairPTO.ACA Power
open scoped Classical
noncomputable section

abbrev RelN := ℕ → ℕ → Prop
abbrev Matrix := List (List Bool)
def grid (b : ℕ) (L : RelN) : Matrix :=
  (List.range b).map fun x => (List.range b).map fun y => decide (L x y)
def value (m : Matrix) (x y : ℕ) := ((m.getD x []).getD y false)=true
def tower (B : RelN) : ℕ → RelN
  | 0 => B
  | n+1 => cmp (tower B n)

def matrices (B : RelN) (b : ℕ) : ℕ → Matrix
  | 0 => grid b B
  | n+1 => grid b (cmp (value (matrices B b n)))

theorem grid_ok (B : RelN) {b x y : ℕ} (a : x<b) (c : y<b) :
    value (grid b B) x y ↔ B x y := by
  simp [value,grid,List.getD,a,c]

theorem matrices_ok (B : RelN) {b x y : ℕ} (a : x<b) (c : y<b) (n : ℕ) :
    value (matrices B b n) x y ↔ tower B n x y := by
  induction n generalizing x y with
  | zero => exact grid_ok B a c
  | succ n ih =>
    rw [matrices,grid_ok _ a c,tower,Power.cmp,Power.cmp]
    apply exists_congr
    intro j
    rw [cut_at,cut_at]
    apply and_congr_right
    intro l
    have p : j<y := by
      by_contra! u
      rw [small u] at l;omega
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro m
    rw [ih (p.trans c) (by omega)]

variable {S C : Type} [Primcodable S] [Primcodable C] {B : RelN}

/-- Uniformity in an extra primitive recursive parameter. -/
def Uniform (F : S → RelN) := ∀ {T : Type} [Primcodable T] {p : T → S} {x y : T → ℕ},
  Primrec p → Primrec x → Primrec y → PrimrecPred fun i => F (p i) (x i) (y i)

theorem grid_pr {F : S → RelN} (a : Uniform F) {b : C → ℕ} {p : C → S}
    (hb : Primrec b) (hp : Primrec p) : Primrec fun z => grid (b z) (F (p z)) := by
  apply Primrec.list_map (g:=fun z x => (List.range (b z)).map fun y => decide (F (p z) x y))
    (Primrec.list_range.comp hb)
  apply Primrec₂.mk
  apply Primrec.list_map (g:=fun z y => decide (F (p z.1) z.2 y))
    (Primrec.list_range.comp (hb.comp Primrec.fst))
  apply Primrec₂.mk
  exact (a (hp.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst)
    Primrec.snd).decide

theorem uniform_value : Uniform value := by
  intro T _ p x y a b c
  exact Primrec.eq.comp ((Primrec.list_getD false).comp ((Primrec.list_getD []).comp a b) c)
    (Primrec.const true)

theorem uniform_at {F : S → RelN} (a : Uniform F)
    {p : C → S} {x y j : C → ℕ} (u : Primrec p) (v : Primrec x)
    (w : Primrec y) (z : Primrec j) :
    PrimrecPred fun t => At (F (p t)) (x t) (y t) (j t) := by
  have aux : PrimrecRel fun i (t : C) =>
      F (p t) (j t) i → digit (x t) i = digit (y t) i :=
    ((a (u.comp Primrec.snd) (z.comp Primrec.snd) Primrec.fst).not.or
      (Primrec.eq.comp (digit_pr.comp (v.comp Primrec.snd) Primrec.fst)
        (digit_pr.comp (w.comp Primrec.snd) Primrec.fst))).of_eq
          (fun _ => or_iff_not_imp_left.trans (by simp))
  exact ((Primrec.nat_lt.comp (digit_pr.comp v z) (digit_pr.comp w z)).and
    (aux.forall_mem_list.comp (Primrec.list_range.comp (Primrec.nat_max.comp v w)) Primrec.id)
    ).of_eq fun _ => by simp only [List.mem_range,id_eq,←cut_at]

theorem uniform_cmp {F : S → RelN} (a : Uniform F) : Uniform fun t => cmp (F t) := by
  intro T _ p x y u v w
  have r : PrimrecRel fun i (t : T) => At (F (p t)) (x t) (y t) i :=
    uniform_at a (u.comp Primrec.snd) (v.comp Primrec.snd) (w.comp Primrec.snd) Primrec.fst
  apply (r.exists_mem_list.comp (Primrec.list_range.comp w) Primrec.id).of_eq
  simp only [List.mem_range,id_eq]
  exact fun _ => ⟨fun ⟨i,_,v⟩ => ⟨i,v⟩,fun ⟨i,v⟩ => ⟨i,at_bound v,v⟩⟩

theorem matrices_pr (hb : PrimrecRel B) : Primrec₂ (matrices B) := by
  have a : Uniform (fun _ : ℕ => B) := fun {_ _ _ _ _} _ x y => hb.comp x y
  have init : Primrec (fun b => grid b B) :=
    grid_pr (F:=fun _ : ℕ => B) (@a) Primrec.id Primrec.id
  have step : Primrec₂ fun (b : ℕ) (z : ℕ × Matrix) => grid b (cmp (value z.2)) :=
    Primrec₂.mk (grid_pr (F:=fun m : Matrix => cmp (value m)) (uniform_cmp (F:=value) uniform_value) Primrec.fst (Primrec.snd.comp Primrec.snd))
  refine (Primrec.nat_rec init step).of_eq ?_
  intro b n
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun t => grid b (cmp (value t))) ih

theorem uniform_tower (hb : PrimrecRel B) : Uniform (tower B) := by
  intro T _ n x y t a b
  have h := (matrices_pr hb).comp (Primrec.succ.comp (Primrec.nat_max.comp a b)) t
  exact (uniform_value h a b).of_eq fun i =>
    matrices_ok B (by omega) (by omega) _

theorem uniform_high {F : S → RelN} (a : Uniform F)
    {p : C → S} {x y j : C → ℕ} (u : Primrec p) (v : Primrec x)
    (w : Primrec y) (z : Primrec j) :
    PrimrecPred fun t => Power.high (F (p t)) (j t) (x t) (y t) := by
  have r : PrimrecRel fun i (t : C) => At (F (p t)) (x t) (y t) i ∧ ¬F (p t) i (j t) :=
    (uniform_at a (u.comp Primrec.snd) (v.comp Primrec.snd) (w.comp Primrec.snd) Primrec.fst).and
      (a (u.comp Primrec.snd) Primrec.fst (z.comp Primrec.snd)).not
  apply (r.exists_mem_list.comp (Primrec.list_range.comp w) Primrec.id).of_eq
  simp only [List.mem_range,id_eq]
  exact fun _ => ⟨fun ⟨i,_,v⟩ => ⟨i,v⟩,fun ⟨i,v⟩ => ⟨i,at_bound v.1,v⟩⟩

def block (B : RelN) (x y : ℕ) := tower B x.unpair.1 x.unpair.2 y
def peaks (B : RelN) (x y : ℕ) :=
  Power.high (tower B x.unpair.1) x.unpair.2.unpair.1 x.unpair.2.unpair.2 y

theorem block_pr (hb : PrimrecRel B) : PrimrecRel (block B) :=
  uniform_tower hb (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd
theorem peaks_pr (hb : PrimrecRel B) : PrimrecRel (peaks B) := by
  have p := Primrec.unpair.comp (Primrec.fst (α:=ℕ) (β:=ℕ))
  have q := Primrec.unpair.comp (Primrec.snd.comp p)
  exact uniform_high (uniform_tower hb) (Primrec.fst.comp p) (Primrec.snd.comp q)
    Primrec.snd (Primrec.fst.comp q)
instance tower_order (B : RelN) [h : IsWellOrder ℕ B] (n : ℕ) : IsWellOrder ℕ (tower B n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact @Power.ordered _ ih

end
#print axioms uniform_tower
#print axioms peaks_pr
end OmegaY.PTO.Gap.Tower
