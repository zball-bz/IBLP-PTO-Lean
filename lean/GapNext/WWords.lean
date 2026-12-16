/-
Adapted from OneYTruth/BareGap/Words.lean,
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. Changes here support an
internal cut in the second block and local histories below that cut.
-/
import GapNext.WGeneration

/-! Adapt the parameter-word interpretation to the restricted clock. The represented sets are evaluated only at live addresses. -/
namespace OmegaY.PTO.Gap.Thin.HeadClock.Windowed.Words
open Reduct Function OldSyntax NameCode BoundedDef HullTriangle NameEval
open Parse (Node Well)
attribute [local instance] indexOrder
variable {U X : Type} {V : ℕ → U → U → Prop} {H : HeadData V} {k : ℕ}
    {S : Names.System (Index H k) (Symbol H k)}
    {P : ℕ → S.Obj → S.Obj → Prop} {C : Coding H P}
    {endAt : Limit H} {M : Windowed.Model H endAt S P} {D : Copy C M.head}
    {i : Slot H k endAt} {n m d j : Num V} {f g p q a b : Old V}
    {R : Num V → Num V → Old V → Old V → Prop}
    {s t : Symbol H k} {v w x y z : S.Obj} {Γ : Set (X → U)}

variable (D)
def send (a : Old V) : S.Obj := (D.e a).val
def slot (n : Num V) : S.Obj := send D (pos H n)

theorem send_inj : Injective (send D) := Subtype.val_injective.comp D.e.injective

theorem slot_inj : Injective (slot D) := (send_inj D).comp pos_inj

theorem finite_iff (a : Old V) : Val.Finite (part V) a ↔ Val.Finite P (send D a) := by
  refine Iff.trans ?_ ((Parse.Bound.includeHead M.head).finite (D.e a))
  let σ := fun _ : ℕ => a
  exact (Val.finite_real 0).symm.trans ((equivalent (Val.finite_matrix 0) D.e D.mem σ).trans
    (Val.finite_real 0))

def passage : Parse.Passage (part V) P where
  e := ⟨send D,send_inj D⟩
  mem := D.mem
  down a z h := by
    obtain ⟨b,e⟩ := D.e.surjective ⟨z,M.head.closed (D.e a).property h⟩
    exact ⟨b,congrArg Subtype.val e⟩
  finite := finite_iff D

theorem finite (n : Num V) : Val.Finite P (slot D n) :=
  (finite_iff D (pos H n)).mp fun w h =>
    H.omega_head.2 w h _ ((H.numbers _).mp n.property)

theorem slot_of_finite (h : Val.Finite P z) : ∃ n, slot D n = z := by
  obtain ⟨a,e⟩ := D.e.surjective ⟨z,M.head.closed M.head.shared (h _ M.head.least.1)⟩
  have l : send D a = z := congrArg Subtype.val e
  have q := (finite_iff D a).mpr (l.symm ▸ h)
  exact ⟨⟨a.val,(H.numbers _).mpr (q _ H.omega_head.1)⟩,l⟩

theorem slot_next (n : Num V) : Check.Succ P (slot D n) (slot D (bump H n)) :=
  ((passage D).succ _ _).mp (pos_bump H n)

theorem slot_member (l : Mem P z (slot D n)) : ∃ j, slot D j = z ∧ cast H j < cast H n := by
  obtain ⟨u,e⟩ := (passage D).down (pos H n) z l
  obtain ⟨j,rfl,q⟩ := pos_mem H _ (((passage D).mem u _).mpr (e.symm ▸ l))
  exact ⟨_,e,q⟩

theorem slot_lt (j n : Num V) : cast H j < cast H n ↔ Mem P (slot D j) (slot D n) :=
  (passage D).mem (pos H j) (pos H n)

theorem code_of_well (h : Well P x (slot D n)) :
    ∃ f, send D f = x ∧ Well (part V) f (pos H n) := by
  obtain ⟨a,b,e,t,l⟩ := Parse.well_old M.head h
  obtain ⟨f,rfl⟩ := D.e.surjective a
  obtain rfl : b = D.e (pos H n) := Subtype.ext t
  let σ := fun j : ℕ => if j = 0 then f else pos H n
  exact ⟨f,e,(Parse.well_real 0 1).mp ((equivalent (Parse.well_matrix 0 1) D.e D.mem σ).mpr
    ((Parse.well_real 0 1).mpr l))⟩

theorem send_well (h : Well (part V) f (pos H n)) :
    Well P (send D f) (slot D n) := (passage D).well_up h

variable {D}

def Covers (D : Copy C M.head) (n : Num V) (g : Old V) (v : S.Obj) :=
  ∀ j (s : Symbol H k), cast H j < cast H n → Read H g j s →
    Graph.Entry P v (slot D j) (S.name s)

structure Rep (D : Copy C M.head) (i : Slot H k endAt) (n : Num V) (g : Old V) (v : S.Obj) : Prop where
  low : ListOf H i.val n g
  dom : Graph.OnDomain P v (slot D n)
  cov : Covers D n g v

theorem name_lt (M : Windowed.Model H endAt S P) (st : S.stage = Prod.fst) (l : s.1 < i.val) :
    Mem P (S.name s) (M.level i) :=
  (M.level_show i _).mpr ⟨s,by rw [st]; exact l,rfl⟩

theorem to_name (M : Windowed.Model H endAt S P) (st : S.stage = Prod.fst) (l : Mem P z (M.level i)) :
    ∃ s, s.1 < i.val ∧ S.name s = z := by
  obtain ⟨s,r,rfl⟩ := (M.level_show i _).mp l
  rw [st] at r
  exact ⟨s,r,rfl⟩

namespace Rep

theorem entry (h : Rep D i n g v) (t : Read H g j s) :
    Graph.Entry P v (slot D j) (S.name s) :=
  h.cov _ _ (h.low.index t) t

theorem length (h : Rep D i n g v) (q : Rep D i m f v) : n = m :=
  slot_inj D (Val.same_length M.head h.dom q.dom)

theorem unique (h : Rep D i n g v) (q : Rep D i n g w) : v = w := by
  have sub {v w : S.Obj} (h : Rep D i n g v) (q : Rep D i n g w) (z) (l : Mem P z v) :
      Mem P z w := by
    obtain ⟨a,b,m,p⟩ := h.dom.1 _ l
    obtain ⟨j,rfl,t⟩ := slot_member D m
    obtain ⟨s,_,u⟩ := h.low.low j t
    obtain rfl := h.dom.single ⟨z,l,p⟩ (h.entry u)
    obtain ⟨y,n,r⟩ := q.entry u
    exact (Val.Bounded.pair_unique M.head r p) ▸ n
  exact Check.ext M.head v w fun z => ⟨sub h q z,sub q h z⟩

theorem value (h : Rep D i n g v) (st : S.stage = Prod.fst) :
    Val.FunctionTo P (M.level i) v := by
  refine ⟨_,finite _ _,h.dom,?_⟩
  intro a z e
  obtain ⟨j,rfl,t⟩ := slot_member D (h.dom.domain e)
  obtain ⟨s,l,u⟩ := h.low.low j t
  exact (h.dom.single (h.entry u) e) ▸ name_lt (i:=i) M st l

theorem keeps (h : Rep D i n g v) (st : S.stage = Prod.fst)
    (l : s.1 < i.val) (r : Push H g n s q) (a : Val.Append P v (S.name s) w) :
    Rep D i (bump H n) q w := by
  have new := Levels.History.append_to M.head (h.value st) (name_lt (i:=i) M st l) a
  obtain ⟨j,_,dom,_⟩ := new
  obtain rfl := Check.ext M.head j (slot D (bump H n)) fun x =>
    (a.length M.head h.dom dom x).trans (slot_next D n x).symm
  refine ⟨r.keeps h.low l,dom,?_⟩
  intro j t _ u
  apply (a.entry M.head h.dom).mpr
  rcases (r.read _ _).mp u with p|⟨rfl,rfl⟩
  · exact .inl (h.entry p)
  exact .inr ⟨rfl,rfl⟩

theorem append (h : Rep D i n g v) (st : S.stage = Prod.fst) (l : s.1 < i.val) :
    ∃ q w, Push H g n s q ∧ Val.Append P v (S.name s) w ∧ Rep D i (bump H n) q w := by
  obtain ⟨_,_,_,_,b⟩ := M.cover_row i
  obtain ⟨q,r,_⟩ := h.low.append l
  obtain ⟨w,_,a⟩ := b.1.2.2 _ ((b.1.1 _).mpr (h.value st)) _ (name_lt (i:=i) M st l)
  exact ⟨_,_,r,a,h.keeps st l r a⟩

end Rep

variable (D)

theorem covers_def (r : NameRead S C) {n : X → Num V} {g : X → Old V} {v : X → S.Obj}
    (a : Term Γ (fun x => (n x).val)) (b : Term Γ (fun x => (g x).val)) (u : C.Computed Γ v) :
    Def V Γ (fun x => Covers D (n x) (g x) (v x)) := by
  apply allNumber H
  intro Y Δ π m j l
  apply NameEval.allNames
  intro Z Θ ρ e s y t
  apply Def.imp (Def.mem (e.term l) (e.term (m.term a)))
  apply Def.imp (read_ambient (n:=j ∘ ρ) (g:=g ∘ π ∘ ρ) (a:=fun z => (s z).2)
    y t (e.term l) (e.term (m.term b)))
  exact (u.comp _ (m.trans e)).entry (D.read (pos H ∘ j ∘ ρ) (e.term l)) (r _ y t)

theorem rep_def (r : NameRead S C) (i : Slot H k endAt) {n : X → Num V} {g : X → Old V} {v : X → S.Obj}
    (a : Term Γ (fun x => (n x).val)) (b : Term Γ (fun x => (g x).val)) (u : C.Computed Γ v) :
    Def V Γ (fun x => Rep D i (n x) (g x) (v x)) :=
  ((list_ambient (n:=n) (g:=g) (Input.const i.val) a b).and
    ((u.length (D.read (pos H ∘ n) a)).and (covers_def D r (n:=n) (g:=g) a b u))).congr
      fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.low,h.dom,h.cov⟩⟩

#print axioms rep_def

end OmegaY.PTO.Gap.Thin.HeadClock.Windowed.Words

