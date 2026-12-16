import YNext.Within

/-! A failure is one internally finite reverse history. At each
entry it records the whole supply. In particular no selection of
a first or least supply appears in the formula. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}
variable {Γ : Set (Y → B.U)} {Δ : Set (Z → B.U)} {Θ : Set (J → B.U)}


variable {x y z : Y→B.N} {u v w : Y→B.O}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)
variable {R S : Table B (m+1)} {T : Case.Table B} {F : Y→Table B (m+1)}


def Call (R : Table B (m+1)) (s : B.O) (k : B.N) (g : B.O) :=
  Offer m s k g ∧ R (stamp m s (P B.A k)) g

def Good (T : Case.Table B) (s : B.O) := T.good (raw B.A (sheet s))
def depth (h : B.O) := sheet h
def book (h : B.O) (i : B.N) := natAt (snd h) i
def state (h : B.O) (i : B.N) := fst (book h i)
def dial (h : B.O) (i : B.N) := sheet (snd (book h i))
def ask (h : B.O) (i : B.N) := snd (snd (book h i))

def SoundAt (R : Table B (m+1)) (h : B.O) (i : B.N) :=
  Call R (state h i) (dial h i) (ask h i)

def Playback (R : Table B (m+1)) (h : B.O) :=
  ∀ i, i<depth h → SoundAt R h (i+1) ∧
    Use m (state h (i+1)) (dial h (i+1)) (ask h (i+1)) (state h i)

def Lost (T : Case.Table B) (R : Table B (m+1)) (h : B.O) :=
  ¬Good T (state h 0) ∨ SoundAt R h 0 ∧ ¬∃ w, Use m (state h 0) (dial h 0) (ask h 0) w

def Fault (T : Case.Table B) (R : Table B (m+1)) (s h : B.O) :=
  state h (depth h)=s ∧ Playback R h ∧ Lost T R h

def Fails (T : Case.Table B) (R : Table B (m+1)) (s : B.O) := ∃ h, Fault T R s h

def Clear (T : Case.Table B) (R : Table B (m+1)) (s : B.O) :=
  Lawful m s ∧ ¬Fails T R s

theorem view_Good (T : Case.Table B) (p : Object B Γ u) :
    Def B.H Γ (fun z => Good T (u z)) := by unfold Good;inside_form
theorem view_depth (p : Object B Γ u) :
    Number B Γ (fun z => depth (u z)) := view_sheet p

theorem view_state (p : Object B Γ u) (l : Number B Γ x) :
    Object B Γ (fun z => state (u z) (x z)) := by unfold state book;inside_form
theorem view_dial (p : Object B Γ u) (l : Number B Γ x) :
    Number B Γ (fun z => dial (u z) (x z)) := by unfold dial book;inside_form
theorem view_ask (p : Object B Γ u) (l : Number B Γ x) :
    Object B Γ (fun z => ask (u z) (x z)) := by unfold ask book;inside_form

theorem reading (h : Knows B Γ F) (a : Seen B Γ t₁) (p : Object B Γ u) :
    Def B.H Γ (fun z => F z (t₁ z) (u z)) :=
  useObj p (P:=fun z => F z.1 (t₁ z.1) z.2)
    (h Prod.fst (Map.fst _ _ _) _ Prod.snd (a.comp (Map.fst _ _ _)) (Term.snd _ _ _))

theorem read_comp (h : Knows B Γ F) {π : Z→Y} (t : Map B.H Δ Γ π) :
    Knows B Δ (F ∘ π) := fun _ _ _ q => h _ (t.trans q)

theorem view_Call (h : Knows B Γ F) (a : Object B Γ u) (p : Number B Γ x) (b : Object B Γ v) :
    Def B.H Γ (fun z => Call (F z) (u z) (x z) (v z)) :=
  (view_Offer a p b _).and (reading h (view_stamp a (arith_P p) m) b)

theorem view_SoundAt (h : Knows B Γ F) (a : Object B Γ u) (p : Number B Γ x) :
    Def B.H Γ (fun z => SoundAt (F z) (u z) (x z)) :=
  view_Call h (view_state a p) (view_dial a p) (view_ask a p)

theorem view_Playback (h : Knows B Γ F) (a : Object B Γ u) :
    Def B.H Γ (fun z => Playback (F z) (u z)) := by
  refine everyN ?_
  refine Local.Def.imp ?_ (Local.Def.and ?_ ?_)
  · inside_form
  · apply view_SoundAt (read_comp h (Map.fst _ _ _)) <;> inside_form
  inside_form

theorem view_Lost (T : Case.Table B) (h : Knows B Γ F) (a : Object B Γ u) :
    Def B.H Γ (fun z => Lost T (F z) (u z)) := by
  refine Local.Def.or ?_ (Local.Def.and (view_SoundAt h a (num_const _)) ?_)
  all_goals inside_form

theorem view_Fault (T : Case.Table B) (h : Knows B Γ F) (a : Object B Γ u) (b : Object B Γ v) :
    Def B.H Γ (fun z => Fault T (F z) (u z) (v z)) :=
  (equal (view_state b (view_depth b)) a).and ((view_Playback h b).and (view_Lost T h b))

theorem view_Fails (T : Case.Table B) (h : Knows B Γ F) (a : Object B Γ u) :
    Def B.H Γ (fun z => Fails T (F z) (u z)) :=
  exObj fun _ e _ l => view_Fault T (read_comp h e) (a.comp _ e) l

theorem view_Clear (T : Case.Table B) (h : Knows B Γ F) (a : Object B Γ u) :
    Def B.H Γ (fun z => Clear T (F z) (u z)) :=
  (view_Lawful a _).and (view_Fails T h a).neg

def game (T : Case.Table B) (m : ℕ) : Script B (m+1) where
  body U s R := Under U s ∧ Clear T R s
  small := fun _ _ _ _ _ a p h => (view_Under a (object p)).and (view_Clear T h (object p))

#print axioms game
end
end YNext.Inside.Language
