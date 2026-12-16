import YNext.ReadFin

/-! A marked position is represented by a board number and a sparse
array of four-coordinate codes. The array has no off-route residue. -/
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


variable {x y z : Y→B.N} {u v w : Y→B.O} {a b : Y→Ord B}

open scoped YNext.Inside.Case
variable {τ σ : Y→Moment B m} {r t : Y→Fin m}

variable {s d f g h l : B.O} {i j k r p q : B.N}
variable {U V W : Moment B (m+1)} {t₁ t₂ t₃ : Y→Moment B (m+1)}


def sheet (s : B.O) := asNum (fst s)
def listed (s : B.O) (i : B.N) := «on» B.A (sheet s) i
def stamp (m : ℕ) (s : B.O) (i : B.N) := tag B m (natAt (snd s) i)
def plate (p : B.N) (g : B.O) := box (B.number p) g

@[simp] theorem sheet_plate (i : B.N) (h : B.O) : sheet (plate i h)=i := by simp [sheet,plate]
@[simp] theorem snd_plate (i : B.N) (h : B.O) : snd (plate i h)=h := second _ _

theorem view_sheet (p : Object B Γ u) : Number B Γ (fun z => sheet (u z)) := by
  unfold sheet
  inside_form

theorem view_listed (p : Object B Γ u) (q : Number B Γ x) :
    Def B.H Γ (fun z => listed (u z) (x z)) := by
  unfold listed
  inside_form

theorem view_stamp (p : Object B Γ u) (q : Number B Γ x) (m : ℕ) :
    Seen B Γ (fun z => stamp m (u z) (x z)) := by
  unfold stamp
  inside_form

theorem view_plate (q : Number B Γ x) (p : Object B Γ u) :
    Object B Γ (fun z => plate (x z) (u z)) := by
  unfold plate
  inside_form

def Framed (m : ℕ) (s : B.O) :=
  s=plate (sheet s) (snd s) ∧ Writes (listed s) (packet ∘ stamp m s) (snd s)

theorem view_Framed (p : Object B Γ u) (m : ℕ) :
    Def B.H Γ (fun z => Framed m (u z)) := by
  simp only [Framed,Writes,comp_apply]
  inside_form

theorem Framed.uniq (a : Framed m s) (b : Framed m d) (t : sheet s=sheet d)
    (v : ∀ i, listed s i → stamp m s i=stamp m d i) : s=d := by
  have p : listed s=listed d := by unfold listed;rw [t]
  have t' : Writes (listed s) (packet ∘ stamp m d) (snd d) := by rw [p];exact b.2
  have r : snd s=snd d := a.2.only t' (fun i h => congrArg packet (v i h))
  exact a.1.trans ((congrArg₂ plate t r).trans b.1.symm)

def CanStamp (i : B.N) (M : B.N→Moment B (m+1)) :=
  CanWrite («on» B.A i) (packet ∘ M)

def Presents (s : B.O) (i : B.N) (M : B.N→Moment B (m+1)) :=
  Framed m s ∧ sheet s=i ∧ ∀ j, «on» B.A i j → stamp m s j=M j

theorem CanStamp.make {M : B.N→Moment B (m+1)} (a : CanStamp i M) (t : Stem B.A i) :
    ∃ s, Presents s i M := by
  obtain ⟨g,p⟩ := CanWrite.table a
    (k:=B.A.raw.S (tip B.A i)) (fun j e => (lt_next B.A j _).mpr (t.max j e))
  have h (j) (e : «on» B.A i j) : stamp m (plate i g) j=M j := by
    rw [stamp,snd_plate,p.fetch e,comp_apply,packet_tag]
  refine ⟨plate i g,⟨?_,?_⟩,sheet_plate _ _,h⟩
  · simp
  rw [snd_plate]
  refine p.change (fun j => by simp only [listed,sheet_plate]) fun j e => ?_
  exact congrArg _ (h j e).symm

theorem canStamp_of {M : B.N→Moment B (m+1)}
    (d : ∀ ⦃Y : Type⦄ ⦃Γ : Set (Y→B.U)⦄ (x : Y→B.N), Number B Γ x → Seen B Γ (M ∘ x)) :
    CanStamp i M := by
  intro Y Γ x v a b
  exact (arith_on (num_const _) a).and (equal (send (d _ a)) b)

#print axioms CanStamp.make
end
end YNext.Inside.Language
