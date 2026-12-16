import GapNext.DynamicReflection

/-! The finite-list argument adapts TBMS/PTO/Freeze from
Phyrion1343/WO-PTO-Lean b4dc2463930f30eea58652e6055ad94e9380e1be.
Apache-2.0, see ../LICENSE-WO-PTO-Lean. The supporting relation here
has only strictly earlier roots in its starting table. -/
namespace GapStudy.GapNext.Dynamic
open OneY.PairPTO OneY.PairPTO.Window.Relax
open OneY.PairPTO.Source (Request schedule fair Stage)
open Ordinal
variable {r m n i j k c u p q a t l : ℕ}

open TBMS.PTO
open TBMS.PTO.Interval (Piece)
noncomputable section
variable {L : ℕ → ℕ → Prop} {t x y : Point (r+1)}

def freeze (h : ℕ → Point (r+1))
    (hs : ∀ ⦃i j⦄, L i j → h i < h j) (gap : ∀ i, h i < t) (tx : t < x) (xy : x < y) (rel : Edge t x y) :
    Static L ((· < ·) : Piece t y → Piece t y → Prop) where
  edge i a b := Edge (h i) a.val b.val
  p := ⟨x,tx,xy.le⟩
  E := ⟨y,tx.trans xy,le_rfl⟩
  lt := xy
  valid := fun p => (rel_shape p).2.2
  weaken := fun a b => weaken (hs b) a
  trans := fun a b => chain a b
  initial := fun i => weaken (gap i) rel
  reflect := by
    classical
    intro n f c θ u qs inc bd control
    let A : Finset (Point (r+1)) := insert t (qs.image h)
    let e := A.orderIsoOfFin rfl
    let a (i : Fin A.card) := (e i).val
    have eq (v : (Point (r+1))) (hv : v ∈ A) : a (e.symm ⟨v,hv⟩) = v :=
      congrArg Subtype.val (e.apply_symm_apply _)
    have atmost (i) : a i ≤ t := by
      have q := (e i).property
      rcases Finset.mem_insert.mp q with l|l
      · exact l.le
      obtain ⟨j,_,b⟩ := Finset.mem_image.mp l
      exact (b.symm.trans_lt (gap j)).le
    let d := Fin.append a (Subtype.val ∘ f)
    let k := Fin.natAdd A.card c
    have ds : StrictMono d := OmegaY.PTO.append_strict
      (fun _ _ l => e.strictMono l) (fun i j l => inc i j l)
      (fun i j => (atmost i).trans_lt (f j).property.1)
    have da (i : Fin A.card) : d (i.castAdd n) = a i := Fin.append_left _ _ _
    have db (i : Fin n) : d (Fin.natAdd A.card i) = (f i).val := Fin.append_right _ _ _
    have small (i) : d i < u.val := by
      cases i using Fin.addCases with
      | left i => rw [da]; exact (atmost i).trans_lt u.property.1
      | right i => rw [db]; exact bd i
    have pay : Edge (h θ) (d k) u.val := by rw [show d k = _ from db c]; exact control
    obtain ⟨g,m,b,fix,keep,top⟩ := complete d k ds small pay
    have prefixEq (v : (Point (r+1))) (hv : v ∈ A) :
        ∃ j, d j = v ∧ g j = v := by
      let i := e.symm ⟨v,hv⟩
      have a' := (da i).trans (eq v hv)
      exact ⟨_,a',(fix _ (show i.val < A.card+c.val by omega)).trans a'⟩
    have lo (i : Fin n) : t < g (Fin.natAdd A.card i) := by
      let j := e.symm ⟨t,Finset.mem_insert_self _ _⟩
      have f' : g (j.castAdd n) = t :=
        (fix _ (show j.val < A.card+c.val by omega)).trans ((da j).trans (eq _ _))
      exact f'.symm.trans_lt (m (show j.val < A.card+i.val by omega))
    change ∀ j, g j < d (Fin.natAdd A.card c) at b
    rw [db] at b
    let v (i : Fin n) : Piece t y := ⟨_,lo i,(b _).le.trans (f c).property.2⟩
    refine ⟨v,fun i j l => m (Nat.add_lt_add_left l _),fun i => b _,?_,?_,?_⟩
    · intro i l
      exact Subtype.ext ((fix _ (Nat.add_lt_add_left l A.card)).trans (db i))
    · intro i l a' b' r
      obtain ⟨j,dj,gj⟩ := prefixEq (h i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ l))
      change Edge (h i) (g _) (g _)
      rw [← gj]
      exact keep j _ _ (by rw [dj,db,db]; exact r)
    · intro i l p a' r
      obtain ⟨j,dj,gj⟩ := prefixEq (h i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ l))
      change Edge (h i) (g _) (f c).val
      rw [← gj,← db]
      exact top j _ (dj.trans_lt (hs p)) (by rw [dj,db]; exact r)


#print axioms freeze
end
end GapStudy.GapNext.Dynamic

