import Dogma.PledgeLedger
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
open Denial Promise Inheritance.File

open Principal

theorem beginning (xs ys : List (Item Delivery)) (ordered : Trace.Admissible (xs++ys)) :
    Trace.Admissible xs := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.cons_append] at ordered
    cases ordered with
    | cons _ _ tail sep =>
      exact .cons _ _ (ih tail) fun x m => sep x (by
        clear tail sep ih
        induction xs with
        | nil => cases m
        | cons z zs prev =>
          rw [List.cons_append,List.mem_cons]; rcases List.mem_cons.mp m with u|u
          · exact Or.inl u
          · exact Or.inr (prev u))

def estate (i : Input) (e : Data) (xs : Payments) :=
  {original i.file e with receipts:=xs.prior}

theorem carried (i e v s t z xs) (ok : stage i (.death e) v s t=some z)
    (a : Accepted i (.death e) t z xs) :
    Basis (estate i e xs) e.accepted t e.known := by
  obtain ⟨⟨_,_,_,_,⟨role,good,who,time,normal,more,accept,_⟩,_⟩,_⟩ := (heritage ..).mp ok
  obtain ⟨_,_,_,_,⟨seq,_,pre,_⟩,left⟩ := a
  refine ⟨role,⟨good.1,beginning _ _ seq,?_⟩,who,time,normal,more,accept,?_⟩
  · intro x h
    obtain ⟨d,_,atDeath⟩ := pre x h
    refine ⟨d,?_,fun _ => atDeath⟩
    change x.time.earlier e.death.happened=true at atDeath
    change e.death.happened.through t=true at time
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  · simp only [unpaid,estate,original]
    omega

theorem sameCount (b : Bond) (n : Nat) (t : Moment) (xs : List (Item Delivery)) :
    volume {b with units:=n} t xs=volume b t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [volume,ih]; rfl



theorem sameEstate (i e v s t xs w) (h : see i (.death e) v s t xs=some w) :
    primary (estate i e xs) e.accepted t e.known xs.later=
      some (w.account.outstanding,w.account.collectible,w.account.abovePersonal) := by
  obtain ⟨z,ok,a,rfl⟩ := (seen ..).mp h
  have basis := carried _ _ _ _ _ _ _ ok a
  obtain ⟨⟨_,_,_,_,_,diff⟩,_⟩ := (heritage ..).mp ok
  obtain ⟨_,title,room,_⟩ := heirTitle _ _ _ _ _ _ ok
  obtain ⟨seq,_,_,later⟩ := a.2.2.2.2.1
  rw [byHeir]
  refine ⟨basis,diff,seq,?_,volume z.title t xs.later,?_,?_⟩
  · intro x m
    obtain ⟨q,u,y⟩ := later x m
    refine ⟨?_,u,y⟩
    rw [title] at q
    rw [←direct_iff] at q ⊢
    exact q
  · apply (received_iff ..).mp
    rw [title]
    exact sameCount (inherited i.file e) (unpaid (estate i e xs) t) t xs.later
  · simp only [answer,book,amounts,room,available,roomLeft,unpaid,estate,original]
    rw [show ∀ f a u : Nat, min (f-a) (min f u)=min (f-a) u from by intros; omega]

end Dogma.Personal.Transfer.Collateral.Damage.Current.Ledger
