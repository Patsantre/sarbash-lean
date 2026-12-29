import Dogma.LoanClosing

set_option autoImplicit false
namespace Dogma.Substitute.Receipt.Closing
open Bilateral.History (DealFile)




def transferredTo (x : Assignment) (b : Bond) := {x.right.b with creditor:=b.creditor}

def rest (a : Option Assignment) (xs : List Bond) :=
  match a with
  | none => xs
  | some x => x.right.b :: xs

def finalRows (a : Option Assignment) (b : Bond) (xs : List Bond) :=
  match a with
  | none => xs
  | some x => transferredTo x b :: xs

def rows (z : Answer) (xs : List Bond) :=
  let ds := match z.other with | none => xs | some r => r::xs
  match z.loan with | none => ds | some b => b::ds

def post (s : DealFile) (f : File) (a : Option Assignment) (t : Moment)
    (before xs : List Bond) : Option (List Bond) :=
  if s.issue.time.through t && Many.distinct (before.map Bond.key) then do
    let (b,z) ← verify s f a
    if before=b :: rest a xs then some (rows (view f a b z t) xs) else none
  else none

theorem rebook {s f a b z} (ok : verify s f a=some (b,z)) (t xs) :
    rows (view f a b z t) xs =
      if f.trace.receipt.time.through t then finalRows a b xs else b::rest a xs := by
  cases e : f.trace.receipt.time.through t
  · cases a <;> simp [view,e,rows,rest]
  have k := ((complete ..).mp ok).2.2.2.2
  cases a with
  | none =>
    cases z with
    | none => simp [view,e,rows,finalRows]
    | some r => cases k
  | some a =>
    cases z with
    | none => cases k
    | some r =>
      obtain ⟨_,_,_,_,_,_,_,h,_⟩ := content ((transfer_iff s b f a r).mpr k)
      simp [view,e,rows,finalRows,h,transferredTo]

theorem post_iff (s f a t before xs ys) :
    post s f a t before xs=some ys ↔
      s.issue.time.through t=true ∧ Many.Distinct (before.map Bond.key) ∧
      ∃ b p, Completed s f a b p ∧ before=b::rest a xs ∧
        (if f.trace.receipt.time.through t then finalRows a b xs else before)=ys := by
  rw [← Many.distinct_iff]
  simp only [←complete]
  unfold post
  cases s.issue.time.through t <;> cases Many.distinct (before.map Bond.key) <;>
    simp only [Bool.false_and,Bool.true_and,if_false,if_true,Bool.false_eq_true,
      false_and,true_and] <;> try simp
  cases h : verify s f a with
  | none => simp
  | some v =>
    obtain ⟨b,p⟩ := v
    by_cases l : before=b::rest a xs
    · simp [l,rebook h]
    · simp [l]

theorem identity (a b xs) :
    (finalRows a b xs).map Bond.key=(rest a xs).map Bond.key := by
  cases a <;> rfl

theorem noNew {s f a t before xs ys} (ok : post s f a t before xs=some ys) :
    Many.Distinct (ys.map Bond.key) ∧
    (ys.map Bond.key = if f.trace.receipt.time.through t then
      (rest a xs).map Bond.key else before.map Bond.key) ∧
    (∀ y ∈ ys, y.key ∈ before.map Bond.key) ∧
    (∀ x ∈ xs, x ∈ ys) := by
  obtain ⟨_,j,b,p,_,rfl,rfl⟩ := (post_iff ..).mp ok
  simp only [List.map_cons] at j
  cases j with
  | cons u v =>
    cases f.trace.receipt.time.through t <;> simp only [Bool.false_eq_true,
      if_true,if_false,List.map_cons,identity]
    · refine ⟨.cons u v,trivial,?_,?_⟩
      · intro y h
        exact List.mem_map_of_mem _ h
      · intro x h; cases a <;> simp [rest,h]
    · refine ⟨v,trivial,?_,?_⟩
      · intro y h
        have l : y.key ∈ (finalRows a b xs).map Bond.key := List.mem_map_of_mem _ h
        rw [identity] at l
        exact List.mem_cons_of_mem _ l
      · intro x h; cases a <;> simp [finalRows,h]

theorem noReplay {s f a t before xs ys}
    (ok : post s f a t before xs=some ys) (closed : f.trace.receipt.time.through t=true)
    (u : Moment) (extra : List Bond) : post s f a u ys extra=none := by
  obtain ⟨_,j,b,p,g,rfl,rfl⟩ := (post_iff ..).mp ok
  rw [if_pos closed]
  simp only [List.map_cons] at j
  have v := (complete ..).mpr g
  cases e : post s f a u (finalRows a b xs) extra with
  | none => rfl
  | some zs =>
    obtain ⟨_,_,d,q,h,eq,_⟩ := (post_iff ..).mp e
    have i := v.symm.trans ((complete ..).mpr h)
    cases i
    have m : b.key ∈ (finalRows a b xs).map Bond.key := by rw [eq]; simp
    rw [identity] at m
    cases j with
    | cons n _ => exact False.elim (n m)

end Dogma.Substitute.Receipt.Closing
