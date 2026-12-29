import Dogma.FutureIdentifier
set_option autoImplicit false
namespace Dogma.Cession.Prospect

inductive Choice where
  | each
  | one
  | byEntry (id : Key) (fixed discovered : Moment)
  deriving Repr, DecidableEq

inductive Decision where | yes | outside | indeterminate | badTime
  deriving Repr, DecidableEq

private def descriptionOnly (a : Description) (xs : List Sale) (x : Sale) (v : Choice) (stamp seen : Moment) :=
  if !(decide (x ∈ xs) && covers a x) then Decision.outside else
  match v with
  | .each => .yes
  | .one => if unique a xs x then .yes else .indeterminate
  | .byEntry id fixed discovered =>
    if discovered.earlier fixed then .badTime
    else if fixed.through stamp && discovered.through seen then
      if x.right.b.key=id then .yes else .outside
    else .indeterminate

def Match (a : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (stamp seen : Moment) :=
  x ∈ xs ∧ Within a x ∧
    (v = .each ∨ (v = .one ∧ ∀ y ∈ xs, Within a y → x=y) ∨
       ∃ u w, v = .byEntry x.right.b.key u w ∧ w.earlier u=false ∧
        u.through stamp=true ∧ w.through seen=true)

private theorem descriptionOnly_iff (a : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (stamp seen : Moment) :
    descriptionOnly a xs x v stamp seen = .yes ↔ Match a xs x v stamp seen := by
  by_cases h : x ∈ xs ∧ Within a x
  · have hx := (covers_iff ..).mpr h.2
    cases v with
    | each => simp [descriptionOnly,Match,covers_iff,h.1,h.2]
    | one =>
      have hu : unique a xs x=true ↔ (∀ y ∈ xs, Within a y → x=y) := by simp [unique_iff,h.1,h.2]
      simp [descriptionOnly,Match,hx,h.1,h.2,←hu]
    | byEntry i u w =>
      cases g : w.earlier u <;> cases l : u.through stamp <;> cases k : w.through seen <;>
        simp [descriptionOnly,Match,hx,h.1,h.2,g,l,k,and_assoc]
      exact eq_comm
  · have f : (decide (x ∈ xs) && covers a x)=false := by simp [←Bool.not_eq_true,covers_iff,h]
    constructor
    · simp [descriptionOnly,f]
    · exact fun s => False.elim (h ⟨s.1,s.2.1⟩)

def criteria (a : Description) :=
  a.deal.isSome || a.series.isSome || a.object.isSome || a.clients.isSome ||
    a.quantity.isSome || a.due.isSome || a.key.isSome || !a.bands.isEmpty ||
      a.ground.isSome || a.conduct.isSome

theorem criteria_iff (a : Description) :
    criteria a=false ↔ a={seller:=a.seller} := by
  have eqNone {α : Type} (z : Option α) : z.isNone=true ↔ z=none := by cases z <;> simp
  have empty {α : Type} (xs : List α) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  cases a
  simp [criteria,Description.mk.injEq,and_assoc,eqNone,empty]

def identity (a : Description) (xs : List Sale) (x : Sale) (v : Choice) (stamp seen : Moment) :=
  if (v != Choice.one || criteria a) &&
      Many.distinct ((selected a xs).map (fun z => z.right.b.key))
    then descriptionOnly a xs x v stamp seen
    else Decision.indeterminate

def Selected (a : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (stamp seen : Moment) :=
  (v=.one → a≠{seller:=a.seller}) ∧
    Many.Distinct ((selected a xs).map (fun z => z.right.b.key)) ∧ Match a xs x v stamp seen

theorem identity_iff (a : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (stamp seen : Moment) :
    identity a xs x v stamp seen = .yes ↔ Selected a xs x v stamp seen := by
  have ok : (v != Choice.one || criteria a)=true ↔ (v=.one → a≠{seller:=a.seller}) := by
    unfold Ne
    rw [←criteria_iff a]
    cases v <;> cases criteria a <;> simp
  unfold identity Selected
  split <;> rename_i h <;> simp only [Bool.and_eq_true,ok,Many.distinct_iff] at h
  · exact (descriptionOnly_iff ..).trans ⟨fun p => ⟨h.1,h.2,p⟩,fun p => p.2.2⟩
  · constructor
    · intro e; cases e
    · exact fun p => (h ⟨p.1,p.2.1⟩).elim

structure Origin where
  party : Person
  date : Moment
  deriving Repr, DecidableEq
structure Outcome where
  atStart : Origin
  acquired : Origin
  part : Share
  deriving Repr, DecidableEq

def move (a : Agreement) (s : Sale) (d : Moment) : Move :=
  ⟨a.id,s.right.b.deal,s.right.b.key,s.right.b.debtor,a.seller,a.buyer,d⟩

def shift (a : Agreement) (s : Sale) (stamp : Moment) : Event :=
  ⟨move a s stamp,.agreement ⟨a.seller,a.buyer,true,true,s.right.b.units⟩,some stamp⟩

def receive (a : Agreement) (d : Description) (xs : List Sale) (x : Sale) (v : Choice)
    (cut seen : Moment) (ok complete : Bool) : Option Outcome := do
  let date ← whenAt a x x.born
  if complete && cut.through seen && decide (d.seller=a.seller) && decide (identity d xs x v date seen = .yes) then
    let part ← change x.right (shift a x date) cut ok
    some ⟨⟨a.seller,x.born⟩,⟨a.buyer,date⟩,part⟩
  else none

theorem received_iff (a : Agreement) (d : Description) (xs : List Sale) (x : Sale) (v : Choice)
    (cut seen : Moment) (ok complete : Bool) (z : Outcome) :
    receive a d xs x v cut seen ok complete = some z ↔
    ∃ date, whenAt a x x.born=some date ∧ complete=true ∧ cut.through seen=true ∧ d.seller=a.seller ∧
      Selected d xs x v date seen ∧ Change x.right (shift a x date) cut ok z.part ∧
      z.atStart=⟨a.seller,x.born⟩ ∧ z.acquired=⟨a.buyer,date⟩ := by
  simp only [receive,bind,Option.bind_eq_some,←identity_iff,←change_iff]
  apply exists_congr;intro date;apply and_congr_right;intro _
  split
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    cases z
    simp [h.1.1.1,h.1.1.2,h.1.2,h.2,and_assoc,and_left_comm,and_comm]
    intro _;constructor <;> rintro ⟨a,b⟩ <;> exact ⟨a.symm,b.symm⟩
  · next h =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    constructor
    · simp
    · rintro ⟨e,k,q,w,_⟩;exact False.elim (h ⟨⟨⟨e,k⟩,q⟩,w⟩)

theorem order (a : Agreement) (d : Description) (xs : List Sale) (x : Sale) (v : Choice)
    (cut seen : Moment) (ok complete : Bool) (z : Outcome)
    (h : receive a d xs x v cut seen ok complete = some z) :
    z.atStart.date.through z.acquired.date=true ∧ z.acquired.date.through cut=true ∧
    z.atStart.party=a.seller ∧ z.acquired.party=a.buyer ∧ z.part.acquired.terms=x.right.terms := by
  obtain ⟨date,w,_,_,_,_,c,s,q⟩ := (received_iff ..).mp h
  rw [s,q]
  have i := immutable _ _ _ _ _ ((change_iff ..).mpr c)
  exact ⟨(never_early _ _ _ _ w).1,c.2.1,rfl,rfl,i.2.2.1⟩
end Dogma.Cession.Prospect
