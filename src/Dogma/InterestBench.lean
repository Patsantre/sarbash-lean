import Dogma.InterestObligation
import Dogma.InterestPublication
import Dogma.RateAgreement




set_option autoImplicit false
namespace Dogma.Overdue.Review.Bench
open Compound (Terms permitted)
open Compound.Pair (File first last)
open PublicationFile (Papers)
structure Source where
  path : File
  incident : Key
  kind : Redress.Breach
  year : Nat
  papers : Papers
  deriving Repr, DecidableEq

def dated (f : File) :=
  f.fromTime.day==f.firstDue.day && f.firstDue.day+1==f.reopen.day &&
    f.reopen.day==f.secondDue.day

def fixing (q : Source) (s : Moment) (x : Special) :=
  x.source==Origin.agreement && x.debt==q.path.debt && x.justified==Evidence.yes &&
  decide (x.first≤q.path.fromTime.day ∧ q.path.secondDue.day≤x.last ∧
    x.known≤s.day ∧ 0<q.year ∧ x.rate%q.year=0)

def specialRate (q : Source) (s : Moment) :=
  (q.papers.rates.special.filter (fixing q s)).map (fun x => x.rate/q.year)

theorem agreed (q s i) : specialRate q s=some i ↔
    ∃ x, q.papers.rates.special=some x ∧ x.source=.agreement ∧ x.debt=q.path.debt ∧
      x.justified=.yes ∧ x.first≤q.path.fromTime.day ∧ q.path.secondDue.day≤x.last ∧
      x.known≤s.day ∧ 0<q.year ∧ x.rate%q.year=0 ∧ x.rate/q.year=i := by
  cases e : q.papers.rates.special <;> simp [specialRate,e,Option.filter,fixing,and_assoc]

def market (q : Source) : Papers :=
  {q.papers with rates:={q.papers.rates with special:=none}}
def rateOn (q : Source) (s : Moment) (d : Nat) := do
  let n ← PublicationFile.rate q.path.debt s (market q) d
  if 0<q.year ∧ n%q.year=0 then some (n/q.year) else none

theorem fromBook (q s d i) : rateOn q s d=some i ↔
    ∃ n, (q.papers.place.holder=q.papers.rates.forum ∧ q.papers.place.holder.creditor=q.path.debt.creditor ∧
      q.papers.place.first≤d ∧ d≤q.papers.place.last ∧ q.papers.place.known.through s=true ∧
      q.papers.place.accepted=.yes ∧ PublicationFile.Statement q.path.debt s (market q) d n ∧
        ∀ m, PublicationFile.Statement q.path.debt s (market q) d m → m=n) ∧
      0<q.year ∧ n%q.year=0 ∧ n/q.year=i := by
  have h : PublicationFile.route q.path.debt s.day d (market q).rates.special=.normal := rfl
  simp only [rateOn,bind,Option.bind_eq_some,PublicationFile.ordinary _ _ _ _ _ h,
    Defects.if_result,Option.some.injEq,and_assoc]
  rfl

def total (f : File) (c : Bool) (i j : Nat) :=
  (Compound.Credit.read c false [first f i,last f j]).balance.earned

def floors (q : Source) (s : Moment) (c : Bool) := do
  let i ← rateOn q s q.path.fromTime.day
  let k ← rateOn q s q.path.reopen.day
  return (total q.path false i k,total q.path c i k)

theorem sameData (q s c n m) : floors q s c=some (n,m) ↔
    ∃ i k, rateOn q s q.path.fromTime.day=some i ∧ rateOn q s q.path.reopen.day=some k ∧
      total q.path false i k=n ∧ total q.path c i k=m := by
  simp only [floors,bind,pure,Option.bind_eq_some,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨i,a,k,b,g⟩
    exact ⟨i,k,a,b,g⟩
  rintro ⟨i,k,a,b,g⟩
  exact ⟨i,a,k,b,g⟩

def paper (q : Source) (n x y : Nat) : Bill :=
  ⟨⟨q.path.debt,q.incident,q.path.fromTime,q.kind⟩,q.path.secondDue,⟨true,n,x,y,0⟩⟩

def ruling (q : Source) (s : Moment) (j : Review) (f : Floor) (n : Nat)
    (bounds : Option (Nat × Nat)) :=
  match bounds with
  | some (x,y) => evaluate .quotation (paper q n x y) s f j
  | none =>
    if !valid (paper q n 0 0) s j then Ruling.invalid
    else if !j.known.through s || j.proposed==n then .award n
    else if n<j.proposed || !grounds .quotation (paper q n 0 0).bill j then .invalid
    else .pending

theorem lowerBound (q s j f n x a) (p : x<n) :
    ruling q s j f n a=.award x ↔
    ∃ l h, a=some (l,h) ∧ valid (paper q n l h) s j=true ∧ j.known.through s=true ∧
      May .quotation (paper q n l h).bill j ∧ x=j.proposed ∧ high f (paper q n l h).bill≤x := by
  cases a with
  | none => simp [ruling]; (repeat' split) <;> simp <;> omega
  | some z =>
    obtain ⟨l,h⟩ := z
    simp only [ruling,lower _ _ _ _ _ _ (show x<(paper q n l h).bill.agreedTotal from p)]
    simp [and_assoc]

def scope (q : Source) (i : Nat) :=
  dated q.path && q.path.payments.isEmpty && Compound.Pair.admitted q.path i &&
    q.incident != q.path.debt.key && q.incident != q.path.key

structure Line where
  compound : Bool
  original : Nat
  bounds : Option (Nat × Nat)
  judgment : Ruling
  deriving DecidableEq, Repr

def reference (s : Moment) (j : Review) := if j.known.through s then j.known else s
def check (q : Source) (s : Moment) (j : Review) (f : Floor) :=
  let t := reference s j
  match specialRate q t with
  | none => []
  | some i =>
    if scope q i then
      (permitted q.path.terms).options.map fun c =>
        let a := total q.path c i i
        let h := floors q t c
        Line.mk c a h (ruling q s j f a h)
    else []

theorem checked (q s j f c n a z) :
    Line.mk c n a z ∈ check q s j f ↔
    ∃ i, specialRate q (reference s j)=some i ∧ scope q i=true ∧
      (permitted q.path.terms).allows c=true ∧ total q.path c i i=n ∧
      floors q (reference s j) c=a ∧ ruling q s j f n a=z := by
  cases e : specialRate q (reference s j) with
  | none => simp [check,e]
  | some i =>
    cases g : scope q i
    · simp [check,e,g]
    simp only [check,e,g,if_true,List.mem_map,Line.mk.injEq,Evidence.option_iff]
    simp
    constructor
    · rintro ⟨b,u,rfl,rfl,rfl,rfl⟩
      exact ⟨g,u,rfl,rfl,rfl⟩
    rintro ⟨_,u,rfl,rfl,rfl⟩
    exact ⟨c,u,rfl,rfl,rfl,rfl⟩

end Dogma.Overdue.Review.Bench
