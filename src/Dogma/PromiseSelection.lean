import Dogma.PromiseScope





set_option autoImplicit false
namespace Dogma.Personal.Promise.Selection
open Obligations.Surety (Formation)
structure Record where
  bond : Bond
  due : Option Moment
  deriving DecidableEq, Repr
structure Description where
  creditor : Person
  debtor : Person
  kind : Option Object
  date : Option Moment
  cause : Option Key
  size : Option Nat
  deriving DecidableEq, Repr
structure Inventory where
  complete : Evidence
  entries : List Record

def fits (s : Description) (r : Record) :=
  r.bond.creditor==s.creditor && r.bond.debtor==s.debtor &&
  s.kind.all (fun o => o==r.bond.object) && s.date.all (fun t => some t==r.due) &&
  s.cause.all (fun k => k==r.bond.source) && s.size.all (fun n => n==r.bond.units)

def Described (s : Description) (r : Record) :=
  r.bond.creditor=s.creditor ∧ r.bond.debtor=s.debtor ∧
  (∀ o,s.kind=some o → o=r.bond.object) ∧ (∀ t,s.date=some t → some t=r.due) ∧
  (∀ k,s.cause=some k → k=r.bond.source) ∧ (∀ n,s.size=some n → n=r.bond.units)

theorem fits_iff (s r) : fits s r=true ↔ Described s r := by
  cases a : s.kind <;> cases b : s.date <;> cases c : s.cause <;> cases d : s.size <;>
    simp [fits,Described,a,b,c,d,Option.all,and_assoc]

def same (r x : Record) := r.bond.deal==x.bond.deal && r.bond.key==x.bond.key
def select (s : Description) (xs : Inventory) : Option Record := do
  let r ← (xs.entries.filter (fits s)).head?
  if xs.complete==.yes && xs.entries.all (fun x => !(fits s x || same r x) || x==r)
    then some r else none

def Determined (s : Description) (xs : Inventory) (r : Record) :=
  xs.complete=.yes ∧ r ∈ xs.entries ∧ Described s r ∧
  ∀ x ∈ xs.entries, (Described s x ∨ r.bond.deal=x.bond.deal ∧ r.bond.key=x.bond.key) → x=r

theorem confirm (s xs r) : select s xs=some r ↔ Determined s xs r := by
  have incl (x : Record) : x ∈ xs.entries.filter (fits s) ↔
      x ∈ xs.entries ∧ Described s x := by simp only [List.mem_filter,fits_iff]
  have all (q : Record) :
      (xs.complete==Evidence.yes && xs.entries.all (fun x => !(fits s x || same q x) || x==q))=true ↔
      xs.complete=.yes ∧
      ∀ x ∈ xs.entries, (Described s x ∨ q.bond.deal=x.bond.deal ∧ q.bond.key=x.bond.key) → x=q := by
    have logic (a b : Bool) : (!a || b)=true ↔ (a=true → b=true) := by cases a <;> cases b <;> decide
    simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,logic,Bool.or_eq_true,same,fits_iff]
  cases e : xs.entries.filter (fits s) with
  | nil =>
    rw [e] at incl
    exact iff_of_false (by simp [select,e])
      (fun h => by have w := (incl r).mpr ⟨h.2.1,h.2.2.1⟩;cases w)
  | cons y ys =>
    have m := (incl y).mp (by rw [e];exact List.mem_cons_self _ _)
    simp only [select,e,List.head?,bind,Option.bind]
    constructor
    · split <;> rename_i k
      · intro p
        obtain rfl := Option.some.inj p
        have z := (all _).mp k
        exact ⟨z.1,m.1,m.2,z.2⟩
      intro p; contradiction
    rintro ⟨a,_,_,g⟩
    have q := g y m.1 (Or.inl m.2)
    subst y
    exact if_pos ((all _).mpr ⟨a,g⟩)

structure Offer where
  id : Key
  surety : Person
  description : Description
  signed : Moment
  form : Formation

def derive (x : Offer) (r : Record) : Cover :=
  let s := x.description
  ⟨{id:=x.id,debtor:=s.debtor,creditor:=s.creditor,surety:=x.surety,
    formation:=x.form,scope:=.specified r.bond.key,effectiveFrom:=x.signed.day},
    .keys [r.bond.key],[r.bond],[],x.signed,0⟩

def claim (x : Offer) (xs : Inventory) (d : DebtBalance) (t : Moment) : Option Suit := do
  let r ← select x.description xs
  if contract x.form && r.bond==d.file.debt &&
     r.due.all (fun a => d.file.born.through a && d.file.defaultAt.any (fun u => a.earlier u))
    then recover (derive x r) d t else none

theorem entitlement (x xs d t a) : claim x xs d t=some a ↔
    ∃ r, Determined x.description xs r ∧ contract x.form=true ∧ r.bond=d.file.debt ∧
      r.due.all (fun k => d.file.born.through k && d.file.defaultAt.any (fun u => k.earlier u))=true ∧
      recover (derive x r) d t=some a := by
  simp only [claim,bind,Option.bind_eq_some,confirm]
  apply exists_congr
  intro r
  split <;> rename_i h <;> simp only [Bool.and_eq_true,beq_iff_eq,and_assoc] at h
  · simp [h.1,h.2.1,h.2.2]
  exact iff_of_false (by rintro ⟨_,l⟩;contradiction)
    (fun k => h ⟨k.2.1,k.2.2.1,k.2.2.2.1⟩)
end Dogma.Personal.Promise.Selection
