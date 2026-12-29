import Dogma.RenewalEffect
set_option autoImplicit false
namespace Dogma.Renewal.Security
open Dogma.Backing



structure Instrument where
  id : Key
  relation : Relation
  limit : Nat
  deriving DecidableEq

structure Assent where
  id : Key
  old : Key
  fresh : Key
  who : Person
  creditor : Person
  starts : Moment
  explicit : Bool
  original : Terms
  anyRemainder : Bool
  replacement : Terms
  effective : Moment
  method : Obligations.Security.Method
  limit : Nat
  deriving DecidableEq



def consented (a : Assent) (units : Nat) : Terms :=
  if a.anyRemainder then {a.original with b:={a.original.b with units:=units}}
  else a.original

def agreesTo (p : Pact) (x : Instrument) (a : Assent) :=
  x.id==a.id && a.old==p.first.b.key && a.fresh==p.second.b.key &&
  a.who==x.relation.provider && a.creditor==x.relation.beneficiary &&
  a.starts.through p.effective && a.explicit &&
  consented a p.first.b.units==p.first && a.replacement==p.second &&
  a.effective==p.effective && a.method==x.relation.method && a.limit==x.limit

def Assents (p : Pact) (x : Instrument) (a : Assent) :=
  x.id=a.id ∧ a.old=p.first.b.key ∧ a.fresh=p.second.b.key ∧
  a.who=x.relation.provider ∧ a.creditor=x.relation.beneficiary ∧
  a.starts.through p.effective=true ∧ a.explicit=true ∧
  consented a p.first.b.units=p.first ∧ a.replacement=p.second ∧
  a.effective=p.effective ∧ a.method=x.relation.method ∧ a.limit=x.limit

theorem consents (p x) (xs : List Assent) :
    xs.any (agreesTo p x)=true ↔ ∃ a ∈ xs, Assents p x a := by
  simp [List.any_eq_true,agreesTo,Assents,and_assoc]

inductive Parties where | signatories | pairAlone
  deriving Repr, DecidableEq



inductive Special where | ordinary | keep | endIt | openQuestion
  deriving Repr, DecidableEq

structure File where
  item : Instrument
  agreedByPair : Bool
  consents : List Assent
  otherRule : Special
  deriving DecidableEq

def accepts (v : Parties) (p : Pact) (x : File) :=
  v == .pairAlone || p.first.b.debtor == x.item.relation.provider ||
  x.consents.any (agreesTo p x.item)

def shape (v : Parties) (p : Pact) (x : File) : Carry.File :=
  let r := x.item.relation
  ⟨r,p.second.b,r.provider,p.second.b.key,
    ⟨x.agreedByPair && x.otherRule== .ordinary,x.otherRule== .keep,
      accepts v p x,x.otherRule== .keep⟩,true,p.effective,x.item.limit⟩

def eligible (v : Parties) (p : Pact) (x : File) :=
  x.otherRule=.keep ∨
    (x.agreedByPair=true ∧ x.otherRule=.ordinary ∧
      (v=.pairAlone ∨ p.first.b.debtor=x.item.relation.provider ∨
      ∃ a ∈ x.consents, Assents p x.item a))

theorem carried (v p x) :
    Carry.continueWith (shape v p x)=true ↔ eligible v p x := by
  simp [Carry.continue_iff,shape,accepts,eligible,agreesTo,Assents,and_assoc,or_assoc]
  exact or_comm

inductive Outcome where
  | otherDebt | outside | unchanged | independent | uncertain | released | linked
  deriving Repr, DecidableEq

def tied (p : Pact) (x : File) :=
  x.item.relation.main == p.first.b && attaches x.item.relation

def effectAt (v : Parties) (r : Reading) (p : Pact) (c : Moment) (x : File) :=
  if x.item.relation.main.key != p.first.b.key then Outcome.otherDebt else
  if !tied p x then .outside else
  if x.item.relation.method== .independentGuarantee then .independent else
  if !renew r p c then .unchanged else
  if x.otherRule== .openQuestion then .uncertain else
  if Carry.continueWith (shape v p x) then .linked else .released

def Within (r : Reading) (p : Pact) (c : Moment) (x : File) :=
  x.item.relation.main=p.first.b ∧ Tied x.item.relation ∧
    x.item.relation.method≠.independentGuarantee ∧ renew r p c=true ∧
    x.otherRule≠.openQuestion

theorem whenAdmitted (v r p c x) (h : Within r p c x) :
    effectAt v r p c x =
      if Carry.continueWith (shape v p x) then .linked else .released := by
  have k := congrArg Bond.key h.1
  have g : tied p x=true := by simp only [tied,Bool.and_eq_true,beq_iff_eq,attaches_iff]; exact ⟨h.1,h.2.1⟩
  simp [effectAt,k,g,h.2.2.1,h.2.2.2.1,h.2.2.2.2]

theorem scope (v r p c x) (k : effectAt v r p c x=.linked ∨ effectAt v r p c x=.released) :
    Within r p c x := by
  simp only [effectAt] at k
  split at k
  · simp at k
  · split at k
    · simp at k
    · rename_i h
      have t : tied p x=true := by cases e : tied p x <;> simp [e] at *
      simp only [tied,Bool.and_eq_true,beq_iff_eq,attaches_iff] at t
      split at k
      · simp at k
      · rename_i m
        split at k
        · simp at k
        · rename_i n
          split at k
          · simp at k
          · rename_i u
            exact ⟨t.1,t.2,by simpa using m,by simpa using n,by simpa using u⟩

theorem follows (v r p c x) :
    effectAt v r p c x=.linked ↔ Within r p c x ∧ eligible v p x := by
  by_cases h : Within r p c x
  · rw [whenAdmitted _ _ _ _ _ h,←carried]
    cases Carry.continueWith (shape v p x) <;> simp [h]
  · exact ⟨fun k => False.elim (h (scope _ _ _ _ _ (.inl k))),fun k => False.elim (h k.1)⟩

theorem lost (v r p c x) :
    effectAt v r p c x=.released ↔ Within r p c x ∧ ¬eligible v p x := by
  by_cases h : Within r p c x
  · rw [whenAdmitted _ _ _ _ _ h,←carried]
    cases Carry.continueWith (shape v p x) <;> simp [h]
  · exact ⟨fun k => False.elim (h (scope _ _ _ _ _ (.inr k))),fun k => False.elim (h k.1)⟩

theorem outsideParty (r p c x) (g : Within r p c x)
    (f : x.otherRule=.ordinary) (j : x.agreedByPair=true) (u : p.first.b.debtor≠x.item.relation.provider) :
    (effectAt .signatories r p c x=.linked ↔ ∃ a ∈ x.consents, Assents p x.item a) ∧
      effectAt .pairAlone r p c x=.linked := by
  simp [follows,g,eligible,f,j,u]
theorem matchesSecurity (r p c x)
    (h : effectAt .signatories r p c x=.linked)
    (f : x.otherRule=.ordinary) (u : p.first.b.debtor≠x.item.relation.provider) :
    x.agreedByPair=true ∧ ∃ a ∈ x.consents, a.replacement=p.second ∧
      a.effective=p.effective ∧ a.method=x.item.relation.method ∧ a.limit=x.item.limit ∧
      (a.anyRemainder=false → a.original=p.first) := by
  obtain ⟨_,a⟩ := (follows ..).mp h
  rcases a with alt|⟨j,_,same|self|⟨k,m,d⟩⟩
  · simp [f] at alt
  · cases same
  · contradiction
  obtain ⟨_,_,_,_,_,_,_,g,v,w,e,l⟩ := d
  exact ⟨j,k,m,v,w,e,l,fun q => by simpa [consented,q] using g⟩



def document (v : Parties) (r : Reading) (p : Pact) (t : Moment) (x : File) :=
  if effectAt v r p t x=.linked ∨ effectAt v r p t x=.released then some (shape v p x)
  else none

theorem document_iff (v r p t x a) :
    document v r p t x=some a ↔ Within r p t x ∧ a=shape v p x := by
  by_cases h : Within r p t x
  · have e := whenAdmitted v r p t x h
    cases k : Carry.continueWith (shape v p x) <;> simp [document,e,h,k,eq_comm]
  · have e : ¬(effectAt v r p t x=.linked ∨ effectAt v r p t x=.released) :=
      fun b => h (scope _ _ _ _ _ b)
    rw [document,if_neg e];simp [h]

def accounts (v : Parties) (r : Reading) (p : Pact) (t : Moment) (x : File) (l : Carry.Loss) :=
  (document v r p t x).bind fun a => Carry.accounts a l t true

theorem accounts_iff (v r p t x l z) : accounts v r p t x l=some z ↔
    Within r p t x ∧ Carry.accounts (shape v p x) l t true=some z := by
  simp only [accounts,Option.bind_eq_some,document_iff]
  constructor
  · rintro ⟨a,⟨w,rfl⟩,k⟩;exact ⟨w,k⟩
  · rintro ⟨w,k⟩;exact ⟨_,⟨w,rfl⟩,k⟩

theorem exactAmounts (v r p t x l z) (ok : accounts v r p t x l=some z) :
    renew r p t=true ∧ z.held=0 ∧ z.rentClaim=none ∧
    z.creditedToLoss+z.refundable=x.item.limit ∧
    ((effectAt v r p t x=.linked ∧ z.creditedToLoss=min x.item.limit l.amount) ∨
     (effectAt v r p t x=.released ∧ z.creditedToLoss=0)) := by
  obtain ⟨w,e⟩ := (accounts_iff ..).mp ok
  obtain ⟨u,sum,a,b,_⟩ := Carry.used _ _ _ _ _ e
  have h := b rfl
  rw [h,Nat.zero_add] at sum
  refine ⟨w.2.2.2.1,h,u,sum,?_⟩
  rw [whenAdmitted _ _ _ _ _ w]
  cases k : Carry.continueWith (shape v p x) <;> simp only [k] at a
  · exact .inr ⟨rfl,a⟩
  · exact .inl ⟨rfl,a⟩
end Dogma.Renewal.Security
