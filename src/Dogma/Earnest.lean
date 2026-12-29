import Dogma.GuaranteeRecourse



set_option autoImplicit false
namespace Dogma.Earnest

inductive Intent where | unknown | advance | earnest deriving DecidableEq, Repr
inductive Proof where | witnesses | other | agreedText | unconfirmed deriving DecidableEq, Repr
inductive Form where | presumptive | barrier deriving DecidableEq, Repr
inductive Finding where | notPaid | earnest | advance | outsidePrice deriving DecidableEq, Repr
structure Payment where
  contract : Key
  payer : Person
  recipient : Person
  money : Bool
  transferred : Moment
  sum : Nat
structure Sale where
  id : Key
  buyer : Person
  seller : Person
  price : Nat
  due : Moment
structure Exhibit where
  contract : Key
  observed : Moment
  supports : Intent
  how : Proof
structure Evidence where
  text : Option Exhibit
  conclusion : Option Exhibit

def amount (s : Sale) (f : Payment) (d : Moment) :=
  if s.id=f.contract ∧ f.payer=s.buyer ∧ f.recipient=s.seller ∧
      f.money=true ∧ f.transferred.through d=true ∧ s.buyer≠s.seller then f.sum else 0

theorem paid (s f t n) (h : 0<n) :
    amount s f t=n ↔ s.id=f.contract ∧ f.payer=s.buyer ∧ f.recipient=s.seller ∧
    f.money=true ∧ f.transferred.through t=true ∧ s.buyer≠s.seller ∧ f.sum=n := by
  simp [amount]
  split
  · simp_all
  · rename_i m
    constructor
    · intro k
      omega
    · rintro ⟨a,b,c,d,e,q,_⟩
      exact False.elim (m ⟨a,b,c,d,e,q⟩)
def available (s : Sale) (d : Moment) (x : Exhibit) :=
  s.id==x.contract && x.observed.through d
def written (s : Sale) (d : Moment) (e : Evidence) :=
  e.text.any (fun x => available s d x && x.how==Proof.agreedText)
def explicit (s : Sale) (d : Moment) (x : Exhibit) :=
  available s d x && x.how==Proof.agreedText && x.supports==Intent.earnest

def earnestWriting (s : Sale) (d : Moment) (e : Evidence) :=
  e.text.any (explicit s d) || e.conclusion.any (explicit s d)





def readAs (s : Sale) (d : Moment) (e : Evidence) :=
  let text := if written s d e then (e.text.map Exhibit.supports).getD .unknown else .unknown
  let usable := fun (x : Exhibit) => available s d x &&
    (x.how==Proof.other || (x.how==Proof.agreedText && x.supports != Intent.unknown))
  ((e.conclusion.filter usable).map Exhibit.supports).getD text

theorem silent (s d e) (x : Exhibit) (h : x.how=.witnesses) :
    readAs s d ⟨e,some x⟩=readAs s d ⟨e,none⟩ := by
  simp [readAs,written,h,Option.filter]

theorem secondSilent (s d e) (x : Exhibit) (h : x.how=.agreedText)
    (u : x.supports=.unknown) :
    readAs s d ⟨e,some x⟩=readAs s d ⟨e,none⟩ := by
  simp [readAs,written,h,u,Option.filter]

theorem specified (s d e) : earnestWriting s d e=true ↔
    ∃ x, (e.text=some x ∨ e.conclusion=some x) ∧ s.id=x.contract ∧ x.observed.through d=true ∧
      x.how=.agreedText ∧ x.supports=.earnest := by
  cases g : e.text <;> cases h : e.conclusion <;>
    simp [earnestWriting,explicit,available,Option.any,h,g,and_assoc]
  exact ⟨fun k => k.elim (fun p => ⟨_,.inl rfl,p⟩) (fun p => ⟨_,.inr rfl,p⟩),
         fun ⟨_,l,n⟩ => l.elim (fun h => .inl (h.symm ▸ n)) (fun h => .inr (h.symm ▸ n))⟩

def classify (v : Form) (s : Sale) (f : Payment) (day seen : Moment) (e : Evidence) :=
  if amount s f day=0 then Finding.notPaid
  else if s.price < amount s f day then .outsidePrice
  else if readAs s seen e=Intent.earnest ∧ (v=Form.presumptive ∨ earnestWriting s seen e=true)
    then .earnest else .advance

theorem affirmative (v s f day seen e) : classify v s f day seen e=.earnest ↔
    0<amount s f day ∧ amount s f day≤s.price ∧ readAs s seen e=.earnest ∧ (v=.presumptive ∨ earnestWriting s seen e=true) := by
  unfold classify
  split
  · simp_all
  · split
    · simp_all; omega
    · split <;> simp_all <;> omega

theorem doubt (s f day seen e) (h : 0<amount s f day) (price : amount s f day≤s.price) (a : readAs s seen e=.unknown) :
    classify .presumptive s f day seen e=.advance := by
  simp [classify,Nat.ne_of_gt h,Nat.not_lt_of_ge price,a]
theorem noTestimony (s f day seen x) (w : Exhibit.how x=.witnesses) :
    let e : Evidence := ⟨none,some x⟩
    0<amount s f day → amount s f day≤s.price → classify .presumptive s f day seen e=.advance := by
  intro e pos price
  apply doubt _ _ _ _ _ pos price
  simp [e,readAs,w,written,Option.any,Option.filter]

def writingRequired (sum : Nat) := decide (sum>0)
theorem every_size (n) (h : 0<n) : writingRequired n=true := decide_eq_true h

def sale : Sale := ⟨7,1,2,100,⟨8,2⟩⟩
def transfer (n : Nat) : Payment := ⟨7,1,2,true,⟨1,1⟩,n⟩
def exhibit (d : Nat) (k : Intent) (r : Proof) : Exhibit := ⟨7,⟨d,1⟩,k,r⟩
def assess (v : Form) (e : Evidence) :=
  classify v sale (transfer 1) ⟨1,1⟩ ⟨2,1⟩ e
def caseProof (r : Proof) : Evidence := ⟨none,some (exhibit 2 .earnest r)⟩
theorem single :
    assess .presumptive ⟨none,none⟩=.advance ∧
    assess .presumptive (caseProof .witnesses)=.advance ∧
    assess .presumptive (caseProof .unconfirmed)=.advance ∧
    assess .presumptive (caseProof .other)=.earnest ∧
    assess .barrier (caseProof .other)=.advance ∧
    assess .presumptive ⟨some (exhibit 1 .unknown .agreedText),none⟩=.advance ∧
    assess .presumptive ⟨none,some (exhibit 3 .earnest .other)⟩=.advance ∧
    assess .presumptive ⟨none,some {exhibit 1 .earnest .other with contract:=8}⟩=.advance ∧
    amount sale {transfer 10 with recipient:=3} ⟨1,1⟩=0 ∧
    amount sale {transfer 10 with money:=false} ⟨1,1⟩=0 := by
  repeat' first | apply And.intro | rfl

def parse : Nat → Intent | 1 => .advance | 2 => .earnest | _ => .unknown
def label : Finding → Nat | .notPaid => 0 | .advance => 1 | .earnest => 2 | .outsidePrice => 3
def priorMeaning (d text result : Nat) :=
  let e : Evidence := ⟨some (exhibit 2 (parse text) .agreedText),some (exhibit 3 (parse result) .other)⟩
  let k := classify .presumptive sale (transfer 50) ⟨1,1⟩ ⟨d,2⟩ e
  [label k,(k==Finding.earnest).toNat,if k=.earnest then 50 else 0]
def priorForm (d w i : Nat) :=
  let e : Evidence := ⟨some (exhibit w .earnest .agreedText),if i=1 then some (exhibit 1 .earnest .other) else none⟩
  let k := classify .presumptive sale (transfer 50) ⟨1,1⟩ ⟨d,2⟩ e
  let found := written sale ⟨d,2⟩ e
  [found.toNat,label k,(!found && k==Finding.earnest).toNat]
def priorPrice (n intended key : Nat) :=
  let payment := {transfer n with contract:=if key=1 then 7 else 8}
  let e : Evidence := ⟨some (exhibit 1 (parse intended) .agreedText),none⟩
  let k := classify .presumptive sale payment ⟨1,1⟩ ⟨1,1⟩ e
  [label k,sale.price-amount sale payment ⟨1,1⟩,if k=.earnest then n else 0]
theorem excess_iff (v s f day seen e) :
    classify v s f day seen e=.outsidePrice ↔ s.price<amount s f day := by
  unfold classify
  split
  · simp_all
  · split <;> simp_all
    split <;> simp <;> omega
inductive Boundary where | full | part | separate deriving Repr, DecidableEq
def portions (u : Boundary) (v : Form) (s : Sale) (f : Payment) (day seen : Moment) (e : Evidence) :=
  let n := amount s f day
  let part := min n s.price
  let rest := n-part
  let mark := if u=.part && decide (s.price≤n ∧ 0<n) then Finding.outsidePrice
    else classify v s (if u=.separate then {f with sum:=part} else f) day seen e
  (mark,part,rest)
theorem partition (u v s f d t e) :
    let z := portions u v s f d t e
    z.2.1+z.2.2=amount s f d ∧ z.2.1≤s.price ∧
      (0<z.2.2 ↔ s.price<amount s f d) := by
  simp only [portions]
  omega

theorem borders :
    let evaluate := fun v s n => portions v .presumptive s (transfer n) ⟨1,1⟩ ⟨2,1⟩ (caseProof .other)
    evaluate .full {sale with price:=0} 10=(.outsidePrice,0,10) ∧
    evaluate .full sale 100=(.earnest,100,0) ∧ evaluate .part sale 100=(.outsidePrice,100,0) ∧
    evaluate .full sale 101=(.outsidePrice,100,1) ∧ evaluate .separate sale 101=(.earnest,100,1) ∧
    evaluate .part sale 99=(.earnest,99,0) := by
  repeat' first | apply And.intro | rfl

end Dogma.Earnest
