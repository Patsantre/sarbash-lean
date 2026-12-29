import Dogma.GuaranteeCopies
import Dogma.GuaranteeAll
import Dogma.GuaranteeRemedy
import Dogma.GuaranteeAllocation


set_option autoImplicit false
namespace Dogma.Guarantee.Harm.Injury
inductive Source where | demand | leaf (kind : Key) deriving DecidableEq
structure Finding where
  doc : Key
  claim : Key
  byWhom : Person
  payment : Key
  source : Source
  caused : Evidence
structure File where
  copy : Reliance.Delivery
  debt : Key
  face : Nat
  f : Call.Request
  marks : List Review.Appearance
  money : Item Ledger.Payment
  atCut : Moment
  back : Option (Item Main.Refund)
  charge : Option Main.Funding
  closed : Evidence
  baseless : Evidence
  findings : List Finding
  anyway : Nat
  known : List Observation

def g (x : File) := x.copy.sent.text
def packet (x : File) : Review.Inquiry :=
  let d := x.copy.sent
  ⟨g x,d.filing,x.debt,x.face,x.marks,d.filing.required.map (·.kind),d.since,(g x).last,
    Call.Bundle.time d.filing x.f⟩
def sent (x : File) :=
  x.closed==Evidence.yes && x.money.uid != x.f.main.demand &&
    Call.Bundle.ready x.copy x.f x.face && x.money.time.through x.atCut &&
    (Unified.withInspection (packet x) x.f x.money x.atCut).isSome
def proved (x : File) : Source → Bool
  | .demand => x.baseless==Evidence.yes
  | .leaf k => x.f.main.annexes.any (fun a => a.kind==k) &&
    x.marks.any (fun a => Review.selected .demand x.f a && a.exhibit==k && a.actual==some false)
def reason (x : File) (a : Finding) :=
  a.doc==(g x).id && a.claim==x.f.main.demand && a.byWhom==(g x).parties.named &&
    a.payment==x.money.uid && a.caused==Evidence.yes && proved x a.source
theorem reason_iff (x a) : reason x a=true ↔
    a.doc=(g x).id ∧ a.claim=x.f.main.demand ∧ a.byWhom=(g x).parties.named ∧
    a.payment=x.money.uid ∧ a.caused=.yes ∧
    match a.source with
    | .demand => x.baseless=.yes
    | .leaf k => (∃ p ∈ x.f.main.annexes, p.kind=k) ∧
      ∃ m ∈ x.marks, Review.selected .demand x.f m=true ∧ m.exhibit=k ∧ m.actual=some false := by
  cases h : a.source <;> simp [reason,h,proved,List.any_eq_true,and_assoc]

def reimbursed (x : File) (u : Item Main.Refund) :=
  u.deal==(g x).id && u.uid != x.money.uid && u.uid != x.f.main.demand &&
    u.what.payment==x.money.uid && u.what.fromParty==(g x).parties.principal &&
    u.what.toParty==(g x).parties.guarantor && u.what.asset==(g x).object &&
    u.what.received && x.money.time.earlier u.time && u.time.through x.atCut &&
    decide (0<u.what.amount ∧ u.what.amount≤x.money.what.units)

def coverage (x : File) :=
  match x.back,x.charge with
  | none,none => some (0,0)
  | none,some _ => none
  | some u,q =>
    if reimbursed x u && q.all (fun (c : Main.Funding) => c.principal==u.what.fromParty && c.refund==u.uid) then
      some (u.what.amount,(q.map Main.extra).getD 0)
    else none

theorem direction (x u) : reimbursed x u=true ↔
    u.deal=(g x).id ∧ u.uid≠x.money.uid ∧ u.uid≠x.f.main.demand ∧ u.what.payment=x.money.uid ∧
    u.what.fromParty=(g x).parties.principal ∧ u.what.toParty=(g x).parties.guarantor ∧
    u.what.asset=(g x).object ∧ u.what.received=true ∧ x.money.time.earlier u.time=true ∧
    u.time.through x.atCut=true ∧ 0<u.what.amount ∧ u.what.amount≤x.money.what.units := by
  simp [reimbursed,and_assoc]
def loss (x : File) (m b c : Nat) : Loss :=
  ⟨x.money.what.units,m,x.anyway,b,c,true⟩
def facts (x : File) (m b : Nat) :=
  sent x && x.findings.any (reason x) && decide (x.anyway≤x.money.what.units) &&
    complete x.known x.money.what.units (x.money.what.units-x.anyway) m b

def reasons (x : File) : Reasons :=
  ⟨x.findings.any (fun a => reason x a && a.source==Source.demand),
   x.findings.any (fun a => reason x a && a.source != Source.demand)⟩

theorem sources (x : File) : ((reasons x).unreasonable || (reasons x).unreliable)=true ↔
    ∃ a ∈ x.findings, reason x a=true := by
  simp [reasons,List.any_eq_true]
  constructor
  · rintro (⟨a,j,u,_⟩|⟨a,j,u,_⟩) <;> exact ⟨a,j,u⟩
  · rintro ⟨a,j,u⟩
    by_cases h : a.source=.demand
    · exact .inl ⟨a,j,u,h⟩
    · exact .inr ⟨a,j,u,h⟩
def award (x : File) (b : Nat) := do
  let (m,c) ← coverage x
  if facts x m b then payable .net (reasons x) (loss x m b c) else none

theorem apply_iff (x b z) : award x b=some z ↔
    ∃ m c, coverage x=some (m,c) ∧ sent x=true ∧ (∃ a ∈ x.findings, reason x a=true) ∧
    x.anyway≤x.money.what.units ∧ complete x.known x.money.what.units
      (x.money.what.units-x.anyway) m b=true ∧
    payable .net (reasons x) (loss x m b c)=some z := by
  cases i : coverage x with
  | none => simp [award,i]
  | some q =>
    obtain ⟨m,c⟩ := q
    have h : facts x m b=true ↔ sent x=true ∧ (∃ a ∈ x.findings, reason x a=true) ∧
        x.anyway≤x.money.what.units ∧ complete x.known x.money.what.units
          (x.money.what.units-x.anyway) m b=true := by
      simp [facts,List.any_eq_true,and_assoc]
    simp [award,i,h,and_assoc]
    split
    · next H => simp [H.1,H.2.1,H.2.2.1,H.2.2.2]
    · next H =>
        constructor
        · intro a; cases a
        · rintro ⟨f,a,p,q,_⟩; exact (H ⟨f,a,p,q⟩).elim

theorem neverTwice (x b z) (p : award x b=some z) :
    z.bank+z.applicant=x.money.what.units-x.anyway ∧
      ∃ m c, coverage x=some (m,c) ∧ z.applicant≤m ∧ z.bank≤x.money.what.units-m := by
  obtain ⟨m,c,u,_,e,_,_,w⟩ := (apply_iff ..).mp p
  obtain ⟨r,o,l⟩ := once _ _ _ w
  have h := (sources x).mpr e
  simp only [h,loss,Bool.true_and,if_true] at r
  exact ⟨r,m,c,u,l,o⟩
end Dogma.Guarantee.Harm.Injury
