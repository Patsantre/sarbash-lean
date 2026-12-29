import Dogma.PledgeStatusBound

set_option autoImplicit false



namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime



structure Origin where
  deed : Instrument
  loan : Bond
  lien : Pledge
  signed : Moment

inductive Subject where
  | loss | decline
  deriving Repr, DecidableEq

def covers (q : Subject) (r : Rider) : Bool :=
  match q with
  | .loss => r.term.appliesToEnd
  | .decline => r.term.appliesToDecline



inductive Basis where
  | voidByText | voidByExtension | notCitizen | literalLimit
  deriving Repr, DecidableEq

structure Stamp where
  date : Moment
  basis : Basis
  deriving Repr, DecidableEq

def Basis.isVoid : Basis → Bool
  | .voidByText | .voidByExtension => true
  | .notCitizen | .literalLimit => false



def agreed (o : Origin) (r : Rider) : Bool :=
  let a := r.term
  let b := o.loan
  (match o.deed.check with | .ok _ => true | .error _ => false) &&
  contract o.deed.formation && o.deed.selects b.key b.debtor b.creditor &&
  o.lien.secured == b.key && o.lien.provider != o.deed.surety &&
  o.lien.provider != b.creditor &&
  a.instrument == o.deed.id && a.surety == o.deed.surety &&
  a.debtor == b.debtor && a.creditor == b.creditor &&
  a.loan == b.key && a.deal == b.deal && a.collateral == o.lien.id &&
  a.signature == o.signed && o.signed.through r.agreedAt &&
  r.agreedAt.through a.effective && a.creditorAccepts && a.suretyAccepts

def Agreement (o : Origin) (r : Rider) : Prop :=
  Founded o.deed ∧ contract o.deed.formation=true ∧
  o.deed.selects o.loan.key o.loan.debtor o.loan.creditor=true ∧
  o.lien.secured=o.loan.key ∧ o.lien.provider≠o.deed.surety ∧
  o.lien.provider≠o.loan.creditor ∧
  r.term.instrument=o.deed.id ∧ r.term.surety=o.deed.surety ∧
  r.term.debtor=o.loan.debtor ∧ r.term.creditor=o.loan.creditor ∧
  r.term.loan=o.loan.key ∧ r.term.deal=o.loan.deal ∧ r.term.collateral=o.lien.id ∧
  r.term.signature=o.signed ∧ o.signed.through r.agreedAt=true ∧
  r.agreedAt.through r.term.effective=true ∧
  r.term.creditorAccepts=true ∧ r.term.suretyAccepts=true

theorem agreement_iff (o r) : agreed o r=true ↔ Agreement o r := by
  unfold Agreement
  rw [← founded]
  cases h : o.deed.check with
  | error => simp [agreed,h]
  | ok u => cases u; simp [agreed,h,and_assoc]

def reason (l : Lost.Reading) (o : Origin) (q : Subject) : Basis :=
  if !o.deed.citizen then .notCitizen
  else match q with
    | .loss => .voidByText
    | .decline => if l.citizenForDecline then .voidByExtension else .literalLimit



def stamp (l : Lost.Reading) (o : Origin) (r : Rider) (cut : Moment) (q : Subject) :
    Option Stamp :=
  if agreed o r && covers q r && r.agreedAt.through cut then
    some ⟨r.agreedAt,reason l o q⟩
  else none

def Grounds (l : Lost.Reading) (o : Origin) (q : Subject) : Basis → Prop
  | .voidByText => o.deed.citizen=true ∧ q=.loss
  | .voidByExtension => o.deed.citizen=true ∧ q=.decline ∧ l.citizenForDecline=true
  | .notCitizen => o.deed.citizen=false
  | .literalLimit => o.deed.citizen=true ∧ q=.decline ∧ l.citizenForDecline=false

theorem reason_iff (l o q b) : reason l o q=b ↔ Grounds l o q b := by
  cases q <;> cases b <;> cases c : o.deed.citizen <;> cases k : l.citizenForDecline <;>
    simp [reason,Grounds,c,k]

theorem stamp_iff (l o r cut q t b) :
    stamp l o r cut q=some ⟨t,b⟩ ↔
      Agreement o r ∧ covers q r=true ∧ r.agreedAt.through cut=true ∧
      t=r.agreedAt ∧ Grounds l o q b := by
  simp [stamp,agreement_iff,reason_iff,and_assoc,eq_comm (a:=t)]

theorem absent_iff (l o r cut q) :
    stamp l o r cut q=none ↔
      ¬ (Agreement o r ∧ covers q r=true ∧ r.agreedAt.through cut=true) := by
  simp [stamp,agreement_iff,and_assoc]

theorem voidAt_iff (l o r cut q t) :
    (∃ b, stamp l o r cut q=some ⟨t,b⟩ ∧ b.isVoid=true) ↔
    Agreement o r ∧ covers q r=true ∧ r.agreedAt.through cut=true ∧
      t=r.agreedAt ∧ o.deed.citizen=true ∧ (q=.loss ∨ l.citizenForDecline=true) := by
  constructor
  · rintro ⟨b,h,v⟩
    obtain ⟨a,c,d,e,g⟩ := (stamp_iff ..).mp h
    refine ⟨a,c,d,e,?_⟩
    cases b with
    | voidByText => exact ⟨g.1,.inl g.2⟩
    | voidByExtension => exact ⟨g.1,.inr g.2.2⟩
    | _ => contradiction
  rintro ⟨a,c,d,e,h,k⟩
  cases q with
  | loss => exact ⟨.voidByText,(stamp_iff ..).mpr ⟨a,c,d,e,h,rfl⟩,rfl⟩
  | decline =>
    exact ⟨.voidByExtension,(stamp_iff ..).mpr ⟨a,c,d,e,h,rfl,k.resolve_left (by decide)⟩,rfl⟩

theorem identity (l o r cut q t b) (h : stamp l o r cut q=some ⟨t,b⟩) :
    r.term.instrument=o.deed.id ∧ r.term.surety=o.deed.surety ∧
    o.signed.through t=true ∧ t.through r.term.effective=true ∧ t.through cut=true := by
  obtain ⟨⟨_,_,_,_,_,_,k,p,_,_,_,_,_,_,s,e,_⟩,_,u,rfl,_⟩ := (stamp_iff ..).mp h
  exact ⟨k,p,s,e,u⟩

theorem foreignNumber (l o r cut q) (h : r.term.instrument≠o.deed.id) :
    stamp l o r cut q=none := by
  apply (absent_iff ..).mpr
  rintro ⟨⟨_,_,_,_,_,_,k,_⟩,_⟩
  exact h k

theorem stable (l o r q) (a b : Moment) (ha : r.agreedAt.through a=true)
    (hb : r.agreedAt.through b=true) :
    stamp l o r a q=stamp l o r b q := by simp [stamp,ha,hb]

end Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime
