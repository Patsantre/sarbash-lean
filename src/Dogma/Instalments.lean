import Dogma.Subsidiary
import Dogma.Quality



set_option autoImplicit false
namespace Dogma.Instalments
open Priority

inductive Basis where | law | act | terms | usage | nature
  deriving DecidableEq, Repr

structure Piece where
  basis : Basis
  claim : Key
  day : Option Nat
  amount : Option Nat
  deriving DecidableEq, Repr

structure Case where
  debt : Bond
  separable : Bool
  together : Bool
  inconvenience : Bool
  provisions : List Piece
  deriving DecidableEq, Repr

def fits (x : Item Delivery) (p : Piece) :=
  p.claim == x.what.forKey &&
  (p.day == none || p.day == some x.time.day) &&
  (p.amount == none || p.amount == some x.what.units)

def Matches (x : Item Delivery) (p : Piece) :=
  p.claim = x.what.forKey ∧ (p.day = none ∨ p.day = some x.time.day) ∧
    (p.amount = none ∨ p.amount = some x.what.units)

theorem fit_iff (x : Item Delivery) (p : Piece) :
    fits x p = true ↔ Matches x p := by simp [fits,Matches,and_assoc]

def permits (c : Case) (x : Item Delivery) := c.provisions.any (fits x)

theorem permission_iff (c : Case) (x : Item Delivery) :
    permits c x = true ↔ ∃ p ∈ c.provisions, Matches x p := by
  simp [permits,List.any_eq_true,fit_iff]

def allowsFrom (c : Case) (x : Item Delivery) (s : Basis) :=
  c.provisions.any fun p => fits x p && p.basis == s

def exceptions (c : Case) (x : Item Delivery) : Exceptions :=
  let f := allowsFrom c x
  ⟨f .law,f .act,f .terms,f .usage,f .nature⟩

theorem match_source (c : Case) (x : Item Delivery) :
    permits c x = true ↔ ∃ s, allowsFrom c x s = true := by
  simp only [allowsFrom,permits,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨p,h,q⟩ => ⟨p.basis,p,h,q,rfl⟩,fun ⟨_,p,h,q,_⟩ => ⟨p,h,q⟩⟩

theorem agreement (c : Case) (x : Item Delivery) :
    noneApply (exceptions c x) = true ↔ ¬ permits c x = true := by
  rw [clear_iff,match_source]
  unfold NoException exceptions
  constructor
  · rintro ⟨a,b,d,e,f⟩ ⟨s,h⟩
    cases s <;> simp_all
  · intro h
    have all (s : Basis) : allowsFrom c x s = false := by
      cases ht : allowsFrom c x s
      · rfl
      · exact False.elim (h ⟨s,ht⟩)
    exact ⟨all _,all _,all _,all _,all _⟩

def partialOffer (c : Case) (x : Item Delivery) :=
  c.debt.direct x && decide (x.what.units < c.debt.units)

def inside (c : Case) (x : Item Delivery) :=
  partialOffer c x && c.separable && !c.together

def Divisible (c : Case) (x : Item Delivery) :=
  Qualifies c.debt x ∧ x.what.units < c.debt.units ∧ c.separable = true ∧ c.together = false

theorem inside_iff (c : Case) (x : Item Delivery) :
    inside c x = true ↔ Divisible c x := by
  simp [inside,partialOffer,direct_iff,Divisible,and_assoc]

inductive Threshold where | ordinary | strengthen
  deriving DecidableEq, Repr
inductive Answer where
  | outside | losesFunction | mustBeWhole | clash | mayRefuse | mustAccept
  deriving DecidableEq, Repr

def decidePart (v : Threshold) (c : Case) (x : Item Delivery) : Answer :=
  if partialOffer c x then
    if c.separable then
      if c.together then if permits c x then .clash else .mustBeWhole
      else if permits c x || (v == .strengthen && !c.inconvenience) then .mustAccept else .mayRefuse
    else .losesFunction
  else .outside

theorem required_iff (v : Threshold) (c : Case) (x : Item Delivery) :
    decidePart v c x = .mustAccept ↔ Divisible c x ∧
      ((∃ p ∈ c.provisions, Matches x p) ∨ v = .strengthen ∧ c.inconvenience = false) := by
  rw [← inside_iff,← permission_iff]
  unfold decidePart inside
  cases partialOffer c x <;> cases c.separable <;> cases c.together <;>
    cases permits c x <;> simp

theorem denial_iff (c : Case) (x : Item Delivery) :
    decidePart .ordinary c x = .mayRefuse ↔
      Divisible c x ∧ ¬ ∃ p ∈ c.provisions, Matches x p := by
  rw [← inside_iff,← permission_iff]
  unfold decidePart inside
  cases partialOffer c x <;> cases c.separable <;> cases c.together <;>
    cases permits c x <;> simp

theorem earlier_model (c : Case) (x : Item Delivery) (hh : Divisible c x) (q : Inquiry) :
    gainRefusal q c.debt.units x.what.units (exceptions c x) = true ↔
    Subsidiary .gain q ∧ decidePart .ordinary c x = .mayRefuse := by
  rw [refusal_iff,denial_iff,← clear_iff,agreement,permission_iff]
  simp [hh,hh.2.1,hh.1.2.2.2]

def likelyFair (c : Case) (x : Item Delivery) :=
  decidePart .ordinary c x == .mayRefuse && !c.inconvenience



def admissible (c : Case) (x : Item Delivery) :=
  (c.debt.direct x && x.what.units == c.debt.units) || inside c x

theorem admissible_iff (c x) :
    admissible c x = true ↔
      (Qualifies c.debt x ∧ x.what.units = c.debt.units) ∨ Divisible c x := by
  simp [admissible,direct_iff,inside_iff]

def actual (c : Case) (e : Quality.Event) (cut : Moment) :=
  balance c.debt cut (if e.received && admissible c e.act then [e.act] else [])

theorem physicallyWhole (c : Case) (e : Quality.Event) (t : Moment) (whole : c.separable = false)
    (less : e.act.what.units < c.debt.units) :
    actual c e t = settle c.debt.units 0 := by
  simp [actual,admissible,inside,whole,Nat.ne_of_lt less,balance,volume]

inductive Sources where | paragraph | citation
  deriving DecidableEq, Repr



structure Policy where
  separable : Bool
  together : Bool
  inconvenience : Bool
  provisions : List Piece
  sources : Sources := .citation
  threshold : Threshold := .ordinary
  deriving DecidableEq, Repr

def Policy.forDebt (p : Policy) (b : Bond) : Case :=
  ⟨b,p.separable,p.together,p.inconvenience,
    p.provisions.filter (fun x => p.sources == .citation || x.basis != .act)⟩

def mustTake (p : Policy) (b : Bond) (x : Item Delivery) :=
  (b.direct x && x.what.units == b.units) ||
    decidePart p.threshold (p.forDebt b) x == Answer.mustAccept

def Due (p : Policy) (b : Bond) (x : Item Delivery) :=
  (Qualifies b x ∧ x.what.units = b.units) ∨
  (Divisible (p.forDebt b) x ∧
   ((∃ k ∈ p.provisions, (p.sources = .citation ∨ k.basis ≠ .act) ∧ Matches x k) ∨
    p.threshold = .strengthen ∧ p.inconvenience = false))

theorem must_iff (p b x) : mustTake p b x = true ↔ Due p b x := by
  simp [mustTake,Due,direct_iff,required_iff,Policy.forDebt,List.mem_filter,and_assoc]

theorem realizable (p b x) (h : mustTake p b x = true) :
    admissible (p.forDebt b) x = true := by
  rw [admissible_iff]
  rcases (must_iff ..).mp h with full | ⟨part,_⟩
  · exact .inl full
  · exact .inr part

theorem voluntary (c : Case) (e : Quality.Event) (t : Moment)
    (may : decidePart .ordinary c e.act = .mayRefuse)
    (taken : e.received = true) (seen : e.act.time.through t = true) :
    (actual c e t).openAmount = c.debt.units - e.act.what.units := by
  have d := ((denial_iff ..).mp may).1
  have good := (admissible_iff ..).mpr (Or.inr d)
  simp [actual,taken,good,balance,volume,seen,(direct_iff ..).mpr d.1,settle]

def price : Case :=
  ⟨⟨7,3,1,.agreement,10,20,.doAct,.money 1,100⟩,true,false,false,[]⟩

def offer (n day : Nat) : Item Delivery :=
  ⟨4,3,⟨day,1⟩,⟨7,10,20,.money 1,n⟩⟩
def loanMonth := {price with provisions:=[⟨.law,7,some 2,some 40⟩]}
def setOfGoods (simultaneous : Bool) : Case :=
  {price with debt:={price.debt with object:=.thing 4}, together:=simultaneous}
def piece (n : Nat) : Item Delivery :=
  {offer n 2 with what:={(offer n 2).what with object:=.thing 4}}
def teeth : Case :=
  {price with debt:={price.debt with object:=.service 12}, provisions:=[⟨.nature,7,none,some 50⟩]}

theorem examples :
    decidePart .ordinary {setOfGoods false with separable:=false} (piece 50) = .losesFunction ∧
    decidePart .ordinary (setOfGoods true) (piece 50) = .mustBeWhole ∧
    decidePart .ordinary (setOfGoods false) (piece 50) = .mayRefuse ∧
    decidePart .ordinary price (offer 50 2) = .mayRefuse ∧
    decidePart .ordinary price (offer 100 2) = .outside ∧
    decidePart .ordinary price (offer 0 2) = .outside ∧
    decidePart .ordinary loanMonth (offer 40 2) = .mustAccept ∧
    decidePart .ordinary loanMonth (offer 50 2) = .mayRefuse ∧
    decidePart .ordinary loanMonth (offer 40 3) = .mayRefuse ∧
    decidePart .ordinary {loanMonth with together:=true} (offer 40 2) = .clash ∧
    decidePart .ordinary teeth {offer 50 2 with what:={(offer 50 2).what with object:=.service 12}} = .mustAccept ∧
    decidePart .ordinary {price with provisions:=[⟨.act,7,none,none⟩]} (offer 50 2) = .mustAccept := by decide

theorem interest :
    likelyFair price (offer 50 2) = true ∧
    decidePart .strengthen price (offer 50 2) = .mustAccept ∧
    decidePart .strengthen {price with inconvenience:=true} (offer 50 2) = .mayRefuse ∧
    (actual price ⟨offer 50 2,7,true⟩ ⟨2,1⟩).openAmount = 50 ∧
    (actual price ⟨offer 50 2,7,false⟩ ⟨2,1⟩).openAmount = 100 := by decide

end Dogma.Instalments
