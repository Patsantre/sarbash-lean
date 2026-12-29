import Dogma.InternalBalance




set_option autoImplicit false
namespace Dogma.Replacement

structure Attributes where
  due : Moment
  interestTerms : Option Key
  security : Option Key
  deriving DecidableEq, Repr

structure Limits where
  personalBan : Bool := false
  statutoryBan : Bool := false
  conditionsDisplaced : Bool := false
  monetaryPartBan : Bool := false
  nonCashRestriction : Bool := false
  divisible : Bool := false
  greaterBurden : Bool := false
  lawKeepsSecurity : Bool := false
  agreementKeepsSecurity : Bool := false
  deriving DecidableEq, Repr

def possiblePart (l : Limits) (o : Object) :=
  if Foreign.money o then !l.monetaryPartBan
  else !l.nonCashRestriction && l.divisible && !l.greaterBurden

def Divided (l : Limits) (o : Object) :=
  ((∃ c, o = .money c) ∧ l.monetaryPartBan = false) ∨
  ((¬∃ c, o = .money c) ∧ l.nonCashRestriction = false ∧
    l.divisible = true ∧ l.greaterBurden = false)

theorem part_iff (l : Limits) (o : Object) :
    possiblePart l o = true ↔ Divided l o := by
  simp only [possiblePart,Divided,← Foreign.money_iff]
  cases Foreign.money o <;> simp [and_assoc]

def ordinary (l : Limits) (b : Bond) (n : Nat) :=
  !l.personalBan && !l.statutoryBan && !l.conditionsDisplaced &&
    (n == b.units || possiblePart l b.object)

def Follows (l : Limits) (b : Bond) (n : Nat) :=
  l.personalBan = false ∧ l.statutoryBan = false ∧ l.conditionsDisplaced = false ∧
    (n = b.units ∨ Divided l b.object)

theorem admissible_iff (l : Limits) (b : Bond) (n : Nat) :
    ordinary l b n = true ↔ Follows l b n := by
  simp [ordinary,Follows,part_iff,and_assoc]

def related (l : Limits) (x : Attributes) :=
  if l.lawKeepsSecurity || l.agreementKeepsSecurity then none else x.security

theorem security_iff (l : Limits) (x : Attributes) (k : Key) :
    related l x = some k ↔
    x.security = some k ∧ l.lawKeepsSecurity = false ∧ l.agreementKeepsSecurity = false := by
  cases h : l.lawKeepsSecurity <;> cases g : l.agreementKeepsSecurity <;> simp [related,h,g]

structure Portion where
  predecessor : Person
  remaining : Nat
  acquired : Bond
  terms : Attributes
  deriving DecidableEq, Repr

def moved (f : Facts) (l : Limits) (x : Attributes) (n : Nat) : Portion :=
  ⟨f.bond.creditor,f.bond.units-f.paid,
   {f.bond with creditor:=f.person,units:=n},
   {x with security:=related l x}⟩



def separate (b : Bond) (x : Attributes) :=
  x.interestTerms.all (fun i => b.key != i) &&
  x.security.all (fun s => b.key != s && x.interestTerms != some s)
theorem separate_iff (b x) : separate b x=true ↔
    (∀ i, x.interestTerms=some i → b.key≠i) ∧
    ∀ s, x.security=some s → b.key≠s ∧ x.interestTerms≠some s := by
  cases i : x.interestTerms <;> cases k : x.security <;> simp [separate,i,k,Option.all]

def issue (v : Reading) (f : Facts) (l : Limits) (x : Attributes) :=
  match solution v f with
  | .entitled n => if ordinary l f.bond n = true ∧ x.due = f.t.due ∧ separate f.bond x=true then some (moved f l x n) else none
  | _ => none

def Content (f : Facts) (l : Limits) (x : Attributes) (n : Nat) (p : Portion) :=
  p.predecessor = f.bond.creditor ∧ p.remaining + f.paid = f.bond.units ∧
  p.acquired = {f.bond with creditor:=f.person,units:=n} ∧
  p.terms.due = x.due ∧ p.terms.interestTerms = x.interestTerms ∧
  p.terms.security = related l x

theorem moved_iff (f : Facts) (l : Limits) (x : Attributes) (n : Nat) (p : Portion)
    (h : f.paid ≤ f.bond.units) :
    moved f l x n = p ↔ Content f l x n p := by
  obtain ⟨a,b,c,⟨d,e,s⟩⟩ := p
  have ar : f.bond.units-f.paid = b ↔ b + f.paid = f.bond.units := by omega
  simp only [moved,Content,Portion.mk.injEq,Attributes.mk.injEq,ar,and_assoc]
  exact ⟨fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1.symm,h2,h3.symm,h4.symm,h5.symm,h6.symm⟩,
    fun ⟨h1,h2,h3,h4,h5,h6⟩ => ⟨h1.symm,h2,h3.symm,h4.symm,h5.symm,h6.symm⟩⟩

theorem issue_iff (v : Reading) (f : Facts) (l : Limits) (x : Attributes) (p : Portion) :
    issue v f l x = some p ↔ ∃ n, solution v f = .entitled n ∧
      Follows l f.bond n ∧ x.due=f.t.due ∧ separate f.bond x=true ∧ Content f l x n p := by
  constructor
  · intro h
    cases a : solution v f <;> simp only [issue,a] at h <;> try contradiction
    rename_i n
    split at h
    · next g =>
      exact ⟨n,rfl,(admissible_iff _ _ _).mp g.1,g.2.1,g.2.2,(moved_iff f l x n p (within a).2.2).mp
        (Option.some.inj h)⟩
    · contradiction
  · rintro ⟨n,h,g,d,s,w⟩
    simpa only [issue,h,(admissible_iff _ _ _).mpr g,d,s,true_and,if_true,Option.some.injEq] using
      (moved_iff f l x n p (within h).2.2).mpr w

theorem no_double {v : Reading} {f : Facts} {l : Limits} {x : Attributes} {p : Portion}
    (h : issue v f l x = some p) :
    p.remaining + p.acquired.units ≤ f.bond.units ∧ p.acquired.debtor = f.bond.debtor ∧
    p.acquired.creditor = f.person ∧ p.acquired.key = f.bond.key ∧ p.terms.due = x.due := by
  obtain ⟨n,a,_,_,_,_,sum,ret,due,_⟩ := (issue_iff _ _ _ _ _).mp h
  have b := (within a).2.1
  rw [ret]
  exact ⟨show p.remaining+n ≤ _ by omega,rfl,rfl,rfl,due⟩

def details : Attributes := ⟨⟨8,9⟩,some 55,some 77⟩
def initiativePayment (n : Nat) : Facts :=
  {t:={Foreign.sale 9 with frame:=Actor.forDebtor (.money 1) 30 9 n},received:=true,
   independentInterest:=true}
def paidForSelf (n : Nat) : Facts :=
  {initiativePayment 100 with own:=some ⟨Actor.buyer,n,8⟩}
def commissioned : Facts :=
  {paidForSelf 100 with t:={Foreign.sale 5 with frame:=Actor.bank true},independentInterest:=false}
def generous : Facts :=
  {initiativePayment 100 with gift:=some ⟨30,10,7,true,true⟩,independentInterest:=false}

theorem reasons :
    internalBalance commissioned = some (0,0) ∧
    solution .quotation commissioned = .entitled 100 ∧
    solution .explanation commissioned = .noTransfer ∧
    solution .quotation generous = .entitled 100 ∧
    solution .explanation generous = .noTransfer ∧
    solution .explanation {generous with gift:=none} = .notDetermined ∧
    solution .explanation (initiativePayment 100) = .entitled 100 ∧
    solution .explanation {generous with gift:=some ⟨30,10,7,true,false⟩} = .unreconciled ∧
    solution .quotation {initiativePayment 100 with received:=false} = .noPerformance ∧
    solution .quotation {initiativePayment 100 with own:=some ⟨Actor.buyer,40,7⟩} =
      .unreconciled := by decide

theorem two_remainders :
    solution .quotation (paidForSelf 40) = .entitled 100 ∧
    solution .explanation (paidForSelf 40) = .notDetermined ∧
    solution .splitAmount (paidForSelf 40) = .entitled 60 ∧
    solution .indivisibleAct (paidForSelf 40) = .noTransfer ∧
    internalBalance (paidForSelf 40) = some (0,60) ∧
    (issue .splitAmount (paidForSelf 40) {} details).map (·.remaining) = some 0 ∧
    (issue .explanation (initiativePayment 40) {} details).map (·.remaining) = some 60 ∧
    (issue .explanation (initiativePayment 40) {} details).map (·.acquired.units) = some 40 := by decide

theorem follows :
    (issue .quotation (initiativePayment 40) {} details).map (·.terms.security) = some (some 77) ∧
    (issue .quotation (initiativePayment 40) {agreementKeepsSecurity:=true} details).map
      (·.terms.security) = some none ∧
    issue .quotation (initiativePayment 40) {monetaryPartBan:=true} details = none ∧
    (issue .quotation (initiativePayment 100) {monetaryPartBan:=true} details).isSome = true ∧
    possiblePart {divisible:=true} (.work 12) = true ∧
    possiblePart {divisible:=true,greaterBurden:=true} (.work 12) = false ∧
    possiblePart {} (.work 12) = false := by decide

theorem coexisting (f : Facts) (l : Limits) (x : Attributes) (p : Portion)
    (partialPayment : f.paid < f.bond.units) :
    issue .explanation f l x=some p ↔ Coherent f ∧ Executed f ∧ f.gift=none ∧
      Voluntary f ∧ covered f=0 ∧ Follows l f.bond f.paid ∧ x.due=f.t.due ∧ separate f.bond x=true ∧ Content f l x f.paid p ∧
      p.predecessor≠p.acquired.creditor ∧ 0<p.remaining ∧
      p.remaining+p.acquired.units=f.bond.units := by
  rw [issue_iff]
  constructor
  · rintro ⟨n,h,law,date,s,body⟩
    obtain ⟨co,ex,k⟩ := (primary ..).mp h
    simp [Uncovered] at k
    obtain ⟨⟨gift,_⟩,vol,z,rfl⟩ := k
    refine ⟨co,ex,gift,vol,z,law,date,s,body,?_,?_,?_⟩
    · rw [body.1,body.2.2.1]
      exact ex.1.2.2.symm
    · have := body.2.1
      omega
    · rw [body.2.2.1]
      exact body.2.1
  · rintro ⟨co,ex,gift,vol,z,law,date,s,body,_⟩
    refine ⟨f.paid,(primary ..).mpr ⟨co,ex,Or.inr ⟨⟨gift,?_⟩,vol,Or.inl ⟨z,rfl⟩⟩⟩,law,date,s,body⟩
    have := (paid_bounds f ex).1
    omega

theorem existsShare (f : Facts) (l : Limits) (x : Attributes)
    (part : f.paid < f.bond.units) :
    (∃ p, issue .explanation f l x=some p) ↔ Coherent f ∧ Executed f ∧
      f.gift=none ∧ Voluntary f ∧ covered f=0 ∧ Follows l f.bond f.paid ∧ x.due=f.t.due ∧ separate f.bond x=true := by
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨c,e,g,v,b,z,d,s,_⟩ := (coexisting f l x p part).mp h
    exact ⟨c,e,g,v,b,z,d,s⟩
  · rintro ⟨c,e,g,v,b,z,d,s⟩
    refine ⟨moved f l x f.paid,(issue_iff ..).mpr ⟨f.paid,?_,z,d,s,?_⟩⟩
    · exact (primary ..).mpr ⟨c,e,Or.inr ⟨⟨g,by have := (paid_bounds f e).1; omega⟩,
        v,Or.inl ⟨b,rfl⟩⟩⟩
    · exact (moved_iff f l x f.paid _ (Nat.le_of_lt part)).mp rfl

theorem originalDue (v f l x p) (h : issue v f l x=some p) :
    p.terms.due=f.t.due := by
  obtain ⟨_,_,_,d,_⟩ := (issue_iff ..).mp h
  exact (no_double h).2.2.2.2.trans d

theorem sameCalendar :
    let move := fun d => issue .explanation (initiativePayment 40) {} {details with due:=d}
    move ⟨8,8⟩=none ∧ (move ⟨8,9⟩).map (·.terms.due)=some ⟨8,9⟩ ∧
    move ⟨8,10⟩=none ∧ move ⟨80,9⟩=none := by
  repeat' first | apply And.intro | rfl

theorem threePeople (f : Facts) (v : Reading) (l x p)
    (h : issue v f l x=some p) :
    f.bond.debtor ≠ f.bond.creditor ∧ f.t.frame.proposal.what.giver ≠ f.bond.debtor ∧
      f.t.frame.proposal.what.giver ≠ f.bond.creditor := by
  obtain ⟨n,e,_⟩ := (issue_iff ..).mp h
  obtain ⟨co,ex,_⟩ := (primary ..).mp e
  exact ⟨co.2.2.2.2.1,ex.1.1,ex.1.2.2⟩

def selfCase : Facts :=
  let a := initiativePayment 40
  {a with t:={a.t with frame:={a.t.frame with principal:={a.bond with debtor:=20}}}}

theorem selfPayment :
    solution .explanation selfCase = .unreconciled ∧
    solution .quotation selfCase = .unreconciled ∧
    issue .explanation selfCase {} details = none := by decide

theorem twoCreditors :
    (issue .explanation (initiativePayment 40) {} details).map (fun p =>
      (p.predecessor,p.remaining,p.acquired.creditor,p.acquired.units))=some (20,60,30,40) ∧
    (issue .explanation (initiativePayment 100) {} details).map (·.remaining)=some 0 ∧
    (issue .explanation (initiativePayment 40) {monetaryPartBan:=true} details)=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Replacement
