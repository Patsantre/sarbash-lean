import Dogma.WaiverPathsRisk
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace Dogma.Mercy.WaiverPaths.Tests
open Milestones (lift Action Book Confirmation Conditions)
open Notice (Sheet)



def pos (i : Nat) : Moment := ⟨5,i⟩
def cut := pos 4
def debt : Bond := ⟨14,51,28,.agreement,23,44,.doAct,.money 6,90⟩
def pact : Pact := ⟨100,51,14,44,23,true,true,pos 0,30,⟨false,false,true⟩,true⟩
def transfer (n i : Nat) : Item Delivery := ⟨201+i,51,pos i,⟨14,23,44,.money 6,n⟩⟩
def pay (n i : Nat) := lift (transfer n i)
def doc : Confirmation := ⟨300,68,14,100⟩
def cert (i : Nat) (v := Evidence.yes) (x := doc) : Item Action :=
  ⟨400+i,51,pos i,.event x v⟩
def old (k : Nat) (docs : List Confirmation) (xs : Rows) : Book :=
  let t : Milestones.Terms := ⟨debt,pact,k,pos 3,docs⟩
  ⟨t,t,[],xs,.yes⟩

theorem eitherLimit (k : Nat) (docs : List Confirmation)
    (cash : Conditions (old k docs [pay 40 2]) cut (pos 2))
    (paper : Conditions (old k docs [cert 2]) cut (pos 2)) :
    (k=0 ∧ docs=[]) ∧ Milestones.account (old k docs []) cut =
      some (some (pos 0),⟨30,0,60,0⟩) := by
  have empty : docs=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro a m
    obtain ⟨e,mem,_,_,act⟩ := cash.2.2 a m
    have e' : e=pay 40 2 := (List.mem_cons.mp mem).resolve_right (by simp)
    rw [e'] at act
    cases act
  obtain ⟨n,r,u⟩ := paper.2.1
  have eq : 0=n := (received_iff ..).mpr r
  change k≤n at u
  have z : k=0 := by omega
  subst k docs
  exact ⟨⟨rfl,rfl⟩,rfl⟩

theorem possiblePremises :
    Conditions (old 0 [] [pay 40 2]) cut (pos 2) ∧
    Conditions (old 0 [] [cert 2]) cut (pos 2) :=
  ⟨(Milestones.reached_iff _ _ (pay 40 2)).mp rfl,
   (Milestones.reached_iff _ _ (cert 2)).mp rfl⟩

def file (xs : Rows) : File := ⟨old 40 [doc] xs,.either,.either⟩
def joint (xs : Rows) : File := ⟨old 40 [doc] xs,.together,.together⟩
def sheet (xs : Rows) := account (file xs) cut

theorem separated :
    sheet [pay 40 2]=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet [cert 2]=some (some (pos 2),⟨30,0,60,0⟩) ∧
    sheet []=some (none,⟨0,0,90,0⟩) ∧
    release (file [cert 2]) cut=some (pos 2,30) ∧
    release (file [pay 40 2]) cut=some (pos 2,30) ∧
    release (file []) cut=none := by
  repeat' first | apply And.intro | rfl

def cashFirst := [pay 40 1,cert 2]
def actFirst := [cert 1,pay 40 2]
def tie := [pay 40 2,cert 2]

theorem orders :
    account (file cashFirst) (pos 1)=some (some (pos 1),⟨30,40,20,0⟩) ∧
    account (file actFirst) (pos 1)=some (some (pos 1),⟨30,0,60,0⟩) ∧
    sheet cashFirst=some (some (pos 1),⟨30,40,20,0⟩) ∧
    sheet actFirst=some (some (pos 1),⟨30,40,20,0⟩) ∧
    grounds (file cashFirst) (pos 1)=(true,false) ∧
    grounds (file actFirst) (pos 1)=(false,true) ∧
    account (file tie) (pos 1)=some (none,⟨0,0,90,0⟩) ∧
    account (file tie) (pos 2)=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet tie=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet [cert 2,pay 40 2]=sheet tie ∧
    grounds (file tie) (pos 2)=(true,true) ∧
    release (file tie) cut=some (pos 2,30) ∧
    Milestones.account (old 40 [doc] tie) cut=none := by
  repeat' first | apply And.intro | rfl



theorem changedAct :
    Milestones.account (old 40 [doc] [pay 40 2,cert 3]) cut =
      some (some (pos 3),⟨30,40,20,0⟩) ∧
    Milestones.account (old 40 [doc] [pay 40 2,cert 4]) cut =
      some (none,⟨0,40,50,0⟩) ∧
    account (joint [pay 40 2,cert 4]) cut=some (none,⟨0,40,50,0⟩) ∧
    sheet [pay 40 2,cert 3]=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet [pay 40 2,cert 4]=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet [pay 39 2,cert 3]=some (some (pos 3),⟨30,39,21,0⟩) ∧
    sheet [pay 39 2,cert 4]=some (none,⟨0,39,51,0⟩) := by
  repeat' first | apply And.intro | rfl



def splitPay := [pay 12 1,cert 2,pay 28 3,pay 21 4]

theorem timed :
    account (file splitPay) (pos 1)=some (none,⟨0,12,78,0⟩) ∧
    account (file splitPay) (pos 2)=some (some (pos 2),⟨30,12,48,0⟩) ∧
    account (file splitPay) (pos 3)=some (some (pos 2),⟨30,40,20,0⟩) ∧
    sheet splitPay=some (some (pos 2),⟨30,60,0,1⟩) ∧
    sheet [pay 12 1,pay 28 3,pay 21 4]=some (some (pos 3),⟨30,60,0,1⟩) ∧
    sheet [pay 12 1,pay 28 4]=some (none,⟨0,40,50,0⟩) ∧
    sheet [pay 39 2]=some (none,⟨0,39,51,0⟩) ∧
    sheet [pay 40 1,cert 2,cert 3,pay 40 4]=some (some (pos 1),⟨30,60,0,20⟩) ∧
    sheet [cert 1,cert 2]=some (some (pos 1),⟨30,0,60,0⟩) ∧
    sheet [cert 1,cert 2 .no]=some (some (pos 1),⟨30,0,60,0⟩) := by
  repeat' first | apply And.intro | rfl


theorem cap :
    sheet [pay 61 1,cert 2]=some (some (pos 1),⟨29,61,0,0⟩) ∧
    sheet [cert 1,pay 61 2]=some (some (pos 1),⟨30,60,0,1⟩) ∧
    sheet [cert 2,pay 61 2]=some (some (pos 2),⟨29,61,0,0⟩) ∧
    sheet [pay 61 2,cert 2]=sheet [cert 2,pay 61 2] ∧
    sheet [pay 90 2,cert 3]=some (some (pos 2),⟨0,90,0,0⟩) ∧
    release (file [pay 90 2,cert 3]) cut=none ∧
    release (file [pay 89 2,cert 3]) cut=some (pos 2,1) := by
  repeat' first | apply And.intro | rfl

def harm : Interest := ⟨44,85,100,true,true⟩
def change (b : Bond) (p : Pact) (xs : Rows) : File :=
  let t := { (file xs).proposed with original:=b, agreement:=p }
  {file xs with proposed:=t,accepted:=t}

theorem limits :
    account {file tie with acceptedLink:=.together} cut=some (none,⟨0,40,50,0⟩) ∧
    account {file tie with accepted:={(file tie).accepted with threshold:=41}} cut=
      some (none,⟨0,40,50,0⟩) ∧
    account {file tie with accepted:={(file tie).accepted with extra:=[{doc with issuer:=67}]}} cut=
      some (none,⟨0,40,50,0⟩) ∧
    account {file tie with rights:=[harm]} cut=some (none,⟨0,40,50,0⟩) ∧
    account (change debt {pact with debtorYes:=false} tie) cut=some (none,⟨0,40,50,0⟩) ∧
    sheet [cert 2 .yes {doc with issuer:=67}]=some (none,⟨0,0,90,0⟩) ∧
    sheet [cert 2 .no]=some (none,⟨0,0,90,0⟩) ∧
    sheet [cert 2 .yes {doc with pact:=101}]=none ∧
    sheet [cert 2 .unknown]=none ∧
    sheet [pay 40 1,cert 3 .conflict]=none ∧
    account {file [] with complete:=.unknown} cut=none ∧
    sheet [pay 40 2,pay 40 2]=none ∧
    sheet [pay 40 2,{cert 2 with uid:=203}]=none ∧
    sheet [pay 40 0]=none ∧ sheet [cert 2,pay 40 1]=none ∧
    sheet [lift {transfer 40 2 with what:=⟨14,23,45,.money 6,40⟩}]=none := by
  repeat' first | apply And.intro | rfl

def hundred := change {debt with units:=100} {pact with remission:=20}

theorem reading :
    account (hundred []) cut=some (none,⟨0,0,100,0⟩) ∧
    account (hundred cashFirst) (pos 1)=some (some (pos 1),⟨20,40,40,0⟩) ∧
    account (hundred cashFirst) cut=some (some (pos 1),⟨20,40,40,0⟩) ∧
    account (hundred actFirst) (pos 1)=some (some (pos 1),⟨20,0,80,0⟩) ∧
    account (hundred actFirst) cut=some (some (pos 1),⟨20,40,40,0⟩) ∧
    account (hundred tie) cut=some (some (pos 2),⟨20,40,40,0⟩) := by
  repeat' first | apply And.intro | rfl




def plan : Outlook :=
  ⟨file [],pos 0,cut,[cashFirst,actFirst,tie],[[transfer 39 2],[transfer 90 4]]⟩
def alsoAct := {plan with underPact:=plan.underPact ++ [[cert 2]]}
def ahead := {plan with file:=file actFirst,now:=pos 1,underPact:=[[pay 40 2]]}
def alternative := {ahead with underPact:=[[],[pay 40 2]]}

theorem atBand {o a b} (h : band o=some (a,b)) (k : Nat) :
    benefit o k=some true ↔ a<k ∧ k≤b := by
  rw [threshold,h]
  constructor
  · rintro ⟨l,u,e,p⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
    exact p
  exact fun p => ⟨_,_,rfl,p⟩

theorem frontier (k : Nat) : benefit plan k=some true ↔ k=40 := by
  rw [atBand (o:=plan) (a:=39) (b:=40) rfl]
  omega

theorem strict (k : Nat) :
    benefit {plan with withoutPact:=[[]]} (k+1)=some true ↔ k<40 := by
  rw [atBand (o:={plan with withoutPact:=[[]]}) (a:=0) (b:=40) rfl]
  omega

theorem noGuarantee (k : Nat) : benefit alsoAct k≠some true := by
  apply no_cash (xs:=[cert 2]) (z:=⟨30,0,60,0⟩) (by decide) _ rfl
  exact (ledger_iff ..).mp ⟨some (pos 2),rfl⟩

theorem stress :
    paid plan.file plan.now=0 ∧ release plan.file plan.now=none ∧
    band plan=some (39,40) ∧ benefit plan 39=some false ∧
    benefit plan 40=some true ∧ benefit plan 41=some false ∧
    benefit {plan with withoutPact:=[[transfer 40 2],[transfer 90 4]]} 40=some false ∧
    benefit alsoAct 40=some false ∧ band alsoAct=some (39,0) ∧
    release ahead.file ahead.now=some (pos 1,30) ∧ paid ahead.file ahead.now=0 ∧
    benefit ahead 40=some true ∧ benefit alternative 40=some false ∧
    benefit {ahead with file:=file [cert 1]} 40=benefit ahead 40 ∧
    benefit {plan with underPact:=[]} 40=none ∧
    benefit {plan with withoutPact:=[]} 40=none ∧
    benefit {plan with withoutPact:=[[transfer 39 5]]} 40=none ∧
    benefit {plan with underPact:=[[pay 40 0]]} 40=none ∧
    benefit {plan with file:=file cashFirst,now:=pos 1} 40=none ∧
    band {plan with underPact:=[[cert 1,pay 90 2]]}=some (39,60) := by
  repeat' first | apply And.intro | rfl

def will (g e : Bool) := {pact with purpose:=⟨g,e,true⟩}

theorem motive (g e : Bool) :
    let p := will g e
    account (change debt p tie) cut=some (some (pos 2),⟨30,40,20,0⟩) ∧
    benefit {plan with file:=change debt p []} 40=some true ∧
    gift p.purpose p.debtorYes=g ∧ p.purpose.expectsBenefit=e := by
  cases g <;> cases e <;> exact ⟨rfl,rfl,rfl,rfl⟩


theorem noGiftRule : ¬∃ rule : Option (Option Moment × Sheet) → Bool,
    ∀ g, rule (account (change debt (will g false) tie) cut)=
      gift (will g false).purpose (will g false).debtorYes := by
  rintro ⟨rule,r⟩
  have left := r false
  have right := r true
  rw [(motive false false).1] at left
  rw [(motive true false).1] at right
  have absurd : false=true := left.symm.trans right
  contradiction



def penalty := {debt with key:=15,source:=29,basis:=.accessory,units:=10}
def clause : Clause :=
  ⟨{pact with key:=15,remission:=10,purpose:=⟨false,true,true⟩},debt,penalty,⟨4,9⟩,pos 3⟩
def beforePayment (n : Nat) : Forecast.Situation :=
  ⟨clause,6,pos 1,[],[],[[transfer n 1]],0⟩

theorem changedWait :
    Forecast.danger (beforePayment 89)=true ∧
    Forecast.danger (beforePayment 90)=false ∧
    Forecast.result (beforePayment 89)=none ∧ Forecast.result (beforePayment 90)=none ∧
    Forecast.result {beforePayment 89 with received:=[transfer 90 1]}=
      some (pos 1,10,true,true) ∧
    Forecast.result {beforePayment 90 with received:=[transfer 90 1]}=
      some (pos 1,10,false,true) := by
  repeat' first | apply And.intro | rfl


theorem witnesses :
    Usable (file tie) cut ∧ FirstAt (file tie) cut (pos 2) ∧
    Usable (joint cashFirst) cut ∧ Milestones.Valid (joint cashFirst).toBook cut ∧
    Comparable plan ∧ Safer plan 40 := by
  have g := (granted_iff (file tie) cut (pos 2) ⟨30,40,20,0⟩).mp rfl
  have a := (benefit_iff plan 40 true).mp rfl
  exact ⟨g.1,g.2.1,(check_iff ..).mp rfl,(Milestones.valid_iff ..).mp rfl,a.1,a.2.mp rfl⟩

theorem joined :
    account (joint cashFirst) cut=Milestones.account (old 40 [doc] cashFirst) cut ∧
    account (joint cashFirst) cut=some (some (pos 2),⟨30,40,20,0⟩) ∧
    account (joint [pay 40 2]) cut=some (none,⟨0,40,50,0⟩) ∧
    account (joint [cert 2]) cut=some (none,⟨0,0,90,0⟩) :=
  ⟨legacy witnesses.2.2.1 witnesses.2.2.2.1 rfl rfl,rfl,rfl,rfl⟩

end Dogma.Mercy.WaiverPaths.Tests
