import Dogma.Mercy
import Dogma.First
set_option autoImplicit false
namespace Dogma.Mercy




def subsequent (p : Pact) (xs : List (Item Delivery)) :=
  xs.filter (fun x => p.signed.earlier x.time)

def qualifies (p : Pact) (b : Bond) (endAt cut : Moment) (xs : List (Item Delivery))
    (x : Item Delivery) :=
  b.direct x && p.signed.earlier x.time && x.time.through endAt && x.time.through cut &&
    decide (0<b.units) && (balance b x.time (subsequent p xs)).openAmount==0

def Complete (p : Pact) (b : Bond) (endAt cut : Moment) (xs : List (Item Delivery))
    (x : Item Delivery) :=
  Qualifies b x ∧ p.signed.earlier x.time=true ∧ x.time.through endAt=true ∧
    x.time.through cut=true ∧ 0<b.units ∧
    ∃ n, Received b x.time (subsequent p xs) n ∧ b.units≤n

theorem complete (p b d c xs x) :
    qualifies p b d c xs x=true ↔ Complete p b d c xs x := by
  have a : (∃ n,Received b x.time (subsequent p xs) n ∧ b.units≤n) ↔
      b.units≤volume b x.time (subsequent p xs) := by
    simp only [←received_iff]
    constructor
    · rintro ⟨_,rfl,h⟩;exact h
    · intro h;exact ⟨_,rfl,h⟩
  simp only [qualifies,Complete,Bool.and_eq_true,direct_iff,a,balance,beq_iff_eq,
    exhausted_iff,decide_eq_true_eq,and_assoc]



def releasable (p : Pact) (f : Bond) (xs : List (Item Delivery)) (t : Moment) :=
  min (balance f t (subsequent p xs)).openAmount p.remission

def firstPayment (v : Reading) (p : Pact) (fine principal : Bond)
    (d c : Moment) (others : List Interest) (xs : List (Item Delivery)) :=
  if fine.deal=principal.deal ∧ fine.key≠principal.key ∧
     fine.debtor=principal.debtor ∧ fine.creditor=principal.creditor ∧
     xs.all (fun x => x.uid != p.id) ∧ 0<amount v p fine c others
  then (Trace.initial (qualifies p principal d c xs) xs).map (fun z =>
          (z.time,releasable p fine xs z.time))
  else none

def AtPayment (v : Reading) (p : Pact) (f b : Bond) (d c : Moment) (rights : List Interest)
    (xs : List (Item Delivery)) (t : Moment) (n : Nat) :=
    (f.deal=b.deal ∧ f.key≠b.key ∧ f.debtor=b.debtor ∧ f.creditor=b.creditor ∧
      (∀ x ∈ xs,x.uid≠p.id) ∧ 0<amount v p f c rights) ∧
    ∃ z ∈ xs, Trace.Admissible xs ∧ Complete p b d c xs z ∧
      (∀ y ∈ xs, Complete p b d c xs y → z.time.through y.time=true) ∧
      z.time=t ∧ releasable p f xs t=n

theorem firstPayment_iff (v p f b d c rights xs t n) :
    firstPayment v p f b d c rights xs=some (t,n) ↔ AtPayment v p f b d c rights xs t n := by
  unfold firstPayment AtPayment
  simp only [List.all_eq_true,bne_iff_ne]
  split
  · rename_i h
    rw [and_iff_right h]
    simp only [Option.map_eq_some',Trace.initial_iff,Trace.First,complete,Prod.mk.injEq]
    constructor
    · rintro ⟨z,⟨j,k,w,y⟩,rfl,u⟩;exact ⟨z,k,j,w,y,rfl,u⟩
    · rintro ⟨z,k,j,w,y,rfl,u⟩;exact ⟨z,⟨j,k,w,y⟩,rfl,u⟩
  · rename_i h;exact ⟨(fun e => by cases e),fun e => False.elim (h e.1)⟩

structure Clause where
  pact : Pact
  principal : Bond
  penalty : Bond
  due : Moment
  last : Moment
  deriving Repr, DecidableEq


def reported (v : Reading) (a : Clause) (fine principal : Bond)
    (c : Moment) (others : List Interest) (xs : List (Item Delivery)) :=
  if a.principal=principal ∧ a.penalty=fine ∧ a.due.earlier a.pact.signed=true ∧
     a.pact.signed.earlier a.last=true then
    firstPayment v a.pact fine principal a.last c others xs
  else none

theorem reported_iff (v a f b c rights xs t n) :
    reported v a f b c rights xs=some (t,n) ↔
    a.principal=b ∧ a.penalty=f ∧ a.due.earlier a.pact.signed=true ∧ a.pact.signed.earlier a.last=true ∧
    AtPayment v a.pact f b a.last c rights xs t n := by
  rw [← firstPayment_iff]
  unfold reported
  split
  · rename_i h
    exact ⟨fun k => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2,k⟩,fun k => k.2.2.2.2⟩
  · rename_i h
    exact iff_of_false (by intro k;cases k) (fun k => h ⟨k.1,k.2.1,k.2.2.1,k.2.2.2.1⟩)

def conditioned (v a fine principal c others xs) :=
  (reported v a fine principal c others xs).filter (fun k => 0<k.2)

theorem condition (v a f b c rights xs t n) :
    conditioned v a f b c rights xs=some (t,n) ↔
    0<n ∧ a.principal=b ∧ a.penalty=f ∧ a.due.earlier a.pact.signed=true ∧
    a.pact.signed.earlier a.last=true ∧ AtPayment v a.pact f b a.last c rights xs t n := by
  rw [←reported_iff]
  unfold conditioned
  cases reported v a f b c rights xs with
  | none => simp [Option.filter]
  | some z =>
    rcases z with ⟨u,m⟩
    by_cases h : 0<m <;> simp [Option.filter,h]
    · exact fun _ e => e ▸ h
    · intro j _ k; omega

theorem notAnother (v a f b c rights xs) (ne : a.principal.key≠b.key) :
    conditioned v a f b c rights xs=none := by
  have x : a.principal≠b := fun h => ne (congrArg Bond.key h)
  simp [conditioned,reported,x,Option.filter]

namespace Trials
def loan := (Cession.Trials.claim 100).b
def fine : Bond := {loan with key:=8,units:=12}
def wantsCash : Will := ⟨false,true,false⟩
def offer : Pact := ⟨1,17,8,3,2,true,true,⟨1,0⟩,12,wantsCash,true⟩
def family : Pact := {offer with key:=7,remission:=100,purpose:=⟨true,false,true⟩}
def court : Pact := {offer with key:=7,remission:=100,debtorYes:=false}
def cut : Moment := ⟨2,2⟩
def outsider : Interest := ⟨3,9,1,true,true⟩
def pay (n t : Nat) : Item Delivery := ⟨t+10,17,⟨1,t⟩,⟨7,2,3,.money 1,n⟩⟩
def immediate : Clause := ⟨offer,loan,fine,⟨0,2⟩,⟨1,3⟩⟩
def cash (xs : List (Item Delivery)) (rights : List Interest := []) (v := Reading.contract) :=
  conditioned v immediate fine loan cut rights xs

theorem distinct :
    amount .contract family loan cut []=100 ∧ gift family.purpose family.debtorYes=true ∧
    amount .contract {family with purpose:=⟨true,false,false⟩} loan cut []=0 ∧
    amount .contract court loan cut []=0 ∧ amount .creditorAlone court loan cut []=100 ∧
    both family {offer with key:=11,byCreditor:=2,toDebtor:=3,remission:=1} loan
      {loan with key:=11,creditor:=2,debtor:=3,object:=.work 9,units:=1} cut []=some (0,0) := by
  repeat' first | apply And.intro | rfl

def other := {loan with key:=9}
def elsewhere (n u : Nat) : Item Delivery :=
  ⟨u+10,17,⟨1,u⟩,⟨9,2,3,.money 1,n⟩⟩

theorem identity :
    conditioned .contract immediate fine other cut [] [elsewhere 100 1]=none ∧
    conditioned .contract {immediate with principal:=other} fine other cut [] [elsewhere 100 1]=
      some (⟨1,1⟩,12) ∧
    cash [pay 70 1,elsewhere 30 3]=none ∧
    conditioned .contract {immediate with due:=⟨1,0⟩} fine loan cut [] [pay 100 1]=none ∧
    conditioned .contract immediate fine {loan with units:=70} cut [] [pay 70 1]=none := by
  repeat' first | apply And.intro | rfl

theorem condition3727 :
    cash [pay 70 1,pay 30 3]=some (⟨1,3⟩,12) ∧
    cash [pay 100 1,pay 1 3]=some (⟨1,1⟩,12) ∧
    cash [pay 70 1,pay 29 3]=none ∧ cash [pay 70 1,pay 30 4]=none ∧
    cash [pay 70 1,pay 70 1]=none ∧ cash [pay 100 0]=none ∧
    cash [{pay 100 1 with what:={ (pay 100 1).what with recipient:=6}}]=none ∧
    cash [pay 100 1] [outsider]=none ∧ cash [pay 100 1] [outsider] .ignoreOthers=some (⟨1,1⟩,12) ∧
    cash [pay 100 1] [{outsider with owner:=2}]=some (⟨1,1⟩,12) ∧
    cash [pay 100 1] [{outsider with decision:=2}]=some (⟨1,1⟩,12) := by
  repeat' first | apply And.intro | rfl
end Trials
end Dogma.Mercy
