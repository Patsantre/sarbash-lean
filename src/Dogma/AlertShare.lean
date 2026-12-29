import Dogma.AlertTransfer
import Dogma.StayHistory
set_option autoImplicit false
namespace Dogma.Personal.Alert.Share
open Transfer Secondary.Warning



def fragment (a : Fund) (n : Nat) :=
  {a.paid.delivery with what:={a.paid.delivery.what with units:=n}}

def assignedTo (claim : Bond) (uid n : Nat) : Secondary.Warning.Answer :=
  ⟨.assigned,claim.creditor,claim.debtor,uid,n,false,0,n⟩

theorem amounts (f a z claim t) (n : Nat)
    (h : result a t=some z) (ok : matchesDebt f a z claim=true) (test : Test)
    (e : Secondary.Warning.Evidence) (nr : e.reduced=false)
    (lo : a.paid.attributed≤n) :
    recover f.p test .usual t (fragment a n) f.letters f.joined e =
     some (some (assignedTo claim a.paid.delivery.uid
       (min n (min f.p.amount f.p.obligation.bound)))) := by
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc,decide_eq_true_eq,linked_iff] at ok
  obtain ⟨debt,person,moment,rfl,pre,_,pos,upto,eff,opened,_,bound,_,bp,uniq⟩ := ok
  obtain ⟨_,_,debtor,creditor,_,date,units,_⟩ := extent _ _ _ h
  obtain ⟨⟨_,selectedA,_,_,_,_,_,matchA,_,_,iss,paid,_,cap,mode,_⟩,_⟩ := (title ..).mp h
  obtain ⟨_,_,deb,cred,diff,diff2,diff3⟩ := matchA
  obtain ⟨_,tm,deal,key,fromA,toA,obj,p0,_⟩ := paid
  have dis : f.p.callId≠a.paid.delivery.uid := by
    cases uniq with
    | add nz _ => intro eq;exact nz (by simp [eq])
  have supp : supported f.p t (fragment a n)=true := by
    rw [paid_iff]
    refine ⟨?_,?_,?_,dis,eff,opened,?_,?_,?_⟩
    · rw [moment,date] at pre; exact tm.symm ▸ pre
    · show a.paid.delivery.time.through t=true
      rwa [tm]
    · rw [←direct_iff]
      simp [Bond.direct,fragment,mode.1,debt,person,key,deal,fromA,toA,cred,obj,iss.2.1,
        Nat.lt_of_lt_of_le p0 lo]
    · rw [debt,cred,deb]; exact Ne.symm diff3
    · rw [debt,person,deb,iss.2.1];exact Ne.symm diff2
    · rw [debt,person,cred,iss.2.1];exact Ne.symm diff
  have amt : spent f.p (fragment a n) e=min n (min f.p.amount f.p.obligation.bound) := by
    unfold spent Secondary.Warning.price
    simp [debt,bound,nr,fragment]
    omega
  have positive : 0 < min n (min f.p.amount f.p.obligation.bound) := by omega
  have legal : Secondary.Warning.titled f.p=true := by
    apply (Secondary.Warning.titled_iff ..).mpr
    rcases bp with u|u
    · exact Or.inr u.1
    · left;rw [u.1];simp [Secondary.named]
  have routeA : route f.p.obligation.basis .usual=some (some .assigned) := by
    rcases bp with u|u <;> rw [u.1] <;> rfl
  have dist : EventKeys.distinct (ids f.p (fragment a n) f.letters f.joined)=true :=
    (EventKeys.distinct_iff ..).mpr uniq
  have d : f.p.obligation.debt.debtor=z.successor.debtor := by
    rw [debt,debtor]; exact ((selected ..).mp selectedA).1
  simp [recover,dist,legal,supp,amt,positive,routeA,compute,canObject,person,d,creditor,bind,
    Option.bind,assignedTo]
  <;> rfl

theorem exactPart (f a z claim t)
    (h : result a t=some z) (ok : matchesDebt f a z claim=true) (test : Test)
    (e : Secondary.Warning.Evidence) (nr : e.reduced=false) :
    recover f.p test .usual t (fragment a a.paid.attributed) f.letters f.joined e =
      some (some (assignedTo claim a.paid.delivery.uid claim.units)) := by
  rw [amounts _ _ _ _ _ _ h ok test e nr (Nat.le_refl _)]
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc,decide_eq_true_eq,linked_iff] at ok
  obtain ⟨_,_,_,rfl,_,_,_,upto,_,_,_,bound,_⟩ := ok
  obtain ⟨_,_,_,_,_,_,units,eq,_⟩ := extent _ _ _ h
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,_,_,cap,_⟩,_⟩ := (title ..).mp h
  have m : min a.paid.attributed (min f.p.amount f.p.obligation.bound) = z.successor.units := by omega
  rw [m]

theorem whole_iff (f a z claim t)
    (h : result a t=some z) (ok : matchesDebt f a z claim=true) (test : Test)
    (e : Secondary.Warning.Evidence) (nr : e.reduced=false) :
    (recover f.p test .usual t a.paid.delivery f.letters f.joined e =
      some (some (assignedTo claim a.paid.delivery.uid claim.units))) ↔
      a.paid.attributed=min a.paid.delivery.what.units (min f.p.amount f.p.obligation.bound) := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,paid,_⟩,_⟩ := (title ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,n⟩ := paid
  have fed := amounts _ _ _ _ _ _ h ok test e nr n
  change recover f.p test .usual t a.paid.delivery f.letters f.joined e = _ at fed
  rw [fed]
  obtain ⟨_,_,_,_,_,_,units,_⟩ := extent _ _ _ h
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  simp [assignedTo,ok.2.2.2.1,units,eq_comm]

theorem fromOpposition (v w r f d a b p law rules claim t x)
    (ok : oppose v w r f d a b p law rules claim t=some x) (test : Test)
    (e : Secondary.Warning.Evidence) (nr : e.reduced=false) :
    let k := atPayment f
    recover k.p test .usual t (fragment a a.paid.attributed) k.letters k.joined e =
      some (some (assignedTo claim a.paid.delivery.uid claim.units)) := by
  obtain ⟨_,_,_,⟨z,h,good⟩,_⟩ := (oppose_iff ..).mp ok
  exact exactPart _ _ z _ _ h good test e nr

open Against
def over := {credit 100 with paid:={(credit 100).paid with attributed:=40}}
def checked (pay : Item Delivery) :=
  (recover book.p .both .usual ⟨3,1⟩ pay book.letters book.joined ⟨false,100,false,false⟩).join.map
    (fun z => (z.route,z.gross,z.basis))

theorem hundred :
    opposeClaim book over=some true ∧
    checked over.paid.delivery=some (.assigned,100,over.paid.delivery.uid) ∧
    checked (fragment over over.paid.attributed)=some (.assigned,40,over.paid.delivery.uid) ∧
    checked (credit 40).paid.delivery=some (.assigned,40,over.paid.delivery.uid) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Alert.Share

namespace Dogma.Personal.Stop.Dated
def passive18 :=
  let q := record 30 none none at10
  {q with passive:={q.passive with b:={q.passive.b with deal:=18}}}

theorem otherDeal :
    result passive18=some (0,100,30,30) ∧
    result {passive18 with notice:={passive18.notice with deal:=18}}=some (30,70,0,0) ∧
    result {passive18 with notice:=(record 30 none none at10 .debtor).notice}=some (30,70,0,0) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Stop.Dated
