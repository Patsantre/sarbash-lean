import Dogma.OrderMissed
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Redress.Actors.Work.Missed

theorem two (x v full e a f distinct b c)
    (h : pair x v full e a f distinct=some (b,c)) :
    b.key≠c.key ∧ b.source=x.frame.principal.key ∧ c.source=x.frame.principal.key ∧
    b.creditor=c.creditor ∧ b.debtor=a.party ∧ c.debtor=f.party ∧
    a.file.act≠f.file.act ∧ b.units=a.loss.units ∧ c.units=f.loss.units := by
  obtain ⟨_,d,_,u,w⟩ := (both ..).mp h
  obtain ⟨_,_,_,_,_,j,m,k,r,_⟩ := trace _ _ _ _ _ u
  obtain ⟨f1,_,_,a1,z,z1,z2,_⟩ := dossier _ _ _ _ _ _ w
  obtain ⟨_,_,_,_,s,_,q⟩ := (review_iff ..).mp u
  obtain ⟨t,_,_,g⟩ := (recover_iff ..).mp w
  have i := ((supported ..).mp q).2.2.2.2.2.2.2
  have o := ((supported ..).mp g).2.2.2.2.2.2.2
  have l := (belongs _ _ _ _ _ _ q).2.2.2.2.1
  exact ⟨by rw [← i.2,← o.2];exact d,l,z2,k.trans z.symm,m,a1,by rw [j,f1];simp,r,z1⟩

namespace Tests
open Dated (appointment proof delivered harm subject)
open Fault.Trials (day)
def late : Job := ⟨delivered.frame,[],true,true,delivered.deadline,day 11,.no⟩
def ref := fact late false
def first (p := 10) : Plea :=
  ⟨proof ref subject p,{harm ref with id:=41,atTime:=day 10},p⟩
def second (p := 10) : Plea :=
  ⟨proof ref (.quality .context) p,{harm ref with id:=42,units:=15},p⟩
def asked (x := late) (p := 10) (e := appointment) (full := true) :=
  (review x full e (first p)).map Bond.units
def list (x := late) (v := Defects.Reading.context) (a := first 10) (f := second 10)
    (fresh := Evidence.yes) :=
  (pair x v true appointment a f fresh).map fun k =>
    (k.1.debtor,k.1.units,k.2.debtor,k.2.units)
def offerAt (t : Moment) :=
  {late with frame:={late.frame with proposal:={late.frame.proposal with time:=t}}}

theorem deadline :
    Defects.arrived ref=true ∧ Defects.absence ref=none ∧ onTime late=false ∧
    asked late=some 40 ∧ asked {late with delivered:=false}=some 40 ∧
    asked (offerAt ⟨8,9⟩)=none ∧ asked (offerAt ⟨8,10⟩)=some 40 ∧
    asked {late with frame:=(Defects.notPerformed 9 11).frame}=none ∧
    asked late 10 {appointment with performer:=31}=none ∧
    asked late 10 {appointment with order:=8}=none ∧
    asked late 10 {appointment with caused:=.unknown}=none ∧
    asked late 10 appointment false=none ∧
    asked {late with law:=.unknown}=none ∧ asked {late with law:=.conflict} 30=none ∧
    asked {late with law:=.yes}=none ∧ asked {late with law:=.yes} 30=some 40 := by
  repeat' first | apply And.intro | rfl

def rename := {second 10 with loss:={(second 10).loss with id:=41}}
def same := {first 10 with loss:=(second 10).loss}
theorem ledger :
    list late=some (10,40,10,15) ∧
    list late .literal (first 10) (second 30)=some (10,40,30,15) ∧
    list late .literal=none ∧
    list {late with law:=.yes} .context (first 30) (second 30)=some (30,40,30,15) ∧
    list {late with law:=.yes} .context (first 10) (second 30)=none ∧
    list {late with law:=.unknown} .literal (first 10) (second 30)=none ∧
    list late .context (first 10) (second 10) .unknown=none ∧
    list late .context (first 10) (second 10) .no=none ∧
    list late .context (first 10) rename=none ∧
    (review late true appointment same).isSome=true ∧
    (recover late .context (second 10).file (second 10).loss 10).isSome=true ∧
    list late .context same (second 10)=none ∧
    list late .context {first 10 with file:=(second 10).file}=none := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Redress.Actors.Work.Missed
