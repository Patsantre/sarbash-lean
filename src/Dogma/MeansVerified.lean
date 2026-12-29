import Dogma.MeansComparison
set_option autoImplicit false
set_option maxHeartbeats 5600000
namespace Dogma.Secondary.Means.Instant
open Offset




def certificate (v : View) (a : Docket) (t : Moment) (c : Choice) :=
  if decide (c ∈ choices a) && c.path.owns && (hear a t).isSome then do
    let s ← Quota.account v.quota v.law a t c.path
    let z ← concise a.bank t c.path.owns c.accessNow
    some (z,min (Register.room s a.facts.principal) (availableAt a.relation z t))
  else none

theorem issue_iff (v a t c z x) :
    certificate v a t c=some (z,x) ↔
    Known a c ∧ c.path.owns=true ∧ ∃ n s,
    HearingAt a t n ∧ Quota.account v.quota v.law a t c.path=some s ∧
    concise a.bank t c.path.owns c.accessNow=some z ∧
    min (Register.room s a.facts.principal) (availableAt a.relation z t)=x := by
  have yes (q : Bool) (m : Option (Account × Nat)) :
      (if q then m else none)=some (z,x) ↔ q=true ∧ m=some (z,x) := by cases q <;> simp
  simp [certificate,yes,choices_iff,Option.isSome_iff_exists,hear_iff,bind,Option.bind_eq_some,and_assoc]
  intro _ _ _ _
  constructor
  · rintro ⟨s,g,y,e,rfl,h⟩; exact ⟨s,g,e,h⟩
  rintro ⟨s,g,e,h⟩; exact ⟨s,g,_,e,rfl,h⟩

theorem consistentDebit (v : View) (a t) (c : Choice) (n s)
    (m : HearingAt a t n) (_ok : Quota.account v.quota v.law a t c.path=some s) :
    (concise a.bank t c.path.owns c.accessNow).map (fun z =>
      min (Register.room s a.facts.principal) (availableAt a.relation z t))=
      some (report v a t n c s).canDebit := by
  obtain ⟨_,_,b,_,_,_,_,_,cash,_⟩ := m
  have h := sameBank a.relation a.bank t c.path.owns c.accessNow
    (Register.room s a.facts.principal) cash
  rw [←b] at h
  exact h

theorem available_iff (v a t rows) (ok : consult v a t=some rows) (c n) :
    (∃ z, certificate v a t c=some (z,n)) ↔
      ∃ r, (c,.found r) ∈ rows ∧ r.canDebit=n := by
  constructor
  · rintro ⟨z,h⟩
    obtain ⟨k,y,p,s,m,q,u,e⟩ := (issue_iff ..).mp h
    have same := consistentDebit v a t c p s m q
    simp only [u,Option.map,e] at same
    exact ⟨_,(found_iff _ _ _ _ ok _ _).mpr ⟨k,y,p,s,m,q,rfl⟩,(Option.some.inj same).symm⟩
  rintro ⟨r,g,rfl⟩
  obtain ⟨k,y,p,s,m,q,rfl⟩ := (found_iff _ _ _ _ ok _ _).mp g
  obtain ⟨z,u,e⟩ := Option.map_eq_some'.mp (consistentDebit v a t c p s m q)
  exact ⟨z,(issue_iff ..).mpr ⟨k,y,p,s,m,q,u,e⟩⟩

theorem denied (v a t c z n) (ok : certificate v a t c=some (z,n))
    (h : a.bank.order.permit=.no) : n=0 := by
  obtain ⟨k,_,p,s,m,q,u,e⟩ := (issue_iff ..).mp ok
  have perm := k.2
  have fixed : c.accessNow=false := by simpa [h,Evidence.allows] using perm
  have same := consistentDebit v a t c p s m q
  simp only [u,Option.map,e] at same
  simpa [report,debit,fixed] using Option.some.inj same

namespace Test
open Dogma.Secondary.Trials Dogma.Secondary.Means.Trials
def authorize (x : Evidence) : Docket :=
  {item 100 noOther with bank:={bank 100 with order:={(bank 100).order with permit:=x}}}
def choose (v : Bool) : Choice := ⟨⟨true,false,false,false⟩,v⟩
def debitNow (a : Docket) (v : Bool) :=
  (certificate {} a cut (choose v)).map Prod.snd
def consumed := {authorize .yes with entries:=[paid false 40]}

theorem safe :
    concise (authorize .no).bank cut true true=some (account 100) ∧
    debitNow (authorize .no) true=none ∧ debitNow (authorize .no) false=some 0 ∧
    debitNow (authorize .yes) false=none ∧ debitNow (authorize .yes) true=some 100 ∧
    debitNow (authorize .unknown) false=some 0 ∧ debitNow (authorize .unknown) true=some 100 ∧
    debitNow (authorize .conflict) true=none ∧ debitNow (authorize .conflict) false=none ∧
    debitNow (item 100 {noOther with right:=.no}) true=none ∧
    debitNow consumed true=some 60 ∧
    covered (authorize .yes)=[[100,0,100,0,0,0,0,0]] ∧
    covered consumed=[[60,0,60,0,0,0,40,0]] := by
  repeat' first | apply And.intro | rfl
end Test
end Dogma.Secondary.Means.Instant
