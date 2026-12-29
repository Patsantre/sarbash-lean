import Dogma.ForfeitSource
set_option autoImplicit false
namespace Dogma.Forfeit.Law.File.Source
open Obligations.Penalty (Selected)



def claims (x : Page) (a : Basis) (l : Option Redress.Loss) :=
  (issue x a,l.bind (Redress.Fault.award .business .text x.incident.file x.asOf))

theorem without (x a l v) : (claims x a l).1=some v ↔ Due x a v := canClaim ..

theorem independent (x a l m) : (claims x a l).1=(claims x a m).1 := rfl

theorem damages (x a l v b) : claims x a (some l)=(some v,some b) ↔
    Due x a v ∧ Redress.Interest x.incident.file.breach x.asOf l ∧
    l.id≠(key x).key ∧ Redress.newDuty x.incident.file.breach l=b := by
  change (issue x a, Redress.Fault.award .business .text x.incident.file x.asOf l) = _ ↔ _
  rw [Prod.mk.injEq,canClaim,Redress.Fault.attach]
  constructor
  · rintro ⟨m,_,q,p,i⟩; exact ⟨m,q,p,i⟩
  · rintro ⟨m,q,p,i⟩
    refine ⟨m,?_,q,p,i⟩
    obtain ⟨_,_,_,_,_,g⟩ := m
    exact g

theorem law (x s) (h : x.papers.law=some s) (d p u) :
    issue {x with papers:={x.papers with draft:=d,proof:=p,law:=some {s with higher:=u}}} .law=
      issue x .law := by simp [issue,ruleAt,h,key,enact]

theorem requires (x v) (h : issue x .agreement=some v) :
    ∃ o, x.papers.draft=some o ∧ o.debtor=⟨(key x).debtor,true⟩ ∧
      o.creditor=⟨(key x).creditor,true⟩ ∧ Writing.samePaper o=true ∧ o.form≠.oral ∧
      x.papers.proof=.established ∧ v=⟨.contract,o.tariff⟩ ∧
      ∃ r ∈ o.subject, r.1=key x ∧ Kind r.2 x.incident.file.breach.kind x.incident.late := by
  obtain ⟨_,obs,r,_⟩ := (canClaim ..).mp h
  obtain ⟨o,d,i,_,p,k,j,⟨s,n,a,w⟩,l,_,z⟩ := (direct ..).mp r
  exact ⟨o,d,k,j,i,l,p,z,s,n,a,(within_iff _ _ _ _ obs).mp w⟩

theorem coveredDebt (x v) (h : issue x .agreement=some v) :
    ∃ o, x.papers.draft=some o ∧ uniform o=true ∧
      ∀ r ∈ o.subject, r.1.deal=(key x).deal → r.1.key=(key x).key → r.1=key x := by
  obtain ⟨_,_,z,_⟩ := (canClaim ..).mp h
  obtain ⟨o,d,_,u,_,_,_,⟨s,n,a,_⟩,_⟩ := (direct ..).mp z
  refine ⟨o,d,u,?_⟩
  intro r m i k
  rw [← a] at i k ⊢
  exact (uniform_iff ..).mp u r m s n i k

theorem statutory (x v) (h : issue x .law=some v) :
    ∃ s, x.papers.law=some s ∧ s.subject=key x ∧ v=⟨.statute,s.minimum⟩ ∧
      Kind s.cause x.incident.file.breach.kind x.incident.late := by
  obtain ⟨_,obs,r,_⟩ := (canClaim ..).mp h
  obtain ⟨s,m,q,t,z⟩ := (minimum ..).mp r
  exact ⟨s,m,q,z,(within_iff _ _ _ _ obs).mp t⟩
end Dogma.Forfeit.Law.File.Source
