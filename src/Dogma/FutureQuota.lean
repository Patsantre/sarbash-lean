import Dogma.FutureCurrent
import Dogma.CessionPresence
set_option autoImplicit false
namespace Dogma.Cession.Prospect.Live




def convey (a : Agreement) (x : Sale) (p : Moment) (n : Nat) : Event :=
  ⟨move a x p,.agreement ⟨a.seller,a.buyer,true,true,n⟩,some p⟩

def quota (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) (ps : Payments) (n : Nat) : Option Outcome := do
  let w ← current a d xs x v cut seen ok c
  let z ← assess a x w.acquired.date seen ps
  let part ← change (remaining x z).right (convey a x w.acquired.date n) cut ok
  some {w with part:=part}

theorem quota_iff (a d xs x v cut seen ok c ps n u) :
    quota a d xs x v cut seen ok c ps n=some u ↔
    ∃ w z, current a d xs x v cut seen ok c=some w ∧
      assess a x w.acquired.date seen ps=some z ∧
      Change (remaining x z).right (convey a x w.acquired.date n) cut ok u.part ∧
      u.atStart=w.atStart ∧ u.acquired=w.acquired := by
  simp only [quota,bind,Option.bind_eq_some,←change_iff,Option.some.injEq]
  constructor
  · rintro ⟨w,k,z,q,b,e,rfl⟩
    exact ⟨w,z,k,q,e,rfl,rfl⟩
  rintro ⟨w,z,k,q,b,s,t⟩
  exact ⟨w,k,z,q,u.part,b,by cases u;simp_all⟩

theorem settled (a d xs x v cut seen ok c ps n u)
    (h : quota a d xs x v cut seen ok c ps n=some u) :
    ∃ z, assess a x u.acquired.date seen ps=some z ∧
      u.part.acquired.b={x.right.b with creditor:=a.buyer,units:=min z.openAmount n} ∧
      u.part.prior.b={x.right.b with units:=z.openAmount-min z.openAmount n} ∧
      0<u.part.acquired.b.units ∧
      z.credited+u.part.prior.b.units+u.part.acquired.b.units=x.right.b.units ∧
      u.part.acquired.terms=x.right.terms ∧ u.part.atDate=u.acquired.date ∧
      u.atStart=⟨a.seller,x.born⟩ ∧ u.acquired.party=a.buyer := by
  obtain ⟨w,z,f,q,⟨_,_,_,_,_,_,p,_,y⟩,s,t⟩ := (quota_iff ..).mp h
  obtain ⟨_,_,_,k⟩ := (current_iff ..).mp f
  obtain ⟨_,_,_,_,_,_,_,b,e⟩ := (snapshot_iff ..).mp k
  obtain ⟨_,_,_,eq,_⟩ := (checked ..).mp q
  refine ⟨z,by rw [t];exact q,?_⟩
  rw [← (split_iff ..).mpr y,s,b,t]
  change 0 < min z.openAmount n at p
  have go : z.credited+(z.openAmount-min z.openAmount n)+min z.openAmount n=x.right.b.units := by omega
  exact ⟨rfl,rfl,p,go,rfl,rfl,rfl,by rw [e]⟩
end Dogma.Cession.Prospect.Live
