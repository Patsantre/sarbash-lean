import Dogma.TransferComparison
import Dogma.CessionTrials
set_option autoImplicit false
namespace Dogma.Personal.Transfer
open Comparison



def entry (f : Fund) : Cession.Event := ⟨f.move,.expense (.surety f.secured f.i.surety) f.paid,some f.move.date⟩

def permitted (f : Fund) :=
  Founded f.i ∧ f.i.selects f.primary.b.key f.primary.b.debtor f.primary.b.creditor=true ∧
  f.active=true ∧ f.i.id=f.move.id ∧ f.i.effectiveFrom≤f.move.date.day ∧
  f.i.activeOn f.move.date.day=true ∧ f.paid.attributed≤remaining f ∧
  f.paid.attributed≤f.primary.b.units

theorem together (f t z) :
    result f t=some z ↔ permitted f ∧
    (Cession.change f.primary (entry f) t true).map effect=some z := by
  change result f t=some z ↔ permitted f ∧
    effect <$> Cession.change f.primary (entry f) t true = some z
  rw [title,Option.map_eq_some]
  constructor
  · rintro ⟨⟨fo,s,a,id,d,w,g,h,n,k,part,p,l,b,c,ident⟩,rfl⟩
    have ke := congrArg Bond.key ident
    change f.secured.key=f.primary.b.key at ke
    refine ⟨⟨fo,s,a,id,d,w,l,b⟩,Cession.splitAt f.primary f.move f.paid.attributed,
      (Cession.change_iff ..).mpr ?_,?_⟩
    · refine ⟨⟨f.move.date,rfl,by simp [entry,Moment.through],g⟩,g,h,n,k,
        ⟨⟨ke.trans part.1,part.2⟩,p,⟨c,ident⟩⟩,Nat.lt_min.mpr ⟨n,p.2.2.2.2.2.2.2.1⟩,rfl,?_⟩
      simp only [entry,Cession.count,basis,Nat.min_eq_right b]
      exact ⟨rfl,rfl,rfl,rfl⟩
    simp [effect,made,basis,Cession.count,Nat.min_eq_right b,Cession.splitAt,part.2.1]
  · rintro ⟨⟨fo,s,a,id,d,w,l,b⟩,v,r,rfl⟩
    obtain ⟨_,g,h,n,k,⟨part,p,c⟩,_,_,u,q,_,m⟩ := (Cession.change_iff ..).mp r
    have ke := congrArg Bond.key c.2
    change f.secured.key=f.primary.b.key at ke
    refine ⟨⟨fo,s,a,id,d,w,g,h,n,k,⟨ke.symm.trans part.1,part.2⟩,p,l,b,c.1,c.2⟩,?_⟩
    have eq : f.i.surety=f.move.next := part.2.1
    simp only [effect,u,q,m,entry,made,basis,Cession.count,eq]

theorem cross (r f x p xs t z) :
    Papers.convey r f x p xs t=some z ↔
    Papers.bound f x p=true ∧ Exceptions.retains r f.i .title xs=some true ∧
    permitted f ∧ (Cession.change f.primary (entry f) t true).map effect=some z := by
  rw [←together,Papers.convey_iff,title]

theorem held (f t z) (ok : result f t=some z) :
    Promise.post f.primary.b.units (remaining f) f.paid.attributed=
      some ⟨z.held,z.successor.units,remaining f-z.successor.units⟩ ∧
    z.successor.creditor≠f.primary.b.creditor ∧ z.successor.debtor=f.primary.b.debtor ∧
    z.successor.key=f.primary.b.key ∧ z.terms=f.primary.terms := by
  obtain ⟨_,_,_,_,_,_,_,g,_,_,q,_,cap,_,_⟩ := ((title ..).mp ok).1
  obtain ⟨key,_,_,n,h,_,k,s,_⟩ := extent _ _ _ ok
  have u := ((title ..).mp ok).2
  refine ⟨(Promise.post_iff ..).mpr ⟨s,k,?_⟩,?_,by rw [←u]; rfl,key,h⟩
  · simp only [k]; omega
  rw [n,q.2.1,g.2.2.2.1]
  exact Ne.symm g.2.2.2.2.1

theorem fullTitle (r f x p xs t) :
    (∃ z, Papers.convey r f x p xs t=some z ∧ z.held=0 ∧
      z.successor={f.primary.b with creditor:=f.i.surety} ∧ z.terms=f.primary.terms ∧
      z.date=f.move.date) ↔
    Papers.bound f x p=true ∧ Exceptions.retains r f.i .title xs=some true ∧
    Law f t ∧ f.paid.attributed=f.primary.b.units := by
  constructor
  · rintro ⟨z,h,k,_⟩
    obtain ⟨a,b,c⟩ := (Papers.convey_iff ..).mp h
    exact ⟨a,b,c.1,((extent _ _ _ ((title ..).mpr c)).2.2.2.2.2.2.2.2.mp k).symm⟩
  rintro ⟨a,b,c,k⟩
  exact ⟨made f,(Papers.convey_iff ..).mpr ⟨a,b,c,rfl⟩,
    by simp [made,basis,Cession.count,k],by simp [made,basis,Cession.count,k],rfl,rfl⟩

end Dogma.Personal.Transfer
