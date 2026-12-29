import Dogma.CessionFullList
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Cession.Prospect
theorem retainedSnapshot (a d xs x v cut seen ok c z)
    (h : snapshot a d xs x v cut seen ok c=some z) :
    z.part.acquired.b={x.right.b with creditor:=a.buyer} ∧ z.part.prior.b.units=0 ∧
    z.part.acquired.terms=x.right.terms ∧ z.acquired.date=z.part.atDate ∧
    (∀ g,d.ground=some g → g=x.right.b.basis) ∧
    (∀ w,d.conduct=some w → w=x.right.b.conduct) := by
  obtain ⟨t,_,_,_,_,k,r,_,q⟩ := (snapshot_iff ..).mp h
  obtain ⟨w,g,_⟩ := k.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,y⟩ := r
  rw [← (split_iff ..).mpr y,q]
  simp only [splitAt,shift,move,count,Nat.min_self,Nat.sub_self,true_and]
  exact ⟨fun _ j => Option.some.inj (j.symm.trans
    (g.resolve_left (by rw [j];simp))),fun _ j => Option.some.inj
      (j.symm.trans (w.resolve_left (by rw [j];simp)))⟩

theorem birthSnapshot (a d xs x v cut seen ok c z)
    (h : snapshot a d xs x v cut seen ok c=some z)
    (e : a.agreed.through x.born=true) (s : a.special=.ordinary) (r : a.waitUntil=none) :
    z.atStart=⟨a.seller,x.born⟩ ∧ z.acquired=⟨a.buyer,x.born⟩ ∧
    z.part.acquired.b={x.right.b with creditor:=a.buyer} := by
  obtain ⟨t,u,_,_,_,_,_,w,q⟩ := (snapshot_iff ..).mp h
  obtain rfl := Option.some.inj (u.symm.trans (immediately _ _ e s r))
  exact ⟨w,q,(retainedSnapshot _ _ _ _ _ _ _ _ _ _ h).1⟩

theorem retained (a d xs x v cut seen ok c z)
    (h : indexed a d xs x v cut seen ok c=some z) :
    z.part.acquired.b={x.right.b with creditor:=a.buyer} ∧ z.part.prior.b.units=0 ∧
    z.part.acquired.terms=x.right.terms ∧ z.acquired.date=z.part.atDate ∧
    (∀ g,d.ground=some g → g=x.right.b.basis) ∧
    (∀ w,d.conduct=some w → w=x.right.b.conduct) :=
  retainedSnapshot _ _ _ _ _ _ _ _ _ _ ((indexed_iff ..).mp h).2

theorem atBirth (a d xs x v cut seen ok c z)
    (h : indexed a d xs x v cut seen ok c=some z)
    (e : a.agreed.through x.born=true) (s : a.special=.ordinary) (r : a.waitUntil=none) :
    z.atStart=⟨a.seller,x.born⟩ ∧ z.acquired=⟨a.buyer,x.born⟩ ∧
    z.part.acquired.b={x.right.b with creditor:=a.buyer} :=
  birthSnapshot _ _ _ _ _ _ _ _ _ _ ((indexed_iff ..).mp h).2 e s r

namespace Trials
def instant : Moment := ⟨10,2⟩
def other := {first with born:=instant,right:={first.right with
  b:={first.right.b with basis:=.statute}}}
def paper : Description := {seller:=3,key:=some 7}
def statutory := {paper with ground:=some .statute}
def trading := {paper with ground:=some .agreement}
def atDate (a : Agreement) (d : Description) (pos : Nat) (us := [other]) (ok:=true) :=
  (indexed a d us other .one ⟨10,pos⟩ ⟨11,0⟩ ok true).map fun z =>
    (z.part.acquired.b.creditor,z.part.acquired.b.units,z.part.acquired.b.basis,z.acquired.date)
def firstMoney := some (6,100,Ground.statute,instant)
def delay := {now with waitUntil:=some ⟨10,3⟩}
theorem sides :
    atDate now paper 1=none ∧ atDate now paper 2=firstMoney ∧
    atDate now statutory 2=firstMoney ∧ atDate now trading 2=none ∧
    atDate now paper 2 [other] false=none ∧
    atDate delay paper 2=none ∧ atDate delay paper 3=some (6,100,.statute,⟨10,3⟩) ∧
    atDate {now with special:=.unspecified} paper 3=none ∧
    atDate {now with special:=.overrideAt ⟨10,3⟩} paper 2=none ∧
    atDate now paper 2 [other,first]=none ∧
    atDate now group 2 [other]=none ∧ atDate now wide 2 [other,another]=none ∧
    atDate now {group with ground:=some .statute} 2 [other,another]=firstMoney ∧
    atDate now {paper with conduct:=some .abstain} 2=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Cession.Prospect
