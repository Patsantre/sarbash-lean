import Dogma.FutureArticle
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace Dogma.Cession.Prospect.Named.General

theorem origin (f a d xs x v cut seen ok c ps form n u)
    (h : transfer f a d xs x v cut seen ok c ps form n=some u) :
    whenAt a x x.born=some u.acquired.date ∧ x.born.through u.acquired.date=true ∧
    u.acquired.date.through cut=true ∧ cut.through seen=true ∧ ok=true ∧ c=true ∧
    x.right.char=.ordinary ∧ u.atStart=⟨a.seller,x.born⟩ ∧ u.acquired.party=a.buyer := by
  obtain ⟨_,w,_,j,_,_,s,q⟩ := (transmitted ..).mp h
  obtain ⟨_,_,_,b⟩ := (current_iff ..).mp j
  obtain ⟨t,k,l,g,_,_,y,i,e⟩ := (snapshot_iff ..).mp b
  have z : u.acquired.date=t := by rw [q,e]
  rw [z,s,i,q,e]
  exact ⟨k,(never_early _ _ _ _ k).1,y.2.1,g,y.2.2.2.2.2.2.2.1,l,y.2.2.2.2.1,rfl,rfl⟩

theorem carried (f a d xs x v cut seen ok c ps form n u)
    (h : transfer f a d xs x v cut seen ok c ps form n=some u) :
    ∃ z,Recorded a x u.acquired.date seen ps ∧ Fits x z n form ∧
      (∃ k,Received x.right.b u.acquired.date ps k ∧ Balances x.right.b.units k z) ∧
      u.part.acquired={x.right with b:={x.right.b with creditor:=a.buyer,units:=min z.openAmount n}} ∧
      u.part.prior={x.right with b:={x.right.b with units:=z.openAmount-min z.openAmount n}} ∧
      0<u.part.acquired.b.units ∧ u.part.atDate=u.acquired.date ∧
      z.credited+u.part.prior.b.units+u.part.acquired.b.units=x.right.b.units := by
  obtain ⟨_,w,z,_,j,⟨_,_,_,_,_,_,p,_,y⟩,_,t⟩ := (transmitted ..).mp h
  obtain ⟨r,g,m⟩ := (recognized ..).mp j
  have eq := m.choose_spec.2.1
  change 0<min z.openAmount n at p
  have k : z.credited+(z.openAmount-min z.openAmount n)+min z.openAmount n=x.right.b.units := by
    omega
  rw [←(split_iff ..).mpr y,t]
  exact ⟨z,r,g,m,rfl,rfl,p,rfl,k⟩

theorem undiminished (f a d xs x v cut seen ok c ps n u)
    (h : transfer f a d xs x v cut seen ok c ps .intact n=some u) :
    n=x.right.b.units ∧ u.part.acquired={x.right with b:={x.right.b with creditor:=a.buyer}} ∧
    u.part.prior.b.units=0 ∧ u.part.atDate=u.acquired.date := by
  obtain ⟨z,_,⟨b,w⟩,⟨_,_,eq,_⟩,y,r,_,k,_⟩ := carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have e : z.openAmount=x.right.b.units := by omega
  simp [w,y,r,e,k]

theorem atBirth (f a d xs x v cut seen ok c ps form n u)
    (h : transfer f a d xs x v cut seen ok c ps form n=some u)
    (e : a.agreed.through x.born=true) (s : a.special=.ordinary) (r : a.waitUntil=none) :
    u.atStart=⟨a.seller,x.born⟩ ∧ u.acquired=⟨a.buyer,x.born⟩ ∧ u.part.atDate=x.born := by
  obtain ⟨k,_,_,_,_,_,_,j,p⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  have t := Option.some.inj (k.symm.trans (Prospect.immediately _ _ e s r))
  obtain ⟨_,_,_,_,_,_,_,g,_⟩ := carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
  exact ⟨j,by rw [←p,←t],g.trans t⟩
end Dogma.Cession.Prospect.Named.General
