import Dogma.FutureQuota



set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Cession.Prospect.Named

inductive At where
  | transfer
  | birth (agreedPoint : Moment)
  deriving DecidableEq,Repr

def list (xs : List Sale) : At → List Sale
  | .transfer => xs
  | .birth t => stock xs t

def frozen (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (seen : Moment) : At → Bool
  | .transfer => true
  | .birth t =>
    t==x.born && a.agreed.through t &&
    (whenAt a x x.born).any (fun u => Many.distinct ((stock xs u).map pair)) &&
    identity d (sphere x (stock xs t) v) x v t seen==.yes

def Fixed (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (seen : Moment) : At → Prop
  | .transfer => True
  | .birth t => t=x.born ∧ a.agreed.through t=true ∧
    (∃ u,whenAt a x x.born=some u ∧ Many.Distinct ((stock xs u).map pair)) ∧
    Selected d (sphere x (stock xs t) v) x v t seen

theorem frozen_iff (a d xs x v seen f) : frozen a d xs x v seen f=true ↔ Fixed a d xs x v seen f := by
  cases f with
  | transfer => simp [frozen,Fixed]
  | birth t => cases e : whenAt a x x.born <;>
      simp [frozen,Fixed,e,Option.any,Many.distinct_iff,identity_iff,and_assoc]

def take (f : At) (a : Agreement) (d : Description) (xs : List Sale) (x : Sale)
    (v : Choice) (cut seen : Moment) (ok c : Bool) (ps : Live.Payments) (n : Nat) :=
  if frozen a d xs x v seen f then Live.quota a d (list xs f) x v cut seen ok c ps n else none

theorem atTransfer (a d xs x v cut seen ok c ps n) :
    take .transfer a d xs x v cut seen ok c ps n=Live.quota a d xs x v cut seen ok c ps n := rfl

theorem answered (f a d xs x v cut seen ok c ps n u) :
    take f a d xs x v cut seen ok c ps n=some u ↔
      Fixed a d xs x v seen f ∧ Live.quota a d (list xs f) x v cut seen ok c ps n=some u := by
  rw [←frozen_iff,take]
  split <;> simp_all

theorem dated (f a d xs x v cut seen ok c ps n u)
    (h : take f a d xs x v cut seen ok c ps n=some u) :
    whenAt a x x.born=some u.acquired.date ∧ x.born.through u.acquired.date=true ∧
    u.acquired.date.through cut=true ∧ cut.through seen=true ∧ c=true ∧
    ∃ z, Live.assess a x u.acquired.date seen ps=some z ∧
      u.part.acquired.b={x.right.b with creditor:=a.buyer,units:=min z.openAmount n} ∧
      z.credited+u.part.prior.b.units+u.part.acquired.b.units=x.right.b.units ∧
      u.part.acquired.terms=x.right.terms ∧ u.atStart=⟨a.seller,x.born⟩ ∧ u.acquired.party=a.buyer := by
  have y := ((answered ..).mp h).2
  obtain ⟨z,b,g,_,_,r,i,_,j,k⟩ := Live.settled _ _ _ _ _ _ _ _ _ _ _ _ y
  obtain ⟨w,_,t,_,_,_,s⟩ := (Live.quota_iff ..).mp y
  obtain ⟨_,_,_,m⟩ := (current_iff ..).mp t
  obtain ⟨p,e,ct,l,_,_,ch,_,dte⟩ := (snapshot_iff ..).mp m
  have time : u.acquired.date=p := by rw [s,dte]
  exact ⟨by rwa [time],by rw [time];exact (never_early _ _ _ _ e).1,
    by rw [time];exact ch.2.1,l,ct,z,b,g,r,i,j,k⟩

theorem selectedAt (t a d xs x id fixed known cut seen ok c ps n u)
    (h : take (.birth t) a d xs x (.byEntry id fixed known) cut seen ok c ps n=some u) :
    x.born=t ∧ x.right.b.key=id ∧ fixed.through t=true ∧ known.earlier fixed=false ∧
      known.through seen=true ∧ t.through u.acquired.date=true := by
  have l := (dated _ _ _ _ _ _ _ _ _ _ _ _ _ h).2.1
  obtain ⟨⟨rfl,_,_,_,_,_,_,e⟩,_⟩ := (answered ..).mp h
  simp only [Choice.byEntry.injEq] at e
  rcases e with e|⟨e,_⟩|⟨_,_,e,f,g,j⟩
  · cases e
  · cases e
  rcases e with ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,g,f,j,l⟩

end Dogma.Cession.Prospect.Named
