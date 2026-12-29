import Dogma.MortalDocket



set_option autoImplicit false
namespace Dogma.Mortal.Creditor
open Cession (Right Share Event)

def petition (r : Right) (a : Assent) : Event :=
  ⟨⟨a.estate,r.b.deal,r.b.key,r.b.debtor,r.b.creditor,a.heir,a.date⟩,
    .inheritance a.heir a.accepted,some a.known⟩

def remainder (r : Right) (n : Nat) := {r with b:={r.b with units:=n}}
def share (r : Right) (a : Assent) :=
  Cession.splitAt r (petition r a).move r.b.units

theorem successor (r : Right) (a c s l m d) (z : Accepted d a c s)
    (q : r.b.creditor=d.who) (k : r.b.debtor≠r.b.creditor)
    (p : 0<r.b.units) (h : r.char=.ordinary) :
    Unity.shift r (petition r a) s true l m =
      some (share r a,Unity.rule (share r a).acquired.b l m) := by
  obtain ⟨_,_,ne,_,f,g,j,w,t,_⟩ := z
  have u : a.date.through s=true := by
    simp only [Moment.through_iff] at f g ⊢;omega
  have y : r.b.creditor≠a.heir := q ▸ Ne.symm ne
  have x : Cession.Split r (petition r a).move
      (Cession.count r (petition r a).cause) (share r a) := (Cession.split_iff ..).mp rfl
  apply (Unity.combined ..).mpr
  by_cases v : r.b.debtor=a.heir
  · right
    refine ⟨⟨rfl,rfl,rfl,rfl,Ne.symm k,v.symm,h,rfl,⟨rfl,t⟩,p,rfl,u,a.known,rfl,j,w⟩,x,?_⟩
    change Unity.rule {r.b with creditor:=a.heir,units:=r.b.units} l m=_
    simp [Unity.rule,v]
  left
  exact ⟨⟨⟨a.known,rfl,j,w⟩,u,⟨rfl,rfl,rfl,rfl,y,v,Ne.symm k⟩,p,h,⟨rfl,t⟩,p,rfl,x⟩,
    (Unity.separate ..).mpr v⟩

def matchesRight (f : Case) (r : Right) :=
  f.role==Cession.Side.creditor && r.b==f.debt &&
    decide (r.char=.ordinary) == permits f.shape .creditor .general

def review (f : Case) (r : Right) (a : Assent) (c s : Moment) (real l m : Bool) := do
  guard (matchesRight f r)
  let b ← acquire f a c s real
  let r0 := remainder r b.units
  Unity.shift r0 (petition r0 a) s true l m

theorem same (f r a c s real l m b) (h : matchesRight f r=true)
    (x : acquire f a c s real=some b) :
    ∃ y, review f r a c s real l m=some (y,Unity.rule b l m) ∧ y.prior.b.units=0 ∧
      y.acquired.b=b ∧ y.acquired.terms=r.terms ∧ y.source=f.death.estate ∧
      y.atDate=a.date ∧ b.debtor=f.debt.debtor ∧ b.creditor=a.heir := by
  obtain ⟨n,z,p,v,rfl⟩ := (entitled ..).mp x
  obtain ⟨x1,q,_,_,x2,x3,_⟩ := (transmitted ..).mp z
  have u := h
  simp only [matchesRight,Bool.and_eq_true,beq_iff_eq,and_assoc] at u
  obtain ⟨k,q1,q2⟩ := u
  rw [k] at x2 x3 q
  have j : r.char=.ordinary := by simpa [permits,strict,x2,x3] using q2
  have w := successor (remainder r n) a c s l m f.death p
    (by simp [remainder,q1];exact q) (by simp [remainder,q1];exact x1.1) v j
  have b0 : (share (remainder r n) a).acquired.b=passed f a n := by
    simp [share,remainder,petition,Cession.splitAt,passed,k,Cession.replace,q1]
  refine ⟨share (remainder r n) a,?_,Nat.sub_self n,b0,rfl,p.1,rfl,?_,?_⟩
  · have eq : (passed f a n).units=n := by simp [passed,k,Cession.replace]
    simp [review,h,x,eq,guard,w,b0]
  · simp [passed,k,Cession.replace]
  simp [passed,k,Cession.replace]

theorem barred (f r a c s real l m) (h : matchesRight f r=true)
    (p : r.char≠.ordinary) : review f r a c s real l m=none := by
  have u := h
  simp [matchesRight,p,and_assoc] at u
  cases x : acquire f a c s real
  · simp [review,h,x,guard]
  obtain ⟨n,z,_⟩ := (entitled ..).mp x
  obtain ⟨_,_,_,_,x2,x3,_⟩ := (transmitted ..).mp z
  rw [u.1] at x2 x3
  simp [permits,strict,x2,x3] at u
end Dogma.Mortal.Creditor
