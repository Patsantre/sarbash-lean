import Dogma.CustodyStep



set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
open Receipt Later Redress Redress.Cooperate ByPosition
open ByPosition.EarlyReceiptReference


abbrev Summary := Active.Status × Nat × Nat × List Need

def adjust (a : Archive) (n : Need) :=
  {n with original:=n.original && (retainedNumber a).isNone}

def actual (a : Archive) (s : Summary) : Summary :=
  let ns := s.2.2.2.map (adjust a)
  ({s.1 with confirm:=ns.any Series.anyOpen},s.2.1,s.2.2.1,ns)

def report (u w clock v scope c d cs i g) :=
  (Custody.inspect u w clock v scope c d cs i g).map fun y =>
    let a := build i g
    (a,y.1,y.2.1,actual a y.2.2)

theorem report_iff (u w clock v scope c d cs i g a r z s) :
    report u w clock v scope c d cs i g=some (a,r,z,s) ↔
      a=build i g ∧ (∃ o,i.offer=some o ∧ Meeting.Follows i o g ∧ Intact i d o g) ∧
      view u cs w clock v scope c i=some r ∧ r.2.protectedPart=some z ∧
      OnlyPaper d cs (Meeting.append i g) ∧
      ∃ y,EarlyReceiptReference.inspect u cs v (Meeting.append i g)=some y ∧
        y.1.original=r.2.account.original ∧ s=actual a y := by
  rw [report,Option.map_eq_some']
  constructor
  · rintro ⟨⟨r',z',y⟩,j,p⟩
    simp only [Prod.mk.injEq] at p
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p
    obtain ⟨t,k,f,h,b,l⟩ := (Custody.inspect_iff ..).mp j
    exact ⟨rfl,t,k,f,h,y,b,l,rfl⟩
  rintro ⟨rfl,t,k,f,h,y,b,l,rfl⟩
  exact ⟨(r,z,y),(Custody.inspect_iff ..).mpr ⟨t,k,f,h,b,l⟩,rfl⟩

theorem separate (a : Archive) (s : Summary) (n : Need) :
    n ∈ (actual a s).2.2.2 ↔ ∃ q ∈ s.2.2.2, n.signed=q.signed ∧
      n.original=(q.original && (retainedNumber a).isNone) ∧ n.lossMark=q.lossMark := by
  obtain ⟨x,y,z⟩ := n
  simp only [actual,List.mem_map,adjust,Need.mk.injEq]
  simp [eq_comm]

theorem one {u w clock v scope c d cs i g a r z s k}
    (h : report u w clock v scope c d cs i g=some (a,r,z,s))
    (m : retainedNumber a=some k) :
    Unused a ∧ (∀ n ∈ s.2.2.2,n.original=false) ∧
    s.2.1+s.2.2.1=z.hi ∧ s.1.left+g.item.paid.what.units=r.2.account.left := by
  obtain ⟨rfl,⟨o,e,t,j⟩,f,p,n,y,k',l,rfl⟩ := (report_iff ..).mp h
  obtain ⟨b,v'⟩ := r
  obtain ⟨a',g',c',ds⟩ := y
  have ok := (Custody.inspect_iff ..).mpr ⟨⟨o,e,t,j⟩,f,p,n,k',l⟩
  have bal := (paidOnce ok).2.2
  refine ⟨j.2,?_,bal.1,bal.2.1⟩
  intro d u
  obtain ⟨_,_,_,p',_⟩ := (separate ..).mp u
  simp [p',m]

theorem refusedAgain {i : Input} {g : Meeting.Step} {o r k}
    (m : i.offer=some o) (a : o.reply=some r) (b : statedNumber r=some k)
    (again : (visible g.cut g.item).bind statedNumber=some k)
    (u w clock v scope c d cs) : report u w clock v scope c d cs i g=none := by
  unfold report
  rw [rejected m a b again]
  rfl
end Dogma.Bilateral.History.Papers.LaterReceipts.OriginalTrack.Ordered.During.Custody
