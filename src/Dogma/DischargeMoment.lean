import Dogma.ImmediateTests



set_option autoImplicit false
namespace Dogma.Repeat.Immediate.Termination
open Life Life.Ledger Mixed Revision Integrated

def here (l : Line) (h : History) (p : Surety.Premises) (f : Surety.Frame)
    (d : Life.Person) (c : Surety.Cover) (r : Option Bool) :=
  Surety.position h {p with remaining:=some l.remaining} f d c r

theorem noBalance (l : Line) (zero : l.remaining=0) (h p f d c r) :
    (here l h p f d c r).covered=some 0 ∧ (here l h p f d c r).maximum=some 0 := by
  by_cases a : c.value=some false <;>
    simp [here,Surety.position,Surety.covered,zero,Surety.access,Surety.maximum,a]

def Effect (z : Integrated.Report) (n : EventId) (d : Duty) :=
  ∃ (l : Line), z.answer.principal.book.lookup n=some l ∧
    l.event=d.paid ∧ 0<l.prior ∧ l.credited=l.prior ∧ l.remaining=0 ∧
    ∀ h p f c r,
      (here l h p f d.debtor c r).covered=some 0 ∧
      (here l h p f d.debtor c r).maximum=some 0

theorem extinct (z n d) (u : PaidSelf z n d) : Effect z n d := by
  obtain ⟨_,l,_,_,_,line,_,_,pos,empty,rfl⟩ := u
  refine ⟨l,line,rfl,?_,?_,empty,fun h p f c r => noBalance l empty h p f _ c r⟩
  · exact Nat.lt_of_lt_of_le pos (Nat.min_le_left l.prior l.received)
  · exact Nat.min_eq_left (Nat.le_of_sub_eq_zero empty)

theorem origin (i n s x) :
    docket i n s=.ok x ↔
      ∃ z d, Integrated.Recorded i z ∧ z.passes strict=true ∧
        PaidSelf z n d ∧ ProtectedDischarge z d ∧ Effect z n d ∧
        Relevant i n d s ∧ x=answer d s := by
  rw [records,checked]
  constructor
  · rintro ⟨z,d,m,k,⟨u,c⟩,v,y⟩
    exact ⟨z,d,m,k,u,c,extinct _ _ _ u,v,y⟩
  rintro ⟨z,d,m,k,u,c,_,v,y⟩
  exact ⟨z,d,m,k,⟨u,c⟩,v,y⟩

theorem samePayment (i n d a) (u : Public.obligation i strict n=.ok (some d,some d,a))
    (s : Packet) (valid : Relevant i n d s) :
    docket i n s=.ok (answer d s) ∧
    ∃ z, Integrated.evaluate i strict=.ok z ∧ ProtectedDischarge z d ∧ Effect z n d := by
  obtain ⟨z,h,k,x,y,_⟩ := (Public.obligation_iff ..).mp u
  exact ⟨(origin ..).mpr ⟨z,d,h,k,x,y,extinct _ _ _ x,valid,rfl⟩,
    z,Integrated.graph.mpr ⟨h,k⟩,y,extinct _ _ _ x⟩
end Dogma.Repeat.Immediate.Termination
