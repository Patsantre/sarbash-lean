import Dogma.BankPath
set_option autoImplicit false
namespace Dogma.Venue.Bank.Path
open Maintenance.Periods (Point Wire visible)

def first : Stage → Option (Item Row)
  | .transit => none
  | .institution x | .customer x _ => some x
def last : Stage → Option (Item Row)
  | .customer _ y => some y
  | _ => none

theorem atInstitution (b xs z) (h : Chain b xs z) (ne : b.bankAccount≠b.clientAccount) (r) :
    first z=some r ↔ r∈xs ∧ isBank b r=true := by
  induction h with
  | empty => simp [first]
  | bank a p =>
    simp [first]
    exact ⟨fun e => ⟨e.symm,e ▸ p⟩,fun e => e.1.symm⟩
  | client a g p q =>
    have diff : isBank b g=false := by
      simp only [isClient,Bool.and_eq_true,beq_iff_eq] at q
      simp [isBank,q.2,Ne.symm ne]
    simp only [first,Option.some.injEq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl;exact ⟨.inl rfl,p⟩
    · rintro ⟨e|e,m⟩
      · exact e.symm
      · subst r;rw [diff] at m; contradiction
  | via x ys w a _ ih =>
    rw [ih,List.mem_cons]
    exact ⟨fun g => ⟨.inr g.1,g.2⟩,fun ⟨m,k⟩ =>
      ⟨m.resolve_left (fun j => by subst r; simp [isBank,a] at k),k⟩⟩

theorem atClient (b xs z) (h : Chain b xs z) (ne : b.bankAccount≠b.clientAccount)
    (r) : last z=some r ↔ r∈xs ∧ isClient b r=true := by
  have other (x) (p : isBank b x=true) : isClient b x=false := by
    simp only [isBank,Bool.and_eq_true,beq_iff_eq] at p
    simp [isClient,p.2,ne]
  induction h with
  | empty => simp [last]
  | bank a p =>
    simp [last]
    rintro rfl
    exact other _ p
  | client a g p q =>
    simp only [last,Option.some.injEq,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro rfl; exact ⟨.inr rfl,q⟩
    · rintro ⟨e|e,m⟩
      · subst r;rw [other _ p] at m; contradiction
      · exact e.symm
  | via x ys w a _ ih =>
    simp only [ih,List.mem_cons]
    exact ⟨fun g => ⟨.inr g.1,g.2⟩,fun ⟨m,k⟩ =>
      ⟨m.resolve_left (fun j => by subst r; simp [isClient,a] at k),k⟩⟩

theorem recognized (f t z) (h : inspect f t=some z) (r) :
    first z=some r ↔ r∈atDate f t ∧
      byChoice f.c f.order.what.destination r.what.entry=some f.c.claim.creditor := by
  obtain ⟨a,k⟩ := (ledger ..).mp h
  obtain ⟨_,_,e,_,_,pos,_,m,u,v,_,all⟩ := (valid ..).mp a
  rw [atInstitution _ _ _ k m.1.1 r]
  apply and_congr_right
  intro n
  obtain ⟨_,_,_,_,_,d,p,b,s,_⟩ := all r n
  rw [e] at d p b
  rw [choice_iff]
  constructor
  · intro j
    simp only [isBank,here,Bool.and_eq_true,beq_iff_eq] at j
    exact ⟨m,⟨(monetary _ _ m).1,m.1.1,d,p,b,
      ((serves_iff ..).mp m.2.2.1).1,j.1,j.2,s.symm ▸ pos⟩,u,v,rfl⟩
  · rintro ⟨_,⟨_,_,_,_,_,_,x,y,_⟩,_⟩
    simp [isBank,here,x,y]

def credit (v : Point) (z : Stage) :=
  let r := if v=.bankEntry then first z else last z
  (r.map (·.what.entry.amount)).getD 0

theorem once (f t z) (h : inspect f t=some z) :
    credit .clientEntry z≤credit .bankEntry z ∧
    credit .bankEntry z≤f.order.what.amount ∧ f.order.what.amount≤f.c.claim.units := by
  obtain ⟨a,k⟩ := (ledger ..).mp h
  obtain ⟨_,_,_,_,_,_,lim,m,_,_,_,all⟩ := (valid ..).mp a
  have b (x) (p : first z=some x) : x.what.entry.amount=f.order.what.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := all x ((recognized _ _ _ h x).mp p).1
    exact q
  have c (x) (p : last z=some x) : x.what.entry.amount=f.order.what.amount := by
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := all x ((atClient _ _ _ k m.1.1 x).mp p).1
    exact q
  cases z with
  | transit => simp [credit,first,last,lim]
  | institution r => simp [credit,first,last,b r rfl,lim]
  | customer r g => simp [credit,first,last,b r rfl,c g rfl,lim]

end Dogma.Venue.Bank.Path
