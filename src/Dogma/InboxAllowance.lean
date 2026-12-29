import Dogma.InboxOnly
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
open Life Life.Ledger Mixed Revision Integrated Common
open ReturnToDebtor (claim arose)



def total (id : EventId) : List Part → Nat
  | [] => 0
  | p::ps => (if p.origin=id then p.amount else 0) + total id ps

theorem add (id a b) : total id (a++b) = total id a + total id b := by
  induction a with
  | nil => simp [total]
  | cons p a ih =>
    change (if p.origin=id then p.amount else 0)+total id (a++b)=_
    rw [ih,total,Nat.add_assoc]

def includes (v : Rule) (t : Result) (ps : List Part) (p : Part) :=
  decide (0<p.amount) &&
  match ask v t {p with amount:=total p.origin ps} with
  | .includePart _ => true
  | _ => false

def together (v : Rule) (t : Result) (ps : List Part) :=
  !ps.isEmpty && ps.all (includes v t ps)

def Within (q : Question) (t : Result) (ps : List Part) (p : Part) :=
  0<p.amount ∧ p.what=.restitution ∧
  ∃ x n r, Unique t p.origin x ∧ claim x q.plan.trigger p.fromDebtor p.against n r ∧
    total p.origin ps≤r

def Permitted (q : Question) (t : Result) (ps : List Part) :=
  ps≠[] ∧ ∀ p ∈ ps, Within q t ps p

theorem marked (v t ps p) : includes v t ps p=true ↔
    0<p.amount ∧ ∃ r, ask v t {p with amount:=total p.origin ps}=.includePart r := by
  cases g : ask v t {p with amount:=total p.origin ps} <;> simp [includes,g]

theorem own {ps : List Part} {p} (m : p ∈ ps) : p.amount≤total p.origin ps := by
  induction ps with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp m with e | g
    · subst y; simp [total];omega
    · exact Nat.le_trans (ih g) (Nat.le_add_left ..)

variable {i : Integrated.Request} {s : Packet} {q : Question} {u : Answer}
  {ts : List Result} {t : Result}

theorem part_iff (ok : (review i s q).2=.ok (u,.ok ts)) (atRow : t ∈ ts)
    (v ps p) (w : p ∈ ps) : includes v t ps p=true ↔ Within q t ps p := by
  rw [marked]
  constructor
  · rintro ⟨a,r,h⟩
    obtain ⟨x,d,c,n,b,k,e,y,f,g,_,j⟩ := (permit ..).mp h
    have target := (debtor_iff ok atRow (member k).1 d c n b).mp g
    have ed := target.2.2.2.2.2.2.1
    have ec := target.2.2.2.2.2.2.2.1
    change p.fromDebtor=x.debtor at y
    change p.against=x.creditor at f
    change total p.origin ps+r=b at j
    rw [←y] at ed
    rw [←f] at ec
    subst d;subst c
    exact ⟨a,e,x,n,b,k,target,by omega⟩
  · rintro ⟨a,e,x,n,b,k,g,h⟩
    have a0 := own w
    exact ⟨a,b-total p.origin ps,(permit ..).mpr
      ⟨x,p.fromDebtor,p.against,n,b,k,e,g.2.2.2.2.2.2.1,g.2.2.2.2.2.2.2.1,
        (debtor_iff ok atRow (member k).1 ..).mpr g,by change 0<total p.origin ps;omega,
        by change total p.origin ps+(b-total p.origin ps)=b;omega⟩⟩

theorem together_iff (ok : (review i s q).2=.ok (u,.ok ts)) (m : t ∈ ts)
    (v ps) : together v t ps=true ↔ Permitted q t ps := by
  have ne : (!ps.isEmpty)=true ↔ ps≠[] := by cases ps <;> simp [List.isEmpty]
  rw [together,Bool.and_eq_true,ne,List.all_eq_true,Permitted]
  exact and_congr_right' ⟨fun h p j => (part_iff ok m v ps p j).mp (h _ j),
    fun h p j => (part_iff ok m v ps p j).mpr (h _ j)⟩

theorem cap (x : Item) (r d c n k) (h : claim x r d c n k) :
    x.event.regained+k=n ∧ n≤x.expense ∧ x.direct=0 ∧ d=x.debtor ∧ c=x.creditor := by
  obtain ⟨_,_,a,b,e,f,g,j,s⟩ := h
  refine ⟨s,?_,a,g,j⟩
  cases r <;> simp only [arose] at f <;> omega


theorem noDouble (ok : (review i s q).2=.ok (u,.ok ts)) (m : t ∈ ts)
    {v ps} (h : together v t ps=true) {p} (j : p ∈ ps) :
    ∃ x, Unique t p.origin x ∧ x.direct=0 ∧
      x.event.regained+total p.origin ps≤x.expense ∧
      x.debtor=p.fromDebtor ∧ x.creditor=p.against := by
  obtain ⟨_,_,x,n,r,k,g,w⟩ := ((together_iff ok m v ps).mp h).2 p j
  obtain ⟨y,o,z,d,c⟩ := cap _ _ _ _ _ _ g
  exact ⟨x,k,z,by omega,d.symm,c.symm⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Only
