import Dogma.WindupEstateLine


set_option autoImplicit false
namespace Dogma.Windup.Pool
open Order (Estate events requested given distribution distributedTo)
theorem each (e q) (h : ready e=true) (k : q ∈ e.claims) :
    q.entry=e.entry ∧ Record q ∧ q.obligation.debtor=e.entry.entity ∧
    (atClose q).credited=q.obligation.units ∧ (atClose q).extra=0 ∧
    writeOff q .debtor e.entry.when e.entry.known .yes=some 0 ∧
    ∀ x ∈ q.settled, x.time.earlier e.property.transfer.time=true ∧
      x.uid≠e.property.transfer.uid := by
  obtain ⟨_,d,_,_,_,all,_⟩ := (Pool.exact ..).mp h
  obtain ⟨a,b,w,_,_,l,m,t,_⟩ := all q k
  have c := (distributedTo ..).mp d
  have y : Closed e.entry e.entry.when e.entry.known :=
    (completed ..).mp c.2.2.2.2.2.2.1
  refine ⟨a,b,w,l,m,?_,fun x p => preceding _ _ _ t p⟩
  have g := (cleared _).mpr l
  simp [writeOff,records,b,Mortal.party,w,normal,rest,g,a,y]

theorem account (e) (h : ready e=true) :
    e.complete=.yes ∧ Many.Distinct ((events e).map Item.uid) ∧
    Many.Distinct ((events e).map Item.time) ∧
    requested e.claims=given e.claims ∧
    given e.claims+e.property.transfer.what.units=e.property.cash ∧
    e.property.transfer.what.recipient ∈ e.property.shareholders ∧
    e.property.transfer.time.earlier e.entry.when=true := by
  have eq (qs : List Book) (u : ∀ q ∈ qs,q ∈ e.claims) : requested qs=given qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have a := (each e q h (u _ (List.mem_cons_self _ _))).2.2.2.1
      change q.obligation.units+requested qs=(atClose q).credited+given qs
      rw [a,ih (fun x k => u x (List.mem_cons_of_mem _ k))]
  have g := eq e.claims (fun _ k => k)
  simp only [ready,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,List.all_eq_true,and_assoc] at h
  obtain ⟨s,n,_,j,w,_,t⟩ := h
  obtain ⟨d,_,_,f,_⟩ := (distributedTo ..).mp n
  exact ⟨s,j,w,g,g ▸ t,f,d⟩

theorem receipt {e : Estate} {q : Book} (h : ready e=true) (k : q ∈ e.claims)
    {x} (m : x ∈ q.settled) :
    x.deal=q.obligation.deal ∧ x.what.forKey=q.obligation.key ∧
    x.what.recipient=q.obligation.creditor ∧ x.time.earlier e.property.transfer.time=true := by
  obtain ⟨_,b,_,_,_,_,l⟩ := each e q h k
  obtain ⟨⟨a,f,u,_⟩,_⟩ := b.2.2 x m
  exact ⟨a,f,u.2.1.symm,(l x m).1⟩

theorem differentDeals {e : Estate} {q r : Book} (m : q ∈ e.claims) (n : r ∈ e.claims)
    (d : q.obligation.deal≠r.obligation.deal) : Order.ready e=false := by
  cases a : Order.ready e with
  | false => rfl
  | true =>
    have k := ((same _).mp a).2
    exact False.elim (d ((k q m).symm.trans (k r n)))

theorem noSurplus {e : Estate} (h : e.property.cash ≤ given e.claims) : ready e=false := by
  cases a : ready e with
  | false => rfl
  | true =>
    obtain ⟨_,_,_,_,u,_⟩ := account e a
    have b := ((distributedTo _).mp ((Pool.exact ..).mp a).2.1).2.2.2.2.2.1
    omega
end Dogma.Windup.Pool
