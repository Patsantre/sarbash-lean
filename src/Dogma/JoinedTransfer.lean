import Dogma.JoinedHistory
set_option autoImplicit false
namespace Dogma.Joined.Events
open Cession

theorem parties (f : Events) (h : f.Admissible) :
    f.principal.debtor ≠ f.principal.lender ∧ f.principal.debtor ≠ f.sale.buyer ∧
    f.principal.debtor ≠ f.security.provider ∧ f.principal.lender ≠ f.sale.buyer ∧
    f.principal.lender ≠ f.security.provider ∧ f.sale.buyer ≠ f.security.provider ∧
    f.principal.key ≠ f.other.key ∧ f.principal.key ≠ f.security.key ∧
    f.other.key ≠ f.security.key := by
  have a := (Many.distinct_iff _).mpr h.2.1.1
  have b := (Many.distinct_iff _).mpr h.2.1.2.1
  simp [Many.distinct,not_or,and_assoc] at a b
  exact ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2,b⟩

theorem face (f : Events) (h : f.Admissible) :
    0 < f.principal.amount ∧ f.security.limit ≤ f.principal.amount ∧ 0 < f.other.amount ∧
    0 < f.cash.what.units ∧ 0 < f.letter.what.amount := by
  obtain ⟨_,_,a,b,c,d,e,_⟩ := h.2.1
  exact ⟨Nat.lt_of_lt_of_le a b,b,c,d,e⟩

theorem title (f : Events) (h : f.Admissible) :
    change f.initial f.conveyance f.sale.date true=some f.right := by
  obtain ⟨a,b,_,c,_⟩ := f.parties h
  rw [change_iff]
  have m := (f.face h).1
  have t : f.sale.date.through f.sale.date=true := by simp [Moment.through]
  refine ⟨⟨_,rfl,t,t⟩,t,⟨rfl,rfl,rfl,rfl,c,b,Ne.symm a⟩,m,rfl,⟨rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · simpa only [count,initial,conveyance,Nat.min_self] using m
  · simp only [conveyance,count,initial,Nat.min_self,true_and]
    exact (split_iff ..).mp rfl

theorem successors (f : Events) (h : f.Admissible) :
    Bundle.takeAll f.initial f.conveyance f.sale.date true .together [f.extra] =
      some (f.right.acquired,[{f.extra with holder:=f.sale.buyer}]) ∧
    Mail.transfer (Mail.beginAt f.initial) f.move f.conveyance.cause true = some f.balance := by
  have m := f.title h
  have ready : Bundle.present f.move f.extra = true := by
    rw [Bundle.present_iff]
    exact ⟨rfl,rfl,rfl,h.1.2.1,(fun _ e => by cases e),rfl⟩
  have all : f.right.prior.b.units=0 := Nat.sub_self _
  constructor
  · rw [Bundle.whole_iff]
    have list : Bundle.attached .together f.conveyance.move [f.extra]=
        [{f.extra with holder:=f.sale.buyer}] := by
      simp only [Bundle.attached,show f.conveyance.move=f.move by rfl,List.filter,ready]
      rfl
    refine ⟨_,(change_iff ..).mp m,all,.cons (by simpa [initial,extra] using (f.parties h).2.2.2.2.2.2.2.1) (.cons (by simp) .nil),?_,list⟩
    rw [list]
    simp [Bundle.linkedRight,Bundle.pointer,Bundle.secures,extra,right,splitAt,initial]
  · change ((change f.initial f.conveyance f.sale.date true).bind
      (fun a => if a.prior.b.units=0 then some (Mail.State.mk f.principal.lender a.acquired
        [f.move] 0 0 0) else none)) = some f.balance
    rw [m]
    change (if f.right.prior.b.units=0 then some f.balance else none)=_
    rw [if_pos all]

theorem included (f : Events) (h : f.Admissible) :
    Bundle.checked true f.initial f.conveyance f.sale.date true .together [f.extra] =
      some (f.right.acquired,[{f.extra with holder:=f.sale.buyer}]) ∧
    f.right.acquired.terms.security=some f.security.key := by
  refine ⟨(Bundle.checked_iff ..).mpr ⟨rfl,?_,(f.successors h).1⟩,rfl⟩
  have ready : Bundle.present f.conveyance.move f.extra = true := by
    rw [Bundle.present_iff]
    exact ⟨rfl,rfl,rfl,h.1.2.1,(fun _ e => by cases e),rfl⟩
  simp only [List.filter,ready,if_true]
  simp [Bundle.linkedRight,Bundle.pointer,Bundle.secures,extra,initial]

theorem receipt (f : Events) (h : f.Admissible) (t : Moment) :
    Mail.effective .writing f.move t f.notice = f.sale.arrived.through t ∧
    Mail.seen f.box t f.move = f.sale.arrived.through t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := h.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,u⟩ := h.2.1
  have a : Mail.effective .writing f.move t f.notice = f.sale.arrived.through t := by
    simp only [Mail.effective,(Mail.related_iff ..).mpr u]
    change (true && (some f.sale.arrived).any (fun d => f.sale.sent.through d && d.through t))=_
    simp [Option.any,q]
  exact ⟨a,by simp [Mail.seen,box,a]⟩

theorem documents (f : Events) (h : f.Admissible) (t : Moment)
    (p : f.sale.arrived.through t=true) :
    Mail.clear f.box t f.move=true ∧ Mail.wait f.box t f.move=false ∧
    Offset.Cut.boundary ⟨f.box,true,true⟩ f.move t=.received f.sale.arrived := by
  obtain ⟨_,_,_,_,_,_,g,_⟩ := h.1
  have w : Mail.clear f.box t f.move=true := by
    apply (Mail.established ..).mpr
    right
    refine ⟨f.certificate,List.mem_cons_self ..,(Mail.adequate_iff ..).mp ?_⟩
    have m : f.sale.date.through f.sale.arrived=true := by simp [Moment.through,g]
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,a,_⟩ := h.2.1
    change f.sale.toParty=f.principal.debtor at a
    simp [Mail.adequate,certificate,h.2.2.1,move,a,m,p]
  refine ⟨w,by simp [Mail.wait,w],?_⟩
  have seen := (f.receipt h t).1.trans p
  rw [Offset.Cut.date]
  have one (y : Moment) : Offset.Cut.At ⟨f.box,true,true⟩ f.move t y ↔ f.sale.arrived=y := by
    simp only [Offset.Cut.At,box,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left,(Mail.effective_iff ..).mp seen,
      true_and]
    change some f.sale.arrived=some y ↔ _
    simp
  exact ⟨rfl,rfl,(one _).mpr rfl,by
    intro e u
    rw [←(one _).mp u]
    simp [Moment.through]⟩

end Dogma.Joined.Events
