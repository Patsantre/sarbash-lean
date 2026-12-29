import Dogma.CessionPresenceTests


set_option autoImplicit false
namespace Dogma.Cession.Prospect.Live

def future (a : Agreement) (d : Description) (xs : List Sale) (last t complete : Moment) :=
  (appeared a d xs last t complete).map (List.filter fun x => a.agreed.earlier x.born)

theorem future_iff (a d xs last t complete ys) :
    future a d xs last t complete=some ys ↔
    a.agreed.through last=true ∧ last.through t=true ∧ last.through complete=true ∧
    a.seller=d.seller ∧ Many.Distinct ((stock xs last).map pair) ∧
    (selected d (stock xs last)).filter (fun x => a.agreed.earlier x.born)=ys := by
  simp [future,appeared,Many.distinct_iff,and_assoc]

theorem window {a d xs last t complete ys} (h : future a d xs last t complete=some ys)
    (x : Sale) : x∈ys ↔ x∈xs ∧ a.agreed.earlier x.born=true ∧ x.born.through last=true ∧ Within d x := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (future_iff ..).mp h
  simp [List.mem_filter,series_iff,stock_iff,and_assoc,and_left_comm,and_comm]

theorem noneInWindow (a d xs last t complete) :
    future a d xs last t complete=some [] ↔
    a.agreed.through last=true ∧ last.through t=true ∧ last.through complete=true ∧
    a.seller=d.seller ∧ Many.Distinct ((stock xs last).map pair) ∧
      ∀ x∈xs, Within d x → (x.born.through a.agreed=true ∨ last.earlier x.born=true) := by
  rw [future_iff]
  have f : (selected d (stock xs last)).filter (fun x => a.agreed.earlier x.born)=[] ↔
     ∀ x∈xs, Within d x → (x.born.through a.agreed=true ∨ last.earlier x.born=true) := by
    simp only [List.filter_eq_nil,stock_iff,series_iff,and_imp]
    constructor
    · intro p x i j
      have k := p x i
      simp only [Moment.before_iff,Moment.through_iff] at k ⊢
      by_cases q : x.born.through last=true
      · have out := k ((Moment.through_iff ..).mp q) j
        omega
      · rw [Moment.through_iff] at q;omega
    · intro p x i k j l
      have r := p x i j
      simp only [Moment.before_iff,Moment.through_iff] at r k l
      omega
  rw [f]

theorem fromBills {a d} {xs : List Factory.Contract} {last t complete ys}
    (h : future a d (xs.map Factory.bill) last t complete=some ys) (x : Sale) :
    x∈ys ↔ x∈selected d (stock (Factory.basket a .future xs) last) := by
  rw [window h,series_iff,stock_iff]
  simp only [Factory.basket,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨e,i,rfl⟩,j,k,l⟩
    exact ⟨⟨⟨e,⟨i,j⟩,rfl⟩,k⟩,l⟩
  · rintro ⟨⟨⟨e,⟨i,j⟩,rfl⟩,k⟩,l⟩
    exact ⟨⟨e,i,rfl⟩,j,k,l⟩

namespace Tests
open Prospect.Trials (bySale)
def report (xs : List Sale) (complete := endDay) (t := endDay) :=
  (Live.future agreed bySale xs ⟨10,2⟩ t complete).map (List.map Sale.born)
def mark (k : Key) (d i : Nat) :=
  let x := sale ⟨d,i⟩
  {x with right:={x.right with b:={x.right.b with key:=k}}}

theorem dates :
    byTen [old,mark 8 10 3]=some [⟨3,1⟩] ∧ report [old,mark 8 10 3]=some [] ∧
    report [old,mark 8 7 2]=some [] ∧ report [old,mark 8 7 3]=some [⟨7,3⟩] ∧
    report [mark 8 7 3,mark 9 10 2]=some [⟨7,3⟩,⟨10,2⟩] ∧
    report [old,mark 8 10 2]=some [⟨10,2⟩] ∧ report [old,mark 7 10 2]=none ∧
    report [] ⟨10,1⟩=none ∧ report [] endDay ⟨10,1⟩=none ∧ report []=some [] := by
  repeat' first | apply And.intro | rfl
end Tests
end Dogma.Cession.Prospect.Live
