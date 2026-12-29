import Dogma.FarmMandateTests



set_option autoImplicit false
namespace Dogma.Plural.Farm.Appearance
open Mandate (Letter Cash Left AccountBook)

structure Powers where
  request : Letter
  receive : Letter
  deriving Repr, DecidableEq

structure Ask where
  key : Key
  speaker : Person
  farmer : Person
  own : Nat
  represented : Nat
  deriving Repr, DecidableEq
abbrev Request := Item Ask

def proper (e : Request) (ps : List Cash) :=
  e.deal==tractor.deal && e.what.key==tractor.key && e.what.farmer==10 &&
  (e.what.speaker==20 || e.what.speaker==21) &&
  0<e.what.own+e.what.represented &&
  (Choice.seen e.time ps).all fun x => x.uid != e.uid && x.time.earlier e.time

theorem applies (e ps) :
    proper e ps=true ↔
    e.deal=tractor.deal ∧ e.what.key=tractor.key ∧ e.what.farmer=10 ∧
    (e.what.speaker=20 ∨ e.what.speaker=21) ∧ 0<e.what.own+e.what.represented ∧
    ∀ x ∈ Choice.seen e.time ps, x.uid≠e.uid ∧ x.time.earlier e.time=true := by
  simp [proper,List.all_eq_true,and_assoc]

structure Answer where
  record : AccountBook
  personal : Nat
  forOther : Nat
  deriving Repr, DecidableEq

def give (v : Collection) (a : Powers) (e : Request) (b : AccountBook) :=
  let me := if e.what.speaker=20 then b.unpaid.father else b.unpaid.son
  let both := e.what.speaker==21 && canReceive e.time a.request
  let x := min me e.what.own
  let y := if both then min b.unpaid.father e.what.represented else 0
  let openBoth := v=.individual ∨ (0<x ∧ 0<y)
  Answer.mk b (if openBoth then x else 0) (if openBoth then y else 0)

def answer (v : Collection) (a : Powers) (e : Request) (ps : List Cash) (q : Choice.Rule) :=
  if proper e ps then
    (Mandate.books a.receive e.time ps q).map (give v a e)
  else []

theorem filed (v a e ps q z) :
    z ∈ answer v a e ps q ↔
    proper e ps=true ∧ Choice.opened e.time ps=true ∧
    ∃ x y, Choice.shares q=some [(20,x),(21,y)] ∧ x+y=100 ∧
      Mandate.Course a.receive ⟨x,y⟩ (Choice.seen e.time ps) z.record ∧
      give v a e z.record=z := by
  cases h : proper e ps
  · simp [answer,h]
  simp only [answer,h,if_true,true_and,List.mem_map,Mandate.books_iff]
  constructor
  · rintro ⟨b,⟨ok,x,y,m,d,g⟩,rfl⟩
    exact ⟨ok,x,y,m,d,g,rfl⟩
  · rintro ⟨ok,x,y,m,d,g,eq⟩
    exact ⟨z.record,⟨ok,x,y,m,d,g⟩,eq⟩

theorem apart {v a e ps q z} (h : z ∈ answer v a e ps q) :
    (0<z.forOther → e.what.speaker=21 ∧ canReceive e.time a.request=true) ∧
    (∀ r ∈ z.record.entries, r.cash.what.recipient=21 → 0<r.forFather →
      canReceive r.cash.time a.receive=true) ∧
    z.personal+z.forOther+Mandate.spent Mandate.Use.forFather z.record.entries+
      Mandate.spent Mandate.Use.forSon z.record.entries≤100 := by
  obtain ⟨_,_,x,y,_,s,g,k⟩ := (filed ..).mp h
  obtain ⟨_,f,u,_,l⟩ := Mandate.conserved _ _ _ _ g
  dsimp only at f u
  have bound : z.personal+z.forOther≤z.record.unpaid.father+z.record.unpaid.son := by
    conv => lhs; rw [←k]
    simp only [give,Bool.and_eq_true,beq_iff_eq]
    have cap (m n : Nat) (v : Collection) :
        (if v=.individual ∨ 0<m ∧ 0<n then m else 0) +
        (if v=.individual ∨ 0<m ∧ 0<n then n else 0) ≤ m+n := by
      split <;> omega
    apply Nat.le_trans (cap _ _ v)
    by_cases w : e.what.speaker=20
    · simp [w]; omega
    simp [w]
    split <;> omega
  refine ⟨?_,l,by omega⟩
  rw [←k]
  simp only [give,Bool.and_eq_true,beq_iff_eq]
  by_cases d : e.what.speaker=21 ∧ canReceive e.time a.request=true
  · exact fun _ => d
  simp [d]

theorem together {a e ps q z}
    (h : z ∈ answer .everyone a e ps q)
    (one : 0<z.personal ∨ 0<z.forOther) :
    0<z.personal ∧ 0<z.forOther ∧ e.what.speaker=21 ∧ canReceive e.time a.request=true := by
  have i := (apart h).1
  obtain ⟨_,_,_,_,_,_,_,k⟩ := (filed ..).mp h
  have both : 0<z.personal ∧ 0<z.forOther := by
    rw [←k] at one ⊢
    have live (m n : Nat) :
        let x := if Collection.everyone=.individual ∨ 0<m ∧ 0<n then m else 0
        let y := if Collection.everyone=.individual ∨ 0<m ∧ 0<n then n else 0
        (0<x ∨ 0<y) → 0<x ∧ 0<y := by
      by_cases u : 0<m ∧ 0<n
      · simp [u.1,u.2]
      simp [u]
    exact live _ _ one
  exact ⟨both.1,both.2,i both.2⟩
end Dogma.Plural.Farm.Appearance
