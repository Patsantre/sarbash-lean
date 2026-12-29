import Dogma.TimelyPriceEntry
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Cession.Bargains.Deed
open Obligations.ClaimTransfer Obligations.ClaimTransfer.Bargain
open PriceTime



abbrev Mark := Declaration Key Person

def UpTo (s t : Stamp) := t.before s=false

theorem time_iff (s t) : UpTo s t ↔ s.day<t.day ∨ s.day=t.day ∧ s.withinDay≤t.withinDay := by
  simp [UpTo,Obligations.Surety.Moment.before]
  omega

theorem refl (t) : UpTo t t := by simp [time_iff]
theorem trans {s t u} (x : UpTo s t) (y : UpTo t u) : UpTo s u := by
  simp only [time_iff] at *
  omega

def add (old : Option Stamp) (t : Stamp) :=
  if old.any (fun a => !t.before a) then old else some t

def Best (old : Option Stamp) (ts : List Stamp) (t : Stamp) :=
  (old=some t ∨ t ∈ ts) ∧ (∀ x, old=some x → UpTo t x) ∧ ∀ x ∈ ts, UpTo t x

theorem select (old x xs t) : Best (add old x) xs t ↔ Best old (x::xs) t := by
  cases old with
  | none =>
    simp [add,Best,Option.any,eq_comm,or_comm]
    intro _
    constructor
    · rintro ⟨j,k⟩ y (rfl|m)
      · exact j
      exact k y m
    intro h
    exact ⟨h _ (Or.inl rfl),fun y i => h y (Or.inr i)⟩
  | some a =>
    cases d : x.before a
    · have y : UpTo a x := d
      simp only [add,Option.any,d,Bool.not_false,if_true,Best,Option.some.injEq,List.mem_cons]
      constructor
      · rintro ⟨m,g,p⟩
        refine ⟨m.imp_right Or.inr,g,?_⟩
        rintro b (rfl|k)
        · exact trans (g _ rfl) y
        exact p b k
      rintro ⟨m,g,p⟩
      refine ⟨?_,g,fun b k => p b (Or.inr k)⟩
      rcases m with m|e|v
      · exact .inl m
      · subst t; left
        have w := g a rfl
        cases a; cases x; simp [time_iff] at *; omega
      exact .inr v
    · have y : UpTo x a := by
        simp [Obligations.Surety.Moment.before] at d
        rw [time_iff]; omega
      simp only [add,Option.any,d,Bool.not_true,Bool.false_eq_true,if_false,Best,
        Option.some.injEq,List.mem_cons]
      constructor
      · rintro ⟨m,g,p⟩
        refine ⟨.inr (m.imp_left Eq.symm),?_,?_⟩
        · rintro _ rfl; exact trans (g _ rfl) y
        rintro b (rfl|k)
        · exact g _ rfl
        exact p b k
      rintro ⟨m,g,p⟩
      refine ⟨?_,?_,fun b k => p b (Or.inr k)⟩
      · rcases m with e|e|v
        · subst t; have w : x.before a=false := p _ (Or.inl rfl)
          rw [w] at d; contradiction
        · exact .inl e.symm
        exact .inr v
      rintro _ rfl; exact p _ (Or.inl rfl)

theorem fold (xs : List Stamp) (o t) : xs.foldl add o=some t ↔ Best o xs t := by
  induction xs generalizing o with
  | nil => simp [Best]; intro e; cases e; intro x k; cases k; exact refl _
  | cons x xs ih => rw [List.foldl_cons,ih,select]

def answers {K P I : Type} [DecidableEq K] [DecidableEq P] (c : Contract K P I)
    (xs : List (Declaration K P)) (doc id : K) (cut : Stamp)
    (floor : Option Stamp) (byWhom toWhom : P) :=
  let valid := xs.filter fun x => x.deal==c.id && x.version==c.version && x.document==doc &&
    x.purpose==.convey id && !cut.before x.effective && !floor.any x.effective.before
  ((valid.filter fun x => x.byParty==byWhom && x.toParty==toWhom).map Declaration.effective)

def Said (c : Agreement) (xs : List Mark) (doc id : Key) (cut : Stamp)
    (floor : Option Stamp) (p q : Person) (t : Stamp) :=
  (∃ x ∈ xs, x.deal=c.id ∧ x.version=c.version ∧ x.document=doc ∧
     x.purpose=.convey id ∧ x.byParty=p ∧ x.toParty=q ∧ x.effective=t) ∧
    UpTo t cut ∧ ∀ d, floor=some d → UpTo d t

theorem answers_iff (c : Agreement) (xs doc id cut floor p q t) :
    t ∈ answers c xs doc id cut floor p q ↔ Said c xs doc id cut floor p q t := by
  have g (x : Stamp) : (!floor.any x.before)=true ↔ ∀ d, floor=some d → UpTo d x := by
    cases floor <;> simp [UpTo,Option.any]
  have ok (x : Stamp) : (!cut.before x)=true ↔ UpTo x cut := by simp [UpTo]
  simp only [answers,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,g,ok]
  constructor
  · rintro ⟨x,⟨⟨m,⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,h⟩,k⟩⟩,j,l⟩,rfl⟩
    exact ⟨⟨x,m,a,b,d,e,j,l,rfl⟩,h,k⟩
  rintro ⟨⟨x,m,a,b,d,e,j,l,rfl⟩,h,k⟩
  exact ⟨x,⟨⟨m,⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,h⟩,k⟩⟩,j,l⟩,rfl⟩

def First (c : Agreement) (xs : List Mark) (doc id : Key) (cut : Stamp)
    (floor : Option Stamp) (p q : Person) (t : Stamp) :=
  Said c xs doc id cut floor p q t ∧ ∀ u, Said c xs doc id cut floor p q u → UpTo t u

theorem first_iff (c : Agreement) (xs doc id cut floor p q t) :
    (answers c xs doc id cut floor p q).foldl add none=some t ↔ First c xs doc id cut floor p q t := by
  simp [fold,Best,answers_iff,First]

def Joint (c : Agreement) (xs : List Mark) (doc id : Key) (cut : Stamp)
    (floor : Option Stamp) (t : Stamp) :=
  ∃ p q, First c xs doc id cut floor c.assignor c.assignee p ∧
    First c xs doc id cut floor c.assignee c.assignor q ∧ Future.later p q=t

theorem mutual_iff (c : Agreement) (xs : List Mark) (doc id cut floor t) :
    c.mutual xs doc (.convey id) cut floor=some t ↔ Joint c xs doc id cut floor t := by
  change (do
    let p ← (answers c xs doc id cut floor c.assignor c.assignee).foldl add none
    let q ← (answers c xs doc id cut floor c.assignee c.assignor).foldl add none
    pure (Future.later p q) : Option Stamp)=some t ↔ _
  simp only [bind,Option.bind_eq_some,first_iff,Joint,pure,Option.some.injEq]
  exact ⟨fun ⟨p,h,q,j,e⟩ => ⟨p,q,h,j,e⟩,fun ⟨p,q,h,j,e⟩ => ⟨p,h,q,j,e⟩⟩

end Dogma.Cession.Bargains.Deed
