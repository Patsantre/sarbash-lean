import Dogma.AnswerTurn
import Dogma.MeansSeveral



set_option autoImplicit false
namespace Dogma.Secondary.AnswerTurn
open Means Means.Instant Means.Instant.Several Offset Correspondence

structure Story where
  facts : Facts
  relation : Relation
  request : Call
  mail : List Answer
  entries : List Register.Event := []
  papers : Papers := fun _ => none
  law : Rule := {}



structure Transcript where
  request : Call
  asOf : Moment
  mail : List Answer
  deriving DecidableEq, Repr

structure Cut where
  demand : Presentation.Demand
  bank : Bank
  extra : List Way
  inventory : Inventory
  witness : Option Transcript

def transcript (a : Story) (b : Cut) : Transcript :=
  ⟨a.request,b.demand.time,seen a.mail b.demand.time⟩

def docket (a : Story) (b : Cut) : Docket :=
  { facts:=a.facts, relation:=a.relation, bank:=b.bank,
    history:=⟨a.request,(transcript a b).mail.head?⟩, entries:=a.entries, papers:=a.papers }

def series (a : Story) (b : Cut) : Series :=
  ⟨docket a b,(transcript a b).mail.drop 1,b.demand,
    if b.witness=some (transcript a b) then .yes else .unknown⟩

def file (a : Story) (b : Cut) : File :=
  ⟨docket a b,b.demand,b.extra,b.inventory,a.law⟩

theorem seen_twice (xs : List Answer) (t : Moment) : seen (seen xs t) t=seen xs t := by
  have twice (e : Answer) : known (known e t) t=known e t := by
    cases k : e.what.received with
    | none => simp [Correspondence.known,k,Option.filter]
    | some u => cases v : u.through t <;> simp [Correspondence.known,k,Option.filter,v]
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have stamp : (known e t).time=e.time := rfl
    unfold seen at *
    cases d : e.time.through t <;> simp [List.filter,d,stamp,twice,ih]



theorem allLetters (a b) :
    letters (series a b)=seen a.mail b.demand.time := by
  have split (xs : List Answer) : xs.head?.toList ++ xs.drop 1=xs := by cases xs <;> rfl
  change seen ((transcript a b).mail.head?.toList ++ (transcript a b).mail.drop 1)
    b.demand.time=_
  rw [split]
  exact seen_twice ..

theorem projection (a b) :
    (series a b).file=(file a b).docket ∧ (series a b).demand=(file a b).demand ∧
    (file a b).docket.history.request=a.request ∧
    (file a b).docket.history.answer.toList ++ (series a b).more=seen a.mail b.demand.time ∧
    (file a b).docket.entries=a.entries ∧ (file a b).docket.papers=a.papers := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl⟩
  change (seen a.mail b.demand.time).head?.toList ++ (seen a.mail b.demand.time).drop 1=_
  cases seen a.mail b.demand.time <;> rfl

theorem witnessed (a b) (ok : Well .primary (series a b)) :
    b.witness=some (transcript a b) := by
  have g : (series a b).complete=.yes := ok.1.1
  by_cases h : b.witness=some (transcript a b)
  · exact h
  · simp [series,h] at g



def inOrder (e r : Answer) :=
  e.what.received.all fun u => r.what.received.all fun v => u.earlier v



def once (x y : Filing) : Bool :=
  x.paper.all fun i => y.paper.all fun j => i.what.passive != j.what.passive

def disciplined (a : Story) (b : Cut) :=
  checkPairs inOrder (letters (series a b)) && checkPairs once b.inventory.filings

def Orderly (a : Story) (b : Cut) : Prop :=
  Pairwise inOrder (seen a.mail b.demand.time) ∧ Pairwise once b.inventory.filings

theorem disciplined_iff (a b) : disciplined a b=true ↔ Orderly a b := by
  simp only [disciplined,Orderly,Bool.and_eq_true,pairs_iff,allLetters]




structure FactsAt (p : Effect) (a : Story) (b : Cut) (n : Nat) (s : Register.Ledger) : Prop where
  orderly : Orderly a b
  whole : Well .primary (series a b)
  reason : Extent p (series a b) n
  single : ∃ first, Basis (file a b) first s

theorem projections_iff (p a b n s) :
    FactsAt p a b n s ↔ disciplined a b=true ∧ preliminaryAt p (series a b)=some n ∧
      ∃ first, Basis (file a b) first s := by
  rw [disciplined_iff,preliminary_iff]
  exact ⟨fun h => ⟨h.orderly,⟨h.whole,h.reason⟩,h.single⟩,
    fun h => ⟨h.1,h.2.1.1,h.2.1.2,h.2.2⟩⟩

theorem documents {p a b n s} (h : FactsAt p a b n s) :
    b.witness=some ⟨a.request,b.demand.time,seen a.mail b.demand.time⟩ ∧
    b.inventory.history.request=a.request ∧ b.inventory.demand=b.demand ∧
    b.inventory.posted=Register.through a.entries b.demand.time ∧
    b.demand.what.against=a.relation.additional ∧ b.demand.what.principalCall=a.request.uid ∧
    (∀ e ∈ seen a.mail b.demand.time, valid a.request e=true) ∧
    (∀ w, w ∈ (file a b).roster ↔ ∃ g ∈ b.inventory.pools, ∃ r ∈ g.rows, r.way=w) := by
  obtain ⟨_,u⟩ := h.single
  have m := (identity _ u.verified _ u.heard).2.1
  refine ⟨witnessed _ _ h.whole,m,u.verified.second,u.verified.postings,
    u.verified.link.2.2.1,u.verified.link.2.2.2.2.1,?_,noOmission _ u.verified⟩
  rw [←allLetters]
  intro e k
  have c := h.whole.2.2.2.2.2.2.2.2.2 e k
  simp only [linkedTo,Bool.and_eq_true] at c
  exact c.1.1.1



theorem oneNotice {p a b n s} (h : FactsAt p a b n s) (front tail : List Filing)
    (x y : Filing) (seq : b.inventory.filings=front ++ x::tail) (member : y ∈ tail)
    (i j : Item Statement) (left : x.paper=some i) (right : y.paper=some j) :
    i.what.passive≠j.what.passive := by
  intro same
  have k := h.orderly.2
  rw [seq] at k
  exact Several.conflict once front x tail y member
    (by simp [once,left,right,Option.all,same]) k

theorem amountsBound {p a b n s} (h : FactsAt p a b n s) :
    n ≤ (file a b).main.b.units ∧ Several.used (file a b) s ≤ (file a b).main.b.units := by
  obtain ⟨_,v⟩ := h.single
  obtain ⟨_,_,same,_,_,_,_,_,_,_,_,addr,_,_⟩ := v.heard
  have le := gate_le p _ h.whole
  rw [(extent_iff p _ n h.whole).mpr h.reason] at le
  have hi := ((addressed_iff ..).mp addr).2.2.2.2.2.1
  rw [←same] at hi
  exact ⟨Nat.le_trans le hi,(Several.bounds v).2⟩



theorem sameCut (a : Story) (b : Cut) (xs : List Answer)
    (eq : seen xs b.demand.time=seen a.mail b.demand.time) :
    series {a with mail:=xs} b=series a b ∧ file {a with mail:=xs} b=file a b := by
  simp only [series,file,docket,transcript,eq,and_self]

theorem future (xs : List Answer) (e : Answer) (t : Moment) (later : t.earlier e.time=true) :
    seen (xs ++ [e]) t=seen xs t := by
  have after : e.time.through t=false := by
    cases k : e.time.through t with
    | false => rfl
    | true => simp only [Moment.through_iff,Moment.before_iff] at k later; omega
  induction xs with
  | nil => simp [seen,after]
  | cons x xs ih =>
    unfold seen at *
    cases k : x.time.through t <;> simp [List.filter,k,ih]

end Dogma.Secondary.AnswerTurn
