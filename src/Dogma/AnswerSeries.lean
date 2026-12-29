import Dogma.AnswerTurnResult
import Dogma.SeparateEvidenceLedger





set_option autoImplicit false
namespace Dogma.Secondary.AnswerSeries
open Means Means.Instant Offset
open Means.Instant.SeparateActs (Clause)
open Means.Instant.SeparateActs.EvidenceBook (Study)
open AnswerTurn (Story Cut Effect)
open Correspondence (Well letters seen)



structure Input where
  story : Story
  cut : Cut
  clause : Key → Clause
  opening : String → Nat
  funding : Key → Option String := fun _ => none
  together : Several.ExtraSource.Sheet → Bool := fun _ => true

def book (i : Input) : Study :=
  ⟨⟨AnswerTurn.file i.story i.cut,i.clause,i.opening,i.funding⟩,i.together⟩



def fresh (prior : List Answer) : List Answer → List Answer
  | [] => []
  | a::xs => if a ∈ prior then fresh prior xs else a::fresh (a::prior) xs

theorem fresh_iff (prior xs : List Answer) (a : Answer) :
    a ∈ fresh prior xs ↔ a ∈ xs ∧ a ∉ prior := by
  induction xs generalizing prior with
  | nil => simp [fresh]
  | cons x xs ih =>
    rw [fresh]
    split
    · rename_i h
      rw [ih,List.mem_cons]
      exact ⟨fun k => ⟨.inr k.1,k.2⟩,fun ⟨m,n⟩ =>
        ⟨m.resolve_left (fun e => n (e.symm ▸ h)),n⟩⟩
    · rename_i h
      rw [List.mem_cons,ih,List.mem_cons,List.mem_cons]
      by_cases e : a=x
      · simp [e,h]
      · simp [e]

def packet (i : Input) : Correspondence.Series :=
  let a := AnswerTurn.series i.story i.cut
  {a with more := fresh a.file.history.answer.toList a.more}



theorem mail_iff (i : Input) (a : Answer) :
    a ∈ letters (packet i) ↔ a ∈ seen i.story.mail i.cut.demand.time := by
  have join (xs ys : List Answer) (e : Answer) : e ∈ xs ++ ys ↔ e ∈ xs ∨ e ∈ ys := by
    induction xs <;> simp_all [or_assoc]
  rw [← AnswerTurn.allLetters i.story i.cut]
  simp only [packet,letters,Correspondence.received,join,fresh_iff]
  apply exists_congr
  intro e
  apply and_congr_left
  intro _
  exact ⟨fun m => m.elim Or.inl (fun h => .inr h.1), fun m => by
    by_cases h : e ∈ (AnswerTurn.series i.story i.cut).file.history.answer.toList
    · exact .inl h
    exact .inr ⟨m.resolve_left h,h⟩⟩



def signed (i : Input) :=
  Correspondence.acceptable .primary (packet i) &&
    Several.checkPairs AnswerTurn.inOrder (letters (packet i))

def Signed (i : Input) : Prop :=
  Well .primary (packet i) ∧ Several.Pairwise AnswerTurn.inOrder (letters (packet i))

theorem signed_iff (i) : signed i=true ↔ Signed i := by
  rw [signed,Signed,Bool.and_eq_true,Correspondence.fit,Several.pairs_iff]

theorem documents {i : Input} (ok : Signed i) :
    i.cut.witness=some (AnswerTurn.transcript i.story i.cut) ∧
    (∀ a ∈ seen i.story.mail i.cut.demand.time, valid i.story.request a=true) ∧
    (book i).acts.file.docket.history.answer=(seen i.story.mail i.cut.demand.time).head? ∧
    (book i).acts.file.docket.entries=i.story.entries := by
  refine ⟨?_,?_,rfl,rfl⟩
  · have h : (AnswerTurn.series i.story i.cut).complete=.yes := ok.1.1.1
    apply Classical.byContradiction
    intro bad
    simp [AnswerTurn.series,bad] at h
  · intro a m
    have h := ok.1.2.2.2.2.2.2.2.2.2 a ((mail_iff ..).mpr m)
    simp only [Correspondence.linkedTo,Bool.and_eq_true] at h
    exact h.1.1.1

theorem collision {i : Input} (front tail : List Answer) (a b : Answer)
    (seq : letters (packet i)=front ++ a::tail) (mem : b ∈ tail)
    (t : Moment) (u : a.what.received=some t) (v : b.what.received=some t) :
    ¬ Signed i := by
  rintro ⟨_,h⟩
  rw [seq] at h
  exact Several.conflict AnswerTurn.inOrder front a tail b mem
    (by simp [AnswerTurn.inOrder,u,v,Option.all,Moment.earlier]) h

def preliminary (p : Effect) (i : Input) :=
  if signed i then some (AnswerTurn.gate p (packet i)) else none

theorem preliminary_iff (p i n) :
    preliminary p i=some n ↔ Signed i ∧ AnswerTurn.Extent p (packet i) n := by
  cases k : signed i with
  | false => simp [preliminary,←signed_iff,k]
  | true =>
    have h := (signed_iff _).mp k
    simp [preliminary,k,h,AnswerTurn.extent_iff _ _ _ h.1]




theorem two {i : Input} (h : Signed i) (a b : Answer)
    (l : letters (packet i)=[a,b]) (d u v : Moment)
    (endAt : i.story.request.what.deadline=some d)
    (first : a.what.received=some u) (ontime : u.through d=true)
    (second : b.what.received=some v) (later : u.earlier v=true)
    (before : v.earlier i.cut.demand.time=true) :
    preliminary .keep i=some (max a.what.refused b.what.refused) ∧
    preliminary .replace i=some b.what.refused := by
  have k := AnswerTurn.twoReceived _ a b l d u v endAt first ontime second later before
  simp [preliminary,(signed_iff _).mpr h,k]

theorem silence {i : Input} (h : Signed i) (p : Effect) (d : Moment)
    (last : i.story.request.what.deadline=some d) (late : d.earlier i.cut.demand.time=true)
    (noneBy : ¬∃ e ∈ seen i.story.mail i.cut.demand.time, ∃ u,
      e.what.received=some u ∧ u.through d=true) :
    preliminary p i=some i.story.request.what.amount := by
  have e : Correspondence.expired .receipt (packet i).file.history.request
      (letters (packet i)) (packet i).demand.time=true := by
    refine (Correspondence.withoutAnswer ..).mpr ⟨d,last,late,?_⟩
    rintro ⟨a,m,u,r,s⟩
    exact noneBy ⟨a,(mail_iff ..).mp m,u,r,s⟩
  rw [preliminary,if_pos ((signed_iff _).mpr h),AnswerTurn.gate]
  simp only [e,if_true]
  rfl

end Dogma.Secondary.AnswerSeries
