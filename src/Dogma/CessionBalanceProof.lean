import Dogma.CessionWithoutLetter
import Dogma.CessionEntirePayment
set_option autoImplicit false
namespace Dogma.Cession.Bank.Remainder
open Mail Mail.Demand




inductive Defence where
  | settled
  | incomplete
  | badDate
  | decided (mayWithhold : Bool) (onLetter : Option Position)
  deriving Repr,DecidableEq

def decideProof (b : Box) (m : Move) (t : Moment) (n : Nat) (inv : Evidence) :=
  if n=0 then Defence.settled
  else if inv≠.yes then .incomplete
  else if sequenceOK b m t then .decided (!clear b t m)
    (if seen b t m then some (decideAt b t m).byAuthor else none)
  else .badDate

def Heard (b : Box) (m : Move) (t : Moment) :=
  ∃ x ∈ b.letters, Effective b.view m t x

def Comment (b : Box) (m : Move) (t : Moment) : Option Position → Prop
  | none => ¬Heard b m t
  | some .mayAsk => Heard b m t ∧ ¬OldLetter b t m ∧ ¬Shown b t m
  | some .excluded => Heard b m t ∧ OldLetter b t m
  | some .alreadyShown => Heard b m t ∧ ¬OldLetter b t m ∧ Shown b t m

theorem comment_iff (b m t a) :
    (if seen b t m then some (decideAt b t m).byAuthor else none)=a ↔ Comment b m t a := by
  have h : seen b t m=true ↔ Heard b m t := notified ..
  cases c : seen b t m with
  | false =>
    have k : ¬Heard b m t := fun y => Bool.false_ne_true (c.symm.trans (h.mpr y))
    rcases a with _|(_|_|_) <;> simp [Comment,k]
  | true =>
    obtain ⟨j,l,u,_⟩ := positions b t m c
    rcases a with _|(_|_|_) <;> simp [Comment,h.mp c,j,l,u]

def Justified (b : Box) (m : Move) (t : Moment) (n : Nat) (inv : Evidence) : Defence → Prop
  | .settled => n=0
  | .incomplete => 0<n ∧ inv≠.yes
  | .badDate => 0<n ∧ inv=.yes ∧ ¬ConsistentDates b m t
  | .decided w a => 0<n ∧ inv=.yes ∧ ConsistentDates b m t ∧
      (w=true ↔ ¬OldLetter b t m ∧ ¬Shown b t m) ∧ Comment b m t a

theorem decide_iff (b m t n inv z) :
    decideProof b m t n inv=z ↔ Justified b m t n inv z := by
  have protect (w : Bool) : ((!clear b t m)=w) ↔ (w=true ↔ ¬OldLetter b t m ∧ ¬Shown b t m) := by
    rw [←WithoutLetter.delay,eq_comm, Bool.eq_iff_iff]
  cases z <;> unfold decideProof <;>
    split <;> try split <;> try split
  all_goals simp_all [Justified,←sequence_iff,←comment_iff,←protect,Nat.pos_iff_ne_zero]

theorem history (q y) (h : WithoutLetter.inspect q=some y) :
    decideProof q.mail y.move q.date y.course.current.b.units q.inventory=
      .decided y.mayWithhold (y.onLetter.map (·.byAuthor)) := by
  obtain ⟨d,a⟩ := (WithoutLetter.inspect_iff ..).mp h
  have dates := d.2.2.2.2.2
  have member (ms : List Move) (k : ms.getLast?=some y.move) : y.move∈ms := by
    induction ms with
    | nil => contradiction
    | cons a bs ih =>
      cases bs with
      | nil => exact List.mem_cons.mpr (.inl (Option.some.inj k).symm)
      | cons b cs => exact List.mem_cons.mpr (.inr (ih k))
  have good := (sequence_iff ..).mpr (dates y.move (member _ d.2.2.1))
  rw [decideProof,if_neg (Nat.ne_of_gt d.2.2.2.2.1),if_neg (fun f => f d.2.2.2.1),
    if_pos good,congrArg WithoutLetter.Reply.mayWithhold a,congrArg WithoutLetter.Reply.onLetter a]
  cases c : seen q.mail q.date y.move <;> simp [WithoutLetter.answer,c]


theorem gap (b m t n inv w a) (h : decideProof b m t n inv=.decided w a) :
    (w≠wait b t m ↔ ¬Heard b m t ∧ ¬Shown b t m) ∧
    (w≠wait b t m → w=true ∧ wait b t m=false ∧ a=none) := by
  obtain ⟨_,_,_,p,j⟩ := (decide_iff ..).mp h
  have e : w=(!clear b t m) := Bool.eq_iff_iff.mpr (p.trans (WithoutLetter.delay ..).symm)
  have got : seen b t m=true ↔ Heard b m t := notified ..
  cases c : seen b t m with
  | true => simp [wait,c,e,got.mp c]
  | false =>
    have no : ¬Heard b m t := fun y => Bool.false_ne_true (c.symm.trans (got.mpr y))
    have oldNo : ¬OldLetter b t m := fun ⟨l,k,f,_⟩ => no ⟨l,k,f⟩
    have a0 := (comment_iff ..).mpr j
    simp [c] at a0
    simp [wait,c,no,oldNo,p,a0,eq_comm]

end Dogma.Cession.Bank.Remainder
