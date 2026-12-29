import Dogma.JoinedPaySetoff
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset

open Windup.Security



def debtBook (f : Events) (b : Balance) : Windup.Book :=
  ⟨{f.right.acquired.b with units:=b.openDebt},f.closing,[]⟩

def assetBook (f : Events) (p : Plan) (n : Nat) : Windup.Book :=
  ⟨{(f.opposing p).b with units:=n},f.closing,[]⟩

def contract (f : Events) (b : Balance) : Personal.End.Bond :=
  ⟨f.principal.key,f.security.key,f.sale.buyer,f.security.provider,
   f.security.opens,f.security.expires,f.principal.due,b.secured⟩

def protection (f : Events) (b : Balance) : Windup.Security.Coverage :=
  ⟨debtBook f b,f.principal.key,contract f b,f.principal.currency⟩

theorem liquidate (f : Events) (h : f.Admissible) (b : Balance) :
    Windup.writeOff (debtBook f b) .debtor f.closing.when f.observed f.noSuccessor=
      some b.openDebt ∧ Windup.Security.link (protection f b)=true := by
  have a := f.parties h
  obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := h.2.1
  constructor
  · rw [Windup.ceased]
    exact ⟨⟨Ne.symm a.2.1,.nil,(fun _ e => by cases e)⟩,d,f.closed h,h.2.2.2.2.1,
       0,.start,Nat.sub_zero _⟩
  · exact (f.finish h ⟨.could,.free,true⟩).2

theorem otherSide (f : Events) (h : f.Admissible) (p : Plan) (n) :
    Windup.writeOff (assetBook f p n) .creditor f.closing.when f.observed f.other.retained=some n := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := h.2.1
  obtain ⟨retained,_,owner,obligor⟩ := h.2.2.2.2.2.2
  have apart : f.other.owner≠f.other.obligor := by
    rw [owner]
    rcases obligor with m|m
    · rw [m];exact (f.parties h).1
    · rw [m];exact (f.parties h).2.1
  rw [Windup.ceased]
  exact ⟨⟨apart,.nil,(fun _ e => by cases e)⟩,d.trans owner.symm,f.closed h,retained,
    0,.start,Nat.sub_zero _⟩

def keep (f : Events) (p : Plan) (b : Balance) :=
  if f.presented p then min b.secured f.court.amount else 0

theorem keep_iff (f : Events) (p : Plan) (b : Balance) (n : Nat) :
    keep f p b=n ↔ Extent f.InTime b.secured f.court.amount f.court.amount n := by
  rw [←extent _ _ _ _ _ _ (f.timely p)]
  have e : min (min b.secured f.court.amount) f.court.amount=min b.secured f.court.amount :=
    Nat.min_eq_left (Nat.min_le_right _ _)
  simp only [keep,debit,e]

theorem bound (f : Events) (p : Plan) (b : Balance) :
    keep f p b≤b.secured ∧ keep f p b≤f.court.amount := by
  unfold keep
  split <;> omega

theorem byUnit (f : Events) (h : f.Admissible) (p : Plan) (b : Balance)
    (lim : b.Safe) (j : Nat) :
    protectedUnit {} (protection f b) [f.answerTo] f.closing.when f.observed j=true ↔
      j<keep f p b := by
  have a := liquidate f h b
  rw [h.2.2.2.2.1] at a
  have e : eligible (protection f b) j=true ↔ j<b.openDebt := by
    unfold eligible
    have noCash : (Windup.atClose (protection f b).book).credited=0 := Nat.min_zero _
    rw [decide_eq_true_eq,neverCharged _ noCash]
    exact ⟨And.right,fun m => ⟨Nat.zero_le _,m⟩⟩
  have z : (protection f b).book=debtBook f b := rfl
  simp only [protectedUnit,a.2,z,a.1,Option.isSome_some,Bool.true_and]
  change Personal.End.keeps {} (contract f b) f.closing.when [f.answerTo]
    (eligible (protection f b)) .liquidation j=true ↔ _
  simp only [Personal.End.keeps,Personal.End.matchesUnit,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,decide_eq_true_eq,List.any_eq_true,List.mem_cons,List.not_mem_nil,or_false,
    exists_eq_left,e,show (contract f b).cap=b.secured by rfl,
    show f.answerTo.lo=0 by rfl,show f.answerTo.hi=f.court.amount by rfl]
  have k : Personal.End.addressed (contract f b) f.answerTo=true ∧
      Personal.End.timely {} f.closing.when f.answerTo=true ↔ f.presented p=true := by
    rw [Events.presented,Bool.and_eq_true]
    exact Iff.rfl
  simp only [k,keep,false_or,true_and,Nat.zero_le]
  cases f.presented p <;> simp [Nat.lt_min,and_assoc]
  intro m
  exact fun _ => Nat.lt_of_lt_of_le m lim

theorem sameSaved (f : Events) (h : f.Admissible) (p : Plan) (b : Balance) (s : b.Safe) :
    covered {} (protection f b) [f.answerTo] f.closing.when f.observed=keep f p b ∧
    covered {} (protection f b) [f.answerTo,f.answerTo] f.closing.when f.observed=keep f p b := by
  have equal : protectedUnit {} (protection f b) [f.answerTo] f.closing.when f.observed =
                 fun j => decide (j<keep f p b) := by
    funext j
    rw [Bool.eq_iff_iff,byUnit f h p b s,decide_eq_true_eq]
  have c : covered {} (protection f b) [f.answerTo] f.closing.when f.observed=keep f p b := by
    unfold covered
    rw [equal,counted]
    exact Nat.min_eq_right (Nat.le_trans (bound f p b).1 s)
  exact ⟨c,(preserves {} (protection f b) [f.answerTo] f.closing.when f.observed).trans c⟩

end Dogma.Joined.Payments
