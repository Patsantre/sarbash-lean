import Dogma.CessionReceipts
import Dogma.CessionDates



set_option autoImplicit false
namespace Dogma.Cession.Mail.Fiction
def priorLetter (b : Box) (t : Moment) (m : Move) :=
  b.letters.any fun l => effective b.view m t l && l.reached != some t

theorem prior_iff (b t m) : priorLetter b t m=true ↔
    ∃ l ∈ b.letters, Concerns b.view m l ∧
      ∃ d, l.reached=some d ∧ l.sent.through d=true ∧ d.earlier t=true := by
  simp only [priorLetter,List.any_eq_true,Bool.and_eq_true,effective_iff,Effective,bne_iff_ne]
  constructor
  · rintro ⟨l,h,⟨a,d,p,k,s⟩,e⟩
    exact ⟨l,h,a,d,p,k,by simp [Moment.through,show d≠t from fun f => e (by rw [p,f])] at s;exact s⟩
  · rintro ⟨l,h,a,d,p,k,s⟩
    have diff : d≠t := by intro q;subst d;simp [Moment.before_iff] at s
    exact ⟨l,h,⟨a,d,p,k,by simp [Moment.through,s]⟩,by simp [p,diff]⟩

theorem noticed {b t m} (h : priorLetter b t m=true) : seen b t m=true := by
  simp only [priorLetter,List.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨l,j,k,_⟩ := h
  exact List.any_eq_true.mpr ⟨l,j,k⟩

def opened (r : Right) (m : Move) :=
  State.mk r.b.creditor {r with b:={r.b with creditor:=m.next}} [m] 0 0 0

theorem original {r m c a s} (h : transfer (beginAt r) m c a=some s) :
    s=opened r m ∧ r.b.creditor=m.old ∧ m.old≠m.next ∧ 0<r.b.units := by
  obtain ⟨y,⟨_,_,w,p,_,_,_,_,v⟩,e,rfl⟩ := (step_iff ..).mp h
  have le := ceiling r c
  have g := (split_iff ..).mpr v
  subst y
  change Matches r m at w
  change r.b.units-count r c=0 at e
  have j : count r c=r.b.units := by omega
  exact ⟨by simp [beginAt,opened,splitAt,j],w.2.2.2.1,w.2.2.2.2.1,p⟩

def dated (r : Right) (m : Move) (x : Item Delivery) :=
  m.id != x.uid && m.date.earlier x.time && r.b.direct x

def onOld (r : Right) (m : Move) (c : Basis) (a : Bool) (b : Box) (x : Item Delivery) := do
  let s ← transfer (beginAt r) m c a
  if dated r m x && sequenceOK b m x.time && (!seen b x.time m || priorLetter b x.time m) then
    some (entry b s x)
  else none

theorem record (r m c a b x z) : onOld r m c a b x=some z ↔
    (∃ s, transfer (beginAt r) m c a=some s) ∧ m.id≠x.uid ∧ m.date.earlier x.time=true ∧
    Qualifies r.b x ∧ ConsistentDates b m x.time ∧ (seen b x.time m=false ∨ priorLetter b x.time m=true) ∧
    entry b (opened r m) x=z := by
  cases h : transfer (beginAt r) m c a with
  | none => simp [onOld,h]
  | some s => simp [onOld,h,(original h).1,dated,direct_iff,sequence_iff,and_assoc]

theorem orderedPost {r m c a b x z} (h : onOld r m c a b x=some z) :
    ConsistentDates b m x.time := ((record ..).mp h).2.2.2.2.1

theorem formal {r m c a b x z} (h : onOld r m c a b x=some z) :
    (opened r m).current.b.direct x=false ∧ z.capacity=.previous ∧
    z.event=x ∧ z.actualHolder=m.next ∧ z.credited+z.balance=r.b.units ∧
    z.credited+z.unapplied=x.what.units ∧
    z.credited=(if seen b x.time m then 0 else min r.b.units x.what.units) := by
  obtain ⟨⟨s,j⟩,_,_,q,_,_,rfl⟩ := (record ..).mp h
  obtain ⟨_,o,d,_⟩ := original j
  have recipient : x.what.recipient=r.b.creditor := q.2.2.1.2.1.symm
  have other : x.what.recipient≠m.next := by rw [recipient,o]; exact d
  have l := (receiptLine_iff b (opened r m) x _).mp rfl
  have part : participant (opened r m) x=true := by
    simpa [participant,opened,recipient] using (direct_iff ..).mpr q
  refine ⟨wrong_recipient _ _ other, (previous_iff ..).mpr ⟨other,m,by simp [opened],?_⟩,
    rfl,rfl,l.2.2.2.2.2.2.2,l.2.2.2.2.2.2.1,?_⟩
  · rw [recipient,o]
  · change discharge b (opened r m) x=_
    rw [discharge,part]
    cases w : seen b x.time m <;> simp [addressee,opened,target,last,w,recipient,o,d]

theorem extinguished {r m c a b x z} (h : onOld r m c a b x=some z) :
    z.balance=0 ↔ r.b.units≤x.what.units ∧ ∀ l ∈ b.letters, ¬Effective b.view m x.time l := by
  obtain ⟨⟨s,j⟩,_⟩ := (record ..).mp h
  have pos := (original j).2.2.2
  obtain ⟨_,_,_,_,n,_,k⟩ := formal h
  have w : (∀ l ∈ b.letters, ¬Effective b.view m x.time l) ↔ seen b x.time m=false := by
    rw [Bool.eq_false_iff,Ne,notified]; simp
  rw [w]
  cases f : seen b x.time m <;> simp [f] at k ⊢ <;> omega

theorem risk {r m c a b x z} (h : onOld r m c a b x=some z) :
    z.credited=0 ↔ priorLetter b x.time m=true := by
  obtain ⟨⟨s,j⟩,_,_,q,_,g,_⟩ := (record ..).mp h
  have pos := (original j).2.2.2
  have n := q.2.2.2
  have k := (formal h).2.2.2.2.2.2
  cases f : seen b x.time m with
  | true => simp [f] at g k; exact iff_of_true k g
  | false =>
    have w : priorLetter b x.time m≠true := fun u => by have v := noticed u; simp [f] at v
    simp [f] at k
    exact iff_of_false (by omega) w
end Dogma.Cession.Mail.Fiction
