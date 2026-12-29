import Dogma.RelieveOptionsMotive



set_option autoImplicit false
namespace Dogma.Redress.Cap.Relieve.OnlyPenalty

private def filed (h : Case) (empty : Evidence) :=
  let x := h.file
  let b := principal h
  empty==Evidence.yes && Intent.agrees x && Intent.blame x==some .intent &&
  (Intent.live x).breach==x.entry.incident && !h.losses && h.penalty.isSome &&
  x.loss.units==0 && full x.entry==0 && x.loss.deal==b.deal &&
  x.loss.obligation==b.key && x.loss.responsibleFor==b.debtor &&
  h.actor==b.creditor && ready h

def RecordOK (h : Case) :=
  Linked h ∧ (parties (principal h) h.file.terms=true ∧
    h.file.terms.signed.through h.file.cut=true ∧ h.file.terms.signed≠event h) ∧
  Intent.blame h.file=some .intent ∧ (Intent.live h.file).breach=h.file.entry.incident ∧
  h.losses=false ∧ h.penalty.isSome=true ∧ h.file.loss.units=0 ∧ full h.file.entry=0 ∧
  h.file.loss.deal=(principal h).deal ∧ h.file.loss.obligation=(principal h).key ∧
  h.file.loss.responsibleFor=(principal h).debtor ∧ h.actor=(principal h).creditor

private theorem filed_iff (h e) : filed h e=true ↔ e=.yes ∧ RecordOK h := by
  simp only [filed,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',linked_iff,
    Intent.agrees,bne_iff_ne,RecordOK,principal,event]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩
    exact ⟨z,m,⟨a.1.1,a.1.2,a.2⟩,b,c,d,e,f,g,i,j,k,l⟩
  · rintro ⟨z,m,⟨u,v,w⟩,b,c,d,e,f,g,i,j,k,l⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨z,⟨⟨u,v⟩,w⟩⟩,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩,j⟩,k⟩,l⟩,m⟩



def actual (h : Case) :=
  let i := issue h.file.docket h.file.entry
  Injury.Selection.live i && i.suitable

def Actual (h : Case) : Prop :=
  let b := principal h
  let k := h.file.entry.incident.kind
  b.debtor ≠ b.creditor ∧ 0 < b.units ∧
    ((b.conduct=.doAct ∧ (k=.missing ∨ k=.defective)) ∨
      (b.conduct=.abstain ∧ k=.forbidden))

theorem actual_iff (h) : actual h=true ↔ Actual h := by
  simp only [actual,Actual,Injury.Selection.live,Injury.Selection.suitable_iff,
    Bool.and_eq_true,bne_iff_ne,decide_eq_true_eq,issue,principal,and_assoc]

def verified (h : Case) (empty : Evidence) := filed h empty && actual h
def Sound (h : Case) := RecordOK h ∧ Actual h

theorem verified_iff (h e) : verified h e=true ↔ e=.yes ∧ Sound h := by
  rw [verified,Bool.and_eq_true,filed_iff,actual_iff,and_assoc]
  rfl

theorem order (h) (ok : Sound h) :
    (h.file.terms.signed.earlier (event h) = false ↔
      (event h).earlier h.file.terms.signed = true) := by
  have ne : h.file.terms.signed ≠ event h := ok.1.2.1.2.2
  rcases Moment.total h.file.terms.signed (event h) with a|a|a
  · rw [a, Moment.before_iff]
    rw [Moment.before_iff] at a
    simp
    omega
  · contradiction
  rw [a,← Bool.not_eq_true,Moment.before_iff]
  rw [Moment.before_iff] at a
  simp
  omega


theorem fineAmount (h) (ok : Sound h) (n : Nat) :
    Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) n ↔
    (if signedFor h && h.penalty.isSome && h.file.terms.intent &&
        !void401 h.file.entry h.file.terms && !h.file.terms.otherBar && !h.fineBar
      then min (charge h) (h.penalty.getD 0) else charge h) = n := by
  apply amount_iff
  have z := order h ok
  unfold event at z
  have parties' : parties h.file.entry.incident.debt h.file.terms=true := ok.1.2.1.1
  simp only [MayLimitFine,Later,event,Bool.and_eq_true,Bool.not_eq_true',
    signed_iff,void401,parties',true_and]
  cases h.file.terms.intent <;> simp [z,and_assoc,and_comm,and_left_comm]


def resolve (h : Case) (p : Nature.Policy) : Outcome :=
  let use := signedFor h
  let prior := void401 h.file.entry h.file.terms
  let applies := use && h.penalty.isSome && h.file.terms.intent &&
    !prior && !h.file.terms.otherBar && !h.fineBar
  ⟨0,if applies then min (charge h) (h.penalty.getD 0) else charge h,
    Nature.admits p h.suit h.file.cut,false,use && prior⟩

def run (h : Case) (empty : Evidence) (p : Nature.Policy) :=
  if verified h empty then some (resolve h p) else none

theorem result (h e p o) :
    run h e p=some o ↔ e=.yes ∧ Sound h ∧ o.damages=0 ∧
      Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) o.fine ∧
      (o.inKind=true ↔ Nature.Eligible p h.suit h.file.cut) ∧
      o.by400=false ∧ (o.by401=true ↔ Prior401 h) := by
  cases a : verified h e with
  | false => simp [run,a,show ¬(e=.yes ∧ Sound h) from mt (verified_iff ..).mpr (by simp [a]),←and_assoc]
  | true =>
    obtain ⟨rfl,b⟩ := (verified_iff ..).mp a
    have eq : (signedFor h && void401 h.file.entry h.file.terms)=true ↔ Prior401 h := by
      have m := b.1.2.2.2.2.2.1
      have done : parties h.file.entry.incident.debt h.file.terms=true := b.1.2.1.1
      simp [Prior401,signed_iff,void401,m,event,done,and_assoc]
    cases o
    simp only [run,a,if_true,Option.some.injEq,true_and,b,fineAmount _ b,
      mark _ _ _ (Nature.admits_iff p h.suit h.file.cut),mark _ _ _ eq,resolve,Outcome.mk.injEq]
    constructor
    · rintro ⟨d,f,n,u,k⟩
      exact ⟨d.symm,f,n,u.symm,k⟩
    · rintro ⟨d,f,n,u,k⟩
      exact ⟨d.symm,f,n,u.symm,k⟩

def inspect (h : Case) (empty : Evidence) (r : Reach) (v : Intent.Severance) (p : Nature.Policy) :=
  if h.file.loss.units=0 then run h empty p else
    if empty=.yes ∨ empty=.conflict then none else evaluate h r v p

theorem unchanged (h r v p o) (a : evaluate h r v p=some o) :
    inspect h .no r v p=some o ∧ inspect h .unknown r v p=some o := by
  obtain ⟨_,_,_,_,_,_,_,i,_⟩ := ((evaluate_iff ..).mp a).1.1
  have n := Nat.ne_of_gt i.2.2.2.2.2.2.2
  simp [inspect,n,a]

end Dogma.Redress.Cap.Relieve.OnlyPenalty
