import Dogma.CessionBalanceEntry
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace Dogma.Cession.Bank.Remainder
open Mail Mail.WithoutLetter

def convey (x : Placement) : Item Action :=
  ⟨x.m.id,x.m.deal,x.m.date,.pass x.m (.agreement x.bargain) (allowed x)⟩

def moveCash (e : Item Delivery) : Item Action := ⟨e.uid,e.deal,e.time,.pay e.what⟩

def journal (f : File) (e : Item Delivery) : Case :=
  ⟨f.rights.r,f.box,f.now,[convey f.rights,moveCash e],f.complete⟩

theorem firstStep (x t s b) (h : place x t=some s) (full : s.prior.b.units=0) :
    next b (beginAt x.r) (convey x)=some (ledger x s) := by
  obtain ⟨_,_,_,_,_,_,m,z⟩ := (place_iff ..).mp h
  change Matches x.r x.m at m
  have same : x.m.date.through x.m.date=true := by simp [Moment.through]
  have pass : transfer (beginAt x.r) x.m (.agreement x.bargain) (allowed x)=some (ledger x s) := by
    refine (step_iff ..).mpr ⟨s,⟨⟨x.m.date,rfl,same,same⟩,same,m,z⟩,full,?_⟩
    simp [ledger,beginAt,m.2.2.2.1]
  simp [Mail.next,convey,beginAt,m.1] at pass ⊢
  exact pass

theorem usablePayment (x t s b i p e)
    (h : place x t=some s) (paid : credit x i p t=some e)
    (ready : unresolved b e.time [x.m] (p.number==x.current)=false) :
    next b (ledger x s) (moveCash e)=some (consume b (ledger x s) e) := by
  obtain ⟨_,_,_,_,_,_,m,_,_,_,_,_,split⟩ := (place_iff ..).mp h
  change Matches x.r x.m at m
  have deal : s.acquired.b.deal=x.m.deal := by rw [split.2.1]; exact m.1
  obtain ⟨_,person,own,rfl⟩ := (credited_iff ..).mp paid
  have clean : uncertain b (ledger x s) p.booked person=false := by
    apply (determined ..).mpr
    refine ⟨((readiness ..).mp ready).1,?_⟩
    rcases ((readiness ..).mp ready).2 with eq|prev
    · apply Or.inl
      have different := (place_iff ..).mp h |>.2.2.1
      have matchNo := eq_of_beq eq
      rw [matchNo,owner,if_neg (Ne.symm different),if_pos rfl] at own
      exact (Option.some.inj own).symm.trans (parts _ _ _ h).2.2.1.symm
    · apply Or.inr; intro k admissible
      have q := (readiness b p.booked [x.m] false).mpr ⟨((readiness ..).mp ready).1,.inr prev⟩
      simp only [ledger]
      rw [fixedTarget b k p.booked [x.m] x.m.old admissible q]
  have pair : (ledger x s).current.b.deal=x.m.deal := deal
  simp only [Mail.next,moveCash,pair,bne_self_eq_false,clean,Bool.false_eq_true,if_false]

theorem course (f e s)
    (h : place f.rights f.now=some s) (full : s.prior.b.units=0)
    (paid : credit f.rights f.order f.payment f.now=some e)
    (ready : unresolved f.box e.time [f.rights.m] (f.payment.number==f.rights.current)=false) :
    Mail.review f.rights.r f.box f.now (journal f e).moves=
      some (consume f.box (ledger f.rights s) e) := by
  have paidCopy := paid
  obtain ⟨ok,a,_,rfl⟩ := (credited_iff ..).mp paidCopy
  obtain ⟨_,_,_,first,_,_,_,_,id,_,_,_,_,_,last,past,_⟩ := (booked_iff ..).mp ok
  have before : f.rights.m.date.earlier f.payment.booked=true := by
    simp only [Moment.before_iff,Moment.through_iff] at first last ⊢
    omega
  have past0 : f.rights.m.date.through f.now=true := (place_iff ..).mp h |>.2.2.2.2.2.1
  have k := usablePayment _ _ _ _ _ _ _ h paid ready
  have j := firstStep _ _ _ f.box h full
  let e : Item Delivery := ⟨f.payment.id,f.rights.m.deal,f.payment.booked,
    ⟨f.rights.m.key,f.payment.fromParty,a,.money f.payment.unit,f.payment.amount⟩⟩
  have ord : Trace.ordered [convey f.rights,moveCash e]=true := by
    simp [Trace.ordered,moveCash,convey,e,before,Ne.symm id]
  have through1 : (convey f.rights).time.through f.now=true := past0
  have through2 : (moveCash e).time.through f.now=true := past
  change Mail.review _ _ _ [convey f.rights,moveCash e]=some (consume _ _ e)
  simp only [Mail.review,List.filter_cons,through1,through2,List.filter_nil,if_true,ord,
    Mail.run,j,Option.some_bind,k]




theorem linked (f z w a) (h : showAt f .specified=some z) (full : z.retained=0)
    (known : z.asOfNow=.decided w a) :
    ∃ e y, credit f.rights f.order f.payment f.now=some e ∧
      WithoutLetter.inspect (journal f e)=some y ∧ y.move=f.rights.m ∧
      y.course.current.b.units=z.assigned ∧ y.mayWithhold=w ∧
      y.onLetter.map (·.byAuthor)=a ∧
      y.course.toHolder+y.course.toOthers=z.newPaid ∧ y.course.ineffective=z.unapplied := by
  obtain ⟨positive,complete,dates,_⟩ := (current _ _ _ _ h).mp known
  obtain ⟨u,l,d,q,rfl⟩ := (show_iff ..).mp h
  unfold direct at d
  obtain ⟨s,e,j,k,rfl⟩ := (examine_iff ..).mp d
  simp only [report] at q
  split at q
  · contradiction
  rename_i ready
  cases q
  have valid := course f e s j full k (Bool.eq_false_iff.mpr ready)
  let st := consume f.box (ledger f.rights s) e
  let r := answer (journal f e) st f.rights.m
  have present : DueTo (journal f e) st f.rights.m := by
    apply (actual ..).mpr
    refine ⟨valid,rfl,complete,positive,?_⟩
    have ok := (sequence_iff ..).mpr dates
    simpa [st,consume,ledger,datesIn,journal] using ok
  have checked : WithoutLetter.inspect (journal f e)=some r :=
    (inspect_iff ..).mpr ⟨present,rfl⟩
  have agree := Defence.decided.inj ((history _ _ checked).symm.trans known)
  refine ⟨e,r,k,checked,rfl,rfl,agree.1,agree.2,?_,?_⟩
  · simp only [r,answer,st,consume,ledger,entry,describe,Nat.zero_add]
    split <;> simp
  · exact Nat.zero_add _

end Dogma.Cession.Bank.Remainder
