import Dogma.SuretyNoticePart
import Dogma.SendThenReplyLegacy



set_option autoImplicit false
namespace Dogma.SuretyNoticePart
open Personal.NewParty Assumption.Protection Assumption.Protection.Backup
open SendThenReply Life.Surety

theorem serve_domain (h q t) (d : Domain h q) :
    Domain (h.serve t) q ↔ (Exact.sent h.course).through t = true := by
  constructor
  · exact fun a => a.2.1.2.2.1
  intro e
  obtain ⟨scope,⟨a,b,_,c⟩,post⟩ := d
  exact ⟨scope,⟨a,b,e,c⟩,post⟩


theorem unknown_stable (m r r' h q t) (d : Domain h q)
    (ord : (Exact.sent h.course).through t = true) (u : h.term = .unknown) :
    run m r h = run m r' (h.serve t) := by
  have d' := (serve_domain h q t d).mpr ord
  rw [at_account _ _ _ _ d,at_account _ _ _ _ d']
  have v : (h.serve t).term = .unknown := u
  simp only [evaluatePhase,u,v]
  rfl



theorem dispatch_stable (m w h q t) (d : Domain h q)
    (ord : (Exact.sent h.course).through t = true) :
    run m ⟨.dispatch,w⟩ h = run m ⟨.dispatch,w⟩ (h.serve t) := by
  have d' := (serve_domain h q t d).mpr ord
  rw [at_account _ _ _ _ d,at_account _ _ _ _ d']
  have s := SendThenReply.dispatch_stable m w h.course h.cut h.post
    h.papers.early h.papers.later t d.2.1 d'.2.1
  simp only [evaluatePhase,History.serve,History.course,History.cut,History.post] at s ⊢
  rw [s]
  rfl



def Same (m : Membership) (r : Rule) (h : History) (r' : Rule) (h' : History) : Prop :=
  (Approval m r h ↔ Approval m r' h') ∧
  (¬ Approval m r h → ((Gap r h ↔ Gap r' h') ∧ (¬ Gap r h → (Past r h ↔ Past r' h'))))

theorem compare_iff (m r r' h h' q) (d : Domain h q) (d' : Domain h' q)
    (k : h.term = .established) (k' : h'.term = .established) :
    run m r h = run m r' h' ↔ Same m r h r' h' := by
  rw [at_account _ _ _ _ d,at_account _ _ _ _ d',Option.some.injEq,Outcome.mk.injEq,
      and_iff_right rfl]
  constructor
  · intro eq
    have agree (y) : Reason m r h y ↔ Reason m r' h' y := by
      rw [← phase_iff _ _ _ _ _ d, ← phase_iff _ _ _ _ _ d',eq]
    have a := agree (.resolved .stays)
    have g := agree .needReceipt
    have p := agree (.resolved .gone)
    simp only [Reason,k,k'] at a g p
    refine ⟨a,fun n => ?_⟩
    have n' := mt a.mpr n
    have b : Gap r h ↔ Gap r' h' := by simpa [n,n'] using g
    exact ⟨b,fun j => by simpa [n,n',j,mt b.mpr j] using p⟩
  rintro ⟨a,b⟩
  have agree (y) : Reason m r h y ↔ Reason m r' h' y := by
    by_cases yes : Approval m r h
    · cases y with
      | resolved s => cases s <;> simp [Reason,k,k',yes,a.mp yes]
      | _ => simp [Reason,k,k',yes,a.mp yes]
    have n' := mt a.mpr yes
    obtain ⟨g,p⟩ := b yes
    by_cases miss : Gap r h
    · cases y with
      | resolved s => cases s <;> simp [Reason,k,k',yes,n',miss,g.mp miss]
      | _ => simp [Reason,k,k',yes,n',miss,g.mp miss]
    cases y with
    | resolved s => cases s <;> simp [Reason,k,k',yes,n',miss,mt g.mpr miss,p miss]
    | _ => simp [Reason,k,k',yes,n',miss,mt g.mpr miss]
  exact (phase_iff _ _ _ _ _ d).mpr ((agree _).mpr ((phase_iff _ _ _ _ _ d').mp rfl))

theorem receipt_difference_iff (m w h q t) (d : Domain h q)
    (ord : (Exact.sent h.course).through t = true) :
    run m ⟨.receipt,w⟩ h ≠ run m ⟨.receipt,w⟩ (h.serve t) ↔
      h.term = .established ∧ ¬ Same m ⟨.receipt,w⟩ h ⟨.receipt,w⟩ (h.serve t) := by
  cases k : h.term with
  | unknown => simp [unknown_stable m ⟨.receipt,w⟩ ⟨.receipt,w⟩ h q t d ord k]
  | established =>
    have d' := (serve_domain h q t d).mpr ord
    simp only [ne_eq,compare_iff _ _ _ _ _ _ d d' k k,true_and]

theorem clock_difference_iff (m w h q) (d : Domain h q) :
    run m ⟨.dispatch,w⟩ h ≠ run m ⟨.receipt,w⟩ h ↔
      h.term = .established ∧ ¬ Same m ⟨.dispatch,w⟩ h ⟨.receipt,w⟩ h := by
  cases k : h.term with
  | unknown =>
    rw [at_account _ _ _ _ d,at_account _ _ _ _ d]
    simp [evaluatePhase,k]
  | established => simp only [ne_eq,compare_iff _ _ _ _ _ _ d d k k,true_and]

theorem will_difference_iff (m b h q) (d : Domain h q) :
    run m ⟨b,.expression⟩ h ≠ run m ⟨b,.communication⟩ h ↔
      h.term = .established ∧ Approval m ⟨b,.expression⟩ h ∧
        ¬ Approval m ⟨b,.communication⟩ h := by
  cases k : h.term with
  | unknown =>
    rw [at_account _ _ _ _ d,at_account _ _ _ _ d]
    simp [evaluatePhase,k]
  | established =>
    simp only [ne_eq,compare_iff _ _ _ _ _ _ d d k k,true_and]
    have sub : Approval m ⟨b,.communication⟩ h → Approval m ⟨b,.expression⟩ h := by
      rintro (p|⟨a,i,t,_⟩)
      · exact .inl p
      exact .inr ⟨a,i,t,.inl rfl⟩
    have miss : Gap ⟨b,.communication⟩ h → Approval m ⟨b,.expression⟩ h := by
      rintro ⟨_,a,i,t,_⟩
      exact .inr ⟨a,i,t,.inl rfl⟩
    have clear : ¬ Gap ⟨b,.expression⟩ h := by simp [Gap,Missing]
    by_cases a : Approval m ⟨b,.expression⟩ h
    · simp [Same,a]
    simp [Same,a,mt sub a,mt miss a,clear,Past]




def Window (w : Effect) (h : History) (a : Exact.Answer) (t : Moment) : Prop :=
  t.earlier (Exact.whenGiven a) = true ∧ a.body.day ≤ t.day + h.course.notice.interval ∧
    (w = .expression ∨ ∃ z, h.receipts a = .reached h.file.security.ref.creditor z ∧
      z.through h.cut = true ∧ z.day ≤ t.day + h.course.notice.interval)

theorem one_act_iff (m r h a) (prior : ¬ Prior m h) (one : h.papers.later = [a])
    (valid : Daily.ForNew h.course a) (act : (Exact.whenGiven a).through h.cut = true) :
    Approval m r h ↔ Window r.effect h a (start r.start h.course) := by
  obtain ⟨i,j,k,b,c⟩ := valid
  change (Prior m h ∨ ∃ u ∈ h.papers.later, Timely r.start h.course h.cut u ∧
    Effective r h.course h.cut h.post u) ↔ _
  simp [prior,one,Timely,Effective,Window,i,j,k,b,c,act,History.post,mail,and_assoc]

private theorem no_gap (w h a) (one : h.papers.later = [a])
    (known : w = Effect.expression ∨ h.receipts a ≠ .unknown) :
    ¬ Gap ⟨.receipt,w⟩ h := by
  rintro ⟨e,x,i,miss⟩
  simp [one] at i
  subst x
  rcases known with rfl|n
  · contradiction
  exact n miss.2



theorem window_difference_iff (m w h q a t) (d : Domain h q)
    (ord : (Exact.sent h.course).through t = true) (k : h.term = .established)
    (prior : ¬ Prior m h) (one : h.papers.later = [a])
    (valid : Daily.ForNew h.course a) (act : (Exact.whenGiven a).through h.cut = true)
    (known : w = Effect.expression ∨ h.receipts a ≠ .unknown)
    (past : (Exact.served h.course).day + h.course.notice.interval < h.cut.day)
    (past' : t.day + h.course.notice.interval < h.cut.day) :
    run m ⟨.receipt,w⟩ h ≠ run m ⟨.receipt,w⟩ (h.serve t) ↔
      ¬ (Window w h a (Exact.served h.course) ↔ Window w h a t) := by
  have left := one_act_iff m ⟨.receipt,w⟩ h a prior one valid act
  have right : Approval m ⟨.receipt,w⟩ (h.serve t) ↔ Window w h a t :=
    one_act_iff m ⟨.receipt,w⟩ (h.serve t) a prior one valid act
  have p : Past ⟨.receipt,w⟩ h := past
  have p' : Past ⟨.receipt,w⟩ (h.serve t) := past'
  rw [receipt_difference_iff _ _ _ _ _ d ord]
  simp [Same,k,p,p',no_gap w h a one known,no_gap w (h.serve t) a one known,
    left,right,start]




theorem crosses_iff (w h a u t) (order : Moment.through u t = true)
    (day : a.body.day ≤ u.day + h.course.notice.interval)
    (will : w = Effect.expression ∨ ∃ z, h.receipts a = .reached h.file.security.ref.creditor z ∧
      z.through h.cut = true ∧ z.day ≤ u.day + h.course.notice.interval) :
    (¬ (Window w h a u ↔ Window w h a t)) ↔
      u.earlier (Exact.whenGiven a) = true ∧ (Exact.whenGiven a).through t = true := by
  rw [Moment.through_iff] at order
  have day' : a.body.day ≤ t.day + h.course.notice.interval := by omega
  have will' : w = Effect.expression ∨ ∃ z, h.receipts a = .reached h.file.security.ref.creditor z ∧
      z.through h.cut = true ∧ z.day ≤ t.day + h.course.notice.interval := by
    rcases will with e|⟨z,i,c,b⟩
    · exact .inl e
    exact .inr ⟨z,i,c,by omega⟩
  simp only [Window,day,day',will,will',and_true]
  simp only [Moment.before_iff,Moment.through_iff]
  omega

end Dogma.SuretyNoticePart
