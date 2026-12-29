import Dogma.TermRevision


set_option autoImplicit false
namespace Dogma.Unilateral.TermRevision
open Fees.Terms

def File.log (x : File) := atCut x.account
def File.cs (x : File) := visible x.account.day x.events




def Bound (x : File) :=
  ∀ e ∈ x.log.notice, e.deal = x.q.c.deal → e.what = required x.q → e = x.letter.notice

def Later {α : Type} (x : File) (es : List (Item α)) :=
  ∀ e ∈ es, x.signed.uid ≠ e.uid ∧ x.signed.time.earlier e.time = true

def Apart {α β : Type} (es : List (Item α)) (fs : List (Item β)) :=
  ∀ e ∈ es, ∀ f ∈ fs, e.uid ≠ f.uid

def History (x : File) :=
  x.signed.time.through x.account.day = true ∧
  Later x x.cs ∧ Later x x.log.notice ∧ Later x x.log.paid ∧
  Trace.Admissible x.cs ∧ Trace.Admissible x.log.notice ∧ Trace.Admissible x.log.paid ∧
  Apart x.cs x.log.notice ∧ Apart x.cs x.log.paid ∧ Apart x.log.notice x.log.paid

def Triggered (x : File) :=
  ∀ k, x.p.current.trigger = some k →
    ∃ a ∈ x.cs, a.deal = x.q.c.deal ∧ a.what = (x.q.c.first.id,k) ∧
      a.time.earlier x.letter.notice.time = true

def Served (x : File) :=
  let e := x.letter.notice
  x.account.waitFor = x.p.lag ∧ x.account.properLag = true ∧
  e.deal = x.q.c.deal ∧ e.what = required x.q ∧
  (x.q.prior = false ∨ e.time.earlier x.account.day = true) ∧
  (matures e.time x.p.lag).through x.account.day = true

def Facts (x : File) :=
  x.letter.notice ∈ x.log.notice ∧ History x ∧ Triggered x ∧ Served x


def later {α : Type} (x : File) (es : List (Item α)) :=
  es.all fun e => x.signed.uid != e.uid && x.signed.time.earlier e.time

def validLog (x : File) :=
  let b := x.log
  x.signed.time.through b.day && later x x.cs && later x b.notice && later x b.paid &&
  Trace.ordered x.cs && Trace.ordered b.notice && Trace.ordered b.paid &&
  EventKeys.disjoint x.cs b.notice && EventKeys.disjoint x.cs b.paid &&
  EventKeys.disjoint b.notice b.paid

theorem validLog_iff (x) : validLog x = true ↔ History x := by
  simp only [validLog,later,History,Later,Apart,Bool.and_eq_true,List.all_eq_true,bne_iff_ne,
    Trace.ordered_iff,EventKeys.disjoint_iff,and_assoc]
  rfl

def occurred (x : File) :=
  match x.p.current.trigger with
  | none => true
  | some k => x.cs.any fun a =>
      a.deal == x.q.c.deal && a.what == (x.q.c.first.id,k) &&
      a.time.earlier x.letter.notice.time

theorem occurred_iff (x) : occurred x = true ↔ Triggered x := by
  cases h : x.p.current.trigger <;> simp [occurred,Triggered,h,List.any_eq_true,and_assoc]

def ready (x : File) :=
  decide (x.letter.notice ∈ x.log.notice) && validLog x && occurred x &&
  x.account.waitFor == x.p.lag &&
  exercise .notAll x.q [x.letter.notice] x.p.lag x.account.properLag x.account.day

theorem ready_iff (v x) (h : Mandate v x) : ready x = true ↔ Facts x := by
  have pow : ∃ g, Power .notAll x.q g := ⟨_,h.2.2.2.2.1⟩
  simp [ready,Facts,validLog_iff,occurred_iff,exercise_iff,Served,pow,and_assoc]



def text (p : Pact) (f : Fee) : Text :=
  ⟨p.sides,.alter,p.prior,p.current.trigger,p.lag,f,none⟩

def document (x : File) (f : Fee) : Item Signatures :=
  let d := x.signed
  let project := fun (w : Person × Pact) => (w.1, text w.2 f)
  ⟨d.uid,d.deal,d.time,⟨project d.what.1,project d.what.2⟩⟩

def old (s : Scope) (x : File) (f : Fee) :=
  assess s x.q (text x.p f) (document x f) x.events x.account

theorem projected (v s x f) (h : Mandate v x) :
    ratified s x.q (text x.p f) (document x f) = true ↔ Admitted .notAll s x.q f := by
  obtain ⟨⟨d,c,l,r,_⟩,_,a,b,_⟩ := h
  rw [agreed]
  simp only [document,l,r]
  simp [text,d,c,a,b]

theorem sameHistory (x f) : sound (document x f) x.cs x.log = true ↔ History x :=
  validLog_iff x

theorem sameEvent (v s x f) (h : Mandate v x) (ok : Admitted .notAll s x.q f) :
    met (text x.p f) x.cs x.letter.notice = true ↔ Triggered x := by
  rw [before]
  simp only [text,Triggered,h.1.2.1,ok.2.2.2.2.1]



def Balance (x : File) (f : Fee) (m : Measure) :=
  ∃ n, Received (obligation f) x.account.day x.log.paid n ∧
    m.effect = (if f.when = .onExit ∨ f.amount ≤ n then some Act.alter else none) ∧
    m.short = f.amount - n ∧ m.excess = n - f.amount

def Accounting (f : Fee) (n : Nat) (z : Statement) :=
  (z.effective = true ↔ f.when = .onExit ∨ f.amount ≤ n) ∧
  z.remaining = f.amount - n ∧ z.returnedForReview = n - f.amount

theorem balance_iff (x f m) :
    Balance x f m ↔ ∃ z, (∃ n, Received (obligation f) x.account.day x.log.paid n ∧
      Accounting f n z) ∧ m = reflect .alter z := by
  constructor
  · rintro ⟨n,t,e,r,u⟩
    refine ⟨compute f.when f.amount n,⟨n,t,(statement_iff ..).mp rfl⟩,?_⟩
    have a := (statement_iff f.when f.amount n _).mp rfl
    obtain ⟨_,_,_⟩ := m
    simp only [reflect,a.1,a.2.1,a.2.2,Measure.mk.injEq]
    exact ⟨e,r,u⟩
  · rintro ⟨z,⟨n,t,a,b,c⟩,rfl⟩
    exact ⟨n,t,by simp only [reflect,a],b,c⟩



theorem old_iff (v s x f m) (h : Mandate v x) (link : Bound x ∨ Facts x) :
    old s x f = some m ↔ Admitted .notAll s x.q f ∧ Facts x ∧ Balance x f m := by
  rw [old, Fees.Terms.ledger]
  change (ratified s x.q (text x.p f) (document x f) = true ∧
    x.account.waitFor = x.p.lag ∧ sound (document x f) x.cs x.log = true ∧
    resolveFee .notAll s x.q f (limited (text x.p f) x.cs x.log) = some m) ↔ _
  rw [projected v s x f h,sameHistory,measure_iff,balance_iff]
  constructor
  · rintro ⟨ok,w,hist,_,z,run,r⟩
    obtain ⟨_,_,_,g,⟨e,u,d,k,t,j⟩,n⟩ := (charges_iff ..).mp run
    rw [h.2.2.1] at r
    refine ⟨ok,?_,z,n,r⟩
    rcases link with one|facts
    · obtain ⟨em,tri⟩ := List.mem_filter.mp u
      have eq := one e em d k
      subst e
      change (matures x.letter.notice.time x.account.waitFor).through x.account.day = true at j
      rw [w] at j
      exact ⟨em,hist,(sameEvent v s x f h ok).mp tri,w,g,d,k,t,j⟩
    · exact facts
  · rintro ⟨ok,⟨em,hist,tri,w,g,d,k,t,j⟩,z,n,r⟩
    obtain ⟨_,_,_,_,_,ord,paid,_,_,apart⟩ := id hist
    refine ⟨ok,w,hist,fun e he p hp => apart e (List.mem_filter.mp he).1 p hp,z,
      (charges_iff ..).mpr ?_,by rw [h.2.2.1]; exact r⟩
    refine ⟨ok,paid,Trace.ordered_subset ord _,g,⟨x.letter.notice,
      List.mem_filter.mpr ⟨em,(sameEvent v s x f h ok).mpr tri⟩,d,k,t,?_⟩,n⟩
    change (matures _ x.account.waitFor).through x.account.day = true
    rw [w]
    exact j



theorem witness (x) (h : Facts x) :
    x.letter.notice ∈ x.account.notice ∧
    x.signed.time.earlier x.letter.notice.time = true ∧
    (matures x.letter.notice.time x.p.lag).through x.account.day = true ∧
    ∀ k, x.p.current.trigger = some k →
      ∃ e ∈ x.events, e.deal = x.q.c.deal ∧ e.what = (x.q.c.first.id,k) ∧
        x.signed.time.earlier e.time = true ∧ e.time.earlier x.letter.notice.time = true := by
  obtain ⟨mem,⟨_,events,mail,_⟩,tri,_,_,_,_,_,due⟩ := h
  refine ⟨(List.mem_filter.mp mem).1,(mail _ mem).2,due,?_⟩
  intro k eq
  obtain ⟨e,u,d,a,t⟩ := tri k eq
  exact ⟨e,(List.mem_filter.mp u).1,d,a,(events _ u).2,t⟩

end Dogma.Unilateral.TermRevision
