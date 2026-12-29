import Dogma.SeparateReasonsTable
import Dogma.NoticeLedgerCash



set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

namespace Dogma.ReceiptEvidence
open Life Life.Ledger Mixed Revision Integrated
open Repeat Repeat.Common Repeat.Immediate Repeat.Immediate.SeriesLink
open Inbox Inbox.Bases RefundDoubt RefundDoubt.Other RefundDoubt.Other.Linked
open NoticeLedger (File Copy Letter entries facts)



def Closed (c : Copy) := c.scope.exhaustive = .yes ∨ c.denies = true
def closed (c : Copy) := c.scope.exhaustive == .yes || c.denies

theorem closed_iff (c) : closed c = true ↔ Closed c := by
  simp [closed, Closed]



theorem exactRows {f : NoticeLedger.File} {xs : List Letter} (a : NoticeLedger.Valid f)
    (w : NoticeLedger.Compatible f xs) (v : Trigger) (h : Closed (f.copy v)) (x) :
    x ∈ entries v xs ↔ x ∈ (f.copy v).rows := by
  rcases h with seal | denial
  · exact NoticeLedger.exactRows a w v seal x
  have e := (a.2 v).2.2.2.2.1 denial
  rw [(w.2 v).2.1 denial]
  exact ⟨by simp,fun k => e ▸ (a.2 v).2.2.2.1 _ k⟩

theorem absence_iff {f : NoticeLedger.File} (a : NoticeLedger.Valid f) (v : Trigger) :
    (facts f v).occurred = .no ↔
    (f.copy v).denies = true ∨
      ((f.copy v).scope.exhaustive = .yes ∧ (f.copy v).papers = []) := by
  rw [NoticeLedger.facts, (NoticeLedger.occurrence_iff ..).2.1]
  constructor
  · rintro ⟨empty,d|seal⟩
    · exact .inl d
    right
    refine ⟨seal,?_⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have hit := (a.2 v).2.2.2.1 _ (List.mem_map_of_mem NoticeLedger.Paper.entry hp)
    rw [empty] at hit
    contradiction
  · rintro (d|⟨seal,e⟩)
    · exact ⟨(a.2 v).2.2.2.2.1 d,.inl d⟩
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_,.inr seal⟩
    intro x hx
    have hit := ((NoticeLedger.closed (a.2 v) seal).2 x).mp hx
    simp [NoticeLedger.Copy.rows,e] at hit





def Enough (f : NoticeLedger.File) (q : Question) :=
  Closed f.incoming ∧
  (full f.raw = true ∨ (f.raw.scope q.plan.notice.trigger).expired = .yes) ∧
  (q.plan.notice.trigger = .delivery ∨ Closed f.outgoing ∨
    (q.basis ≠ .atExpense ∧ f.raw.outcome .dispatch = .performed))

def enough (f : NoticeLedger.File) (q : Question) :=
  closed f.incoming &&
  (full f.raw || (f.raw.scope q.plan.notice.trigger).expired == .yes) &&
  (q.plan.notice.trigger == .delivery || closed f.outgoing ||
    (q.basis != .atExpense && f.raw.outcome .dispatch == .performed))

theorem enough_iff (f q) : enough f q = true ↔ Enough f q := by
  simp [enough,Enough,closed_iff,and_assoc,or_assoc]

theorem delivery_iff {f : NoticeLedger.File} {q : Question} (t : q.plan.notice.trigger = .delivery)
    (e : f.incoming.scope.expired = .yes) :
    Enough f q ↔ f.incoming.scope.exhaustive = .yes ∨ f.incoming.denies = true := by
  simp [Enough,t,Packet.scope,NoticeLedger.File.raw,NoticeLedger.File.packet,e,Closed]

theorem dispatch_iff {f : NoticeLedger.File} {q : Question} (t : q.plan.notice.trigger = .dispatch)
    (e : f.outgoing.scope.expired = .yes) (d : Closed f.incoming) :
    Enough f q ↔ Closed f.outgoing ∨
      (q.basis ≠ .atExpense ∧ f.raw.outcome .dispatch = .performed) := by
  simp only [Enough,t,d, true_and]
  have a : (f.raw.scope .dispatch).expired = .yes := e
  simp [a]

def Compatible (i : Request) (s : Packet) (q : Question) :=
  OneCut i s ∧ ∀ j ∈ NoticeLog.keys q, ∃ e,
    NoticeLog.rows i j = [e] ∧ NoticeLog.Compatible i s e

def accepts (i : Request) (f : NoticeLedger.File) (q : Question) :=
  NoticeLedger.audit f && enough f q && simultaneous i f.raw &&
    (NoticeLog.keys q).all (NoticeLog.sound i f.raw)

theorem accepts_iff (i f q) :
    accepts i f q = true ↔ NoticeLedger.Valid f ∧ Enough f q ∧ Compatible i f.raw q := by
  have row (j) : NoticeLog.sound i f.raw j = true ↔
      ∃ e, NoticeLog.rows i j = [e] ∧ NoticeLog.Compatible i f.raw e := by
    unfold NoticeLog.sound
    cases NoticeLog.rows i j with
    | nil => simp
    | cons e es => cases es <;> simp [NoticeLog.agrees_iff]
  simp only [accepts,Compatible,Bool.and_eq_true,List.all_eq_true,row,NoticeLedger.audit_iff,
    enough_iff,simultaneous_iff,and_assoc]



theorem expense {i : Request} {s : Packet} {q : Question} (h : Compatible i s q)
    {j} (m : j ∈ NoticeLog.keys q) :
    ∃ e, e ∈ i.input.story.raw.events ∧ e.id = j ∧ NoticeLog.Compatible i s e ∧
      (NoticeLog.notice (NoticeLog.complete i s q) e).knewOtherwise =
        (NoticeLog.notice i e).knewOtherwise ∧
      ((NoticeLog.notice (NoticeLog.complete i s q) e).notifiedBefore = some true ↔
        NoticeLog.ReceivedFirst s e) ∧
      ((NoticeLog.notice (NoticeLog.complete i s q) e).notifiedBefore = some false ↔
        ¬ NoticeLog.ReceivedFirst s e) :=
  NoticeLog.found i (Channel.minimal s) q j ⟨rfl,rfl,h⟩ m



def calculate (mode : Linked.Mode) (v : Bases.Reading) (i : Request) (s : Packet) (q : Question) := do
  let k := NoticeLog.complete i s q
  let b ← frame .separate k s q
  if b.book.planIssues.isEmpty then
    Other.agree (options s) (LocalReasons.atLetters mode v k s q b)
  else none

def run (mode : Linked.Mode) (v : Bases.Reading) (i : Request) (f : NoticeLedger.File) (q : Question) :=
  if accepts i f q then calculate mode v i f.raw q else none

def Consensus (mode : Linked.Mode) (v : Bases.Reading) (k : Request) (s : Packet) (q : Question)
    (z : List RefundDoubt.Position) :=
  ∃ b, Ready .separate k s q b ∧ SecondLook.Coherent k b.book ∧
    (∃ ys, Admissible s ys) ∧ ∀ ys, Admissible s ys →
    (∃ xs, IndependentFacts.Possible v s q b ys xs) ∧
    ∀ xs, IndependentFacts.Possible v s q b ys xs →
      LocalReasons.Allowed mode v k s q b ys xs ∧ Other.table s q ⟨b,ys,xs⟩ = z

theorem calculate_iff (mode v i s q z) :
    calculate mode v i s q = some z ↔ Consensus mode v (NoticeLog.complete i s q) s q z := by
  simp only [calculate,bind,Option.bind_eq_some,Consensus,←frame_iff]
  apply exists_congr
  intro b
  apply and_congr_right
  intro h
  have p := SecondLook.plan (SecondLook.primary ((frame_iff ..).mp h))
  have nil (a : List PlanCheck.Issue) : a.isEmpty = true ↔ a=[] := by
    cases a <;> simp [List.isEmpty]
  rw [← p,← nil]
  cases b.book.planIssues.isEmpty <;>
    simp [Other.agree_iff,options_iff,LocalReasons.atLetters_iff]

theorem run_iff (mode v i f q z) :
    run mode v i f q = some z ↔
      NoticeLedger.Valid f ∧ Enough f q ∧ Compatible i f.raw q ∧
      Consensus mode v (NoticeLog.complete i f.raw q) f.raw q z := by
  rw [← and_assoc, ← and_assoc, and_assoc (a := NoticeLedger.Valid f), ← accepts_iff]
  cases h : accepts i f q <;> simp [run,h,calculate_iff]

theorem old {f : NoticeLedger.File} (a : NoticeLedger.Valid f) (h : full f.raw = true)
    (mode v i q) : run mode v i f q = LocalReasons.fromList mode v i f.raw q := by
  have d : f.incoming.scope.exhaustive = .yes :=
    (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp h).2
  have p : f.outgoing.scope.exhaustive = .yes :=
    (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp h).1
  have e : Enough f q := ⟨Or.inl d,Or.inl h,Or.inr (Or.inl (Or.inl p))⟩
  simp [run,accepts,NoticeLedger.audit_iff,a,enough_iff,e,LocalReasons.fromList,
    NoticeLog.admits,calculate,LocalReasons.check,h]

private theorem sameLists (v : Bases.Reading) (s t : Packet) (q : Question)
    (l : Pair.Letter) (e : (s.scope q.plan.notice.trigger).expired =
      (t.scope q.plan.notice.trigger).expired) :
    IndependentFacts.possibilities v s q l = IndependentFacts.possibilities v t q l ∧
    Bases.choose v s q l = Bases.choose v t q l := by
  have g : SeriesLink.gate s q l = SeriesLink.gate t q l := by simp only [SeriesLink.gate,SeriesLink.missed,e]
  have eq : Bases.make v s q l = Bases.make v t q l := by
    funext h w
    simp only [Bases.make,g]
  constructor <;> funext hs <;> induction hs with
  | nil => rfl
  | cons h hs ih =>
    first
    | simp only [IndependentFacts.possibilities,IndependentFacts.initial,eq,ih]
    | simp only [Bases.choose,Bases.candidates,eq,ih]

private theorem sameLetters (mode v i) (s t : Packet) (q : Question) (d u z)
    (cut : s.asOf = t.asOf)
    (expiry : (s.scope q.plan.notice.trigger).expired = (t.scope q.plan.notice.trigger).expired) :
    LocalReasons.atLetters mode v i s q ⟨d,z,answer u s⟩ =
    LocalReasons.atLetters mode v i t q ⟨d,z,answer u t⟩ := by
  funext ys
  have p := sameLists v s t q (digest t.asOf ys) expiry
  simp only [LocalReasons.atLetters,IndependentFacts.priorCases,LocalReasons.allowed,
    Bases.enumerate,cut,p.1,p.2]
  obtain ⟨a,⟨_,_⟩,⟨_,_⟩,_⟩ := s
  obtain ⟨b,⟨_,_⟩,⟨_,_⟩,_⟩ := t
  cases cut
  obtain ⟨n,cs,⟨⟨tr,test⟩,el,rule⟩,unit,basis⟩ := q
  cases tr <;> cases expiry <;> rfl

private theorem bindKeep {α β : Type} {ok : Bool} {x y : α} {g h : α → Option β}
    (equal : g x = h y) : (keep ok x).bind g = (keep ok y).bind h := by
  cases ok
  · rfl
  · exact equal



theorem sameCalculation (mode v i) (s t : Packet) (q : Question)
    (cut : s.asOf = t.asOf) (mail : s.mail = t.mail)
    (expiry : (s.scope q.plan.notice.trigger).expired = (t.scope q.plan.notice.trigger).expired) :
    calculate mode v i s q = calculate mode v i t q := by
  obtain ⟨d,a,b,ms⟩ := s
  obtain ⟨d',a',b',ms'⟩ := t
  cases cut
  cases mail
  let s : Packet := ⟨d,a,b,ms⟩
  let t : Packet := ⟨d,a',b',ms⟩
  let k := NoticeLog.complete i s q
  simp only [calculate,frame,bind,Option.bind_assoc]
  apply congrArg (Option.bind (ledger .separate k))
  funext j
  apply congrArg (Option.bind (duty j.2 q.discharge))
  funext u
  apply bindKeep
  exact congrArg (fun g => if j.2.planIssues.isEmpty then Other.agree (options s) g else none)
    (sameLetters mode v k s t q j.1 u j.2 rfl expiry)




theorem deliveryInvariant (mode v i) {f g : NoticeLedger.File} {q : Question}
    (t : q.plan.notice.trigger = .delivery)
    (a : NoticeLedger.Valid f) (b : NoticeLedger.Valid g)
    (d : Closed f.incoming) (e : Closed g.incoming)
    (h : f.incoming.scope.expired = .yes) (k : g.incoming.scope.expired = .yes)
    (cut : f.cut = g.cut) (letters : f.observed = g.observed) :
    run mode v i f q = run mode v i g q := by
  have p := (delivery_iff t h).mpr d
  have r := (delivery_iff t k).mpr e
  have mail : f.raw.mail = g.raw.mail := congrArg (List.map Letter.msg) letters
  have eq : Compatible i f.raw q ↔ Compatible i g.raw q := by
    obtain ⟨_,_,_,_⟩ := f
    obtain ⟨_,_,_,_⟩ := g
    cases cut
    cases letters
    exact Iff.rfl
  have step : (f.raw.scope q.plan.notice.trigger).expired =
      (g.raw.scope q.plan.notice.trigger).expired := by rw [t]; exact h.trans k.symm
  have same : accepts i f q = accepts i g q := by
    rw [Bool.eq_iff_iff,accepts_iff,accepts_iff,eq]
    simp [a,b,p,r]
  simp only [run,same,sameCalculation mode v i f.raw g.raw q cut mail step]

theorem dispatchGap (mode v i) {f : NoticeLedger.File} {q : Question}
    (t : q.plan.notice.trigger = .dispatch) (gap : ¬ Closed f.outgoing)
    (noProof : f.raw.outcome .dispatch ≠ .performed) : run mode v i f q = none := by
  have bad : ¬ Enough f q := by simp [Enough,t,gap,noProof]
  simp [run,accepts_iff,bad]

end Dogma.ReceiptEvidence
