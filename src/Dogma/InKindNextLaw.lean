import Dogma.InKindNext



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.InKindNext
open Secondary Secondary.Means.Instant Offset



theorem parties {f : File} (h : General f) :
    primary f.agreement f.second.what.kind f.first.time = some f.book.relation ∧
    f.first.what.debtor = f.agreement.text.ref.incoming ∧
    f.first.what.creditor = f.agreement.text.ref.creditor ∧
    f.second.what.against = f.agreement.text.ref.original ∧
    f.second.what.sender = f.agreement.text.ref.creditor ∧
    f.second.what.debt = f.first.what.key ∧ f.second.what.first = f.first.uid ∧
    f.first.time.earlier f.cut = true ∧
    (∃ u, f.book.facts.principal.term = .on u ∧ u.through f.first.time = true) ∧
    ∀ m ∈ f.agreement.signed, m.text = f.agreement.text → m.time.through f.cut = true →
      m.who = f.agreement.text.ref.creditor ∨ m.who = f.agreement.text.ref.incoming := by
  obtain ⟨chain,_,_,_,_,⟨u,onDate,_,addr⟩,second,_⟩ := h
  obtain ⟨_,sender,target,k,id,g,_⟩ := second
  obtain ⟨_,key,creditor,debtor,_,_,due,order,_⟩ := (addressed_iff ..).mp addr
  have rel := chain.2.1
  have origin : primary f.agreement f.second.what.kind f.first.time = some f.book.relation := by
    rw [rel] at g
    exact (primary_iff ..).mpr ⟨g,_,chain.1,rel.symm⟩
  obtain ⟨⟨b,c,_⟩,_,_,a,_⟩ := duty _ _ _ _ origin
  exact ⟨origin,debtor.symm.trans b,creditor.symm.trans c,target.trans a,sender.trans c,
    k.trans key.symm,id,order,⟨u,onDate,due⟩,remains _ _ _ chain⟩

theorem positive {f : File} (h : General f) : 0 < f.n := by
  obtain ⟨_,_,_,_,_,_,pos,_⟩ := h.2.2.2.2.2.2.1
  exact pos

theorem objectKind {f : File} (h : General f) :
    f.rest.facts.principal.b.object = .thing f.second.what.kind := by
  obtain ⟨_,_,_,_,_,kind,_⟩ := h.2.2.2.2.2.2.1
  exact kind

theorem noDebit {f : File} (h : General f) (c : Choice) (b : Bank) (n : Nat) :
    debit f.rest.facts.principal.b b f.cut c.path.owns c.accessNow n = 0 := by
  simp [debit,correct,objectKind h]



def Posted (f : File) (c : Choice) (s : Register.Ledger) :=
  Trace.Admissible (Register.through f.rest.entries f.cut) ∧
  Quota.Follows f.view.quota f.view.law f.rest c.path {}
    (Register.through f.rest.entries f.cut) s

def Reviewable (f : File) :=
  Within f ∧ (∃ n, HearingAt f.rest f.cut n) ∧
    ∀ c, Known f.rest c → ∃ s, Posted f c s

theorem posted_iff (f c s) :
    Quota.account f.view.quota f.view.law f.rest f.cut c.path = some s ↔ Posted f c s :=
  Quota.account_iff ..

theorem reviewable_iff (f : File) :
    (∃ e, question f = some (.ordinary (some (.assessed e)))) ↔ Reviewable f := by
  constructor
  · rintro ⟨e,eq⟩
    obtain ⟨within,ok⟩ := (assessed_iff ..).mp eq
    obtain ⟨rows,result,_,clean,_⟩ := (ask_iff ..).mp ok
    obtain ⟨n,hearing,_⟩ := (consult_iff ..).mp result
    refine ⟨within,⟨n,hearing⟩,?_⟩
    intro c k
    cases j : Quota.account f.view.quota f.view.law f.rest f.cut c.path with
    | some s => exact ⟨s,(posted_iff ..).mp j⟩
    | none =>
      exact False.elim (clean c ((opinion_iff _ _ _ _ result ..).mpr
        ⟨k,n,hearing,by simp [opinion,j]⟩))
  rintro ⟨within,⟨n,hearing⟩,post⟩
  have result := (consult_iff f.view f.rest f.cut _).mpr ⟨n,hearing,rfl⟩
  refine ⟨_,(assessed_iff ..).mpr ⟨within,(ask_iff ..).mpr
    ⟨_,result,positive within.1,?_,rfl⟩⟩⟩
  intro c gap
  obtain ⟨k,m,_,bad⟩ := (opinion_iff _ _ _ _ result ..).mp gap
  obtain ⟨s,actual⟩ := post c k
  cases owns : c.path.owns <;> simp [opinion,(posted_iff ..).mpr actual,owns] at bad

theorem owns {f : File} (h : General f) {c : Choice} (k : Known f.rest c) :
    c.path.owns = true := by
  have right : f.rest.facts.right = .yes := h.2.2.2.1
  have ok := k.1.1
  simpa [right,Evidence.allows] using ok



def Reading (f : File) (e : Evidence) :=
  ∀ b, e.allows b = true ↔
    ∃ c z, Permitted f.view f.rest f.cut c z ∧ decide (f.n ≤ z) = b

theorem reading_iff (f e) :
    question f = some (.ordinary (some (.assessed e))) ↔ Reviewable f ∧ Reading f e := by
  have sound (u : Evidence) (k : question f = some (.ordinary (some (.assessed u)))) :
      Reading f u := by
    obtain ⟨within,result⟩ := (assessed_iff ..).mp k
    intro b
    rw [answers _ _ _ _ _ result b]
    refine ⟨?_,Or.inr⟩
    rintro (⟨_,c,_,known,no,_⟩|ok)
    · cases (owns within.1 known).symm.trans no
    exact ok
  constructor
  · exact fun h => ⟨(reviewable_iff ..).mp ⟨_,h⟩,sound _ h⟩
  rintro ⟨valid,how⟩
  obtain ⟨u,k⟩ := (reviewable_iff ..).mpr valid
  have both (b) := (sound u k b).trans (how b).symm
  have unique (v w : Evidence) : (v.allows true = true ↔ w.allows true = true) →
      (v.allows false = true ↔ w.allows false = true) → v = w := by
    cases v <;> cases w <;> decide
  exact (unique u e (both true) (both false)) ▸ k

theorem certain_iff (f : File) :
    question f = some (.ordinary (some (.assessed .yes))) ↔
      Reviewable f ∧ (∃ c z, Permitted f.view f.rest f.cut c z) ∧
        ∀ c z, Permitted f.view f.rest f.cut c z → f.n ≤ z := by
  rw [reading_iff]
  apply and_congr_right
  intro _
  constructor
  · intro e
    obtain ⟨c,z,k,_⟩ := (e true).mp rfl
    refine ⟨⟨c,z,k⟩,?_⟩
    intro d w l
    apply Nat.le_of_not_gt
    intro small
    have no := (e false).mpr ⟨d,w,l,by simp [Nat.not_le.mpr small]⟩
    cases no
  rintro ⟨⟨c,z,k⟩,all⟩ b
  constructor
  · intro yes
    change b = true at yes
    exact ⟨c,z,k,by simp [yes,all c z k]⟩
  rintro ⟨d,w,l,rfl⟩
  exact decide_eq_true (all d w l)



def Trigger (f : File) (n : Nat) :=
  (∃ last, f.first.what.deadline = some last ∧ last.earlier f.cut = true ∧
    ¬ ∃ r t, f.mail.answer = some r ∧ r.what.received = some t ∧ t.through last = true) ∨
  (∃ r t, f.mail.answer = some r ∧ r.what.received = some t ∧
    t.earlier f.cut = true ∧ n ≤ r.what.refused)

theorem trigger_iff {f : File} {m : Nat} (h : HearingAt f.rest f.cut m)
    (n : Nat) (pos : 0 < n) :
    n ≤ m ↔ n ≤ f.first.what.amount ∧ Trigger f n := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,ok,eq⟩ := h
  rw [←eq]
  have bound : schedule .receipt f.mail f.cut ≤ f.first.what.amount := by
    unfold schedule
    split
    · exact Nat.le_refl _
    unfold denied
    cases r : f.mail.answer with
    | none => exact Nat.zero_le _
    | some a =>
      change (if a.what.received.any (fun t => t.earlier f.cut) then a.what.refused else 0) ≤ _
      split
      · exact ((valid_iff ..).mp (ok a r)).2.2.2.2.2.1
      exact Nat.zero_le _
  constructor
  · intro enough
    have size := Nat.le_trans enough bound
    exact ⟨size,(schedule_iff .receipt f.mail f.cut n size pos).mp enough⟩
  exact fun ⟨size,why⟩ => (schedule_iff .receipt f.mail f.cut n size pos).mpr why



theorem currencyBarrier {f : File} (h : General f) (d : Presentation.Demand)
    (time : d.time = f.cut) :
    Takeover.Order.question f.agreement f.sources f.view f.book d f.complete =
      some (.ordinary none) := by
  have mismatch : Presentation.Prefix.ready f.book d f.complete = false := by
    cases g : Presentation.Prefix.ready f.book d f.complete with
    | false => rfl
    | true =>
      obtain ⟨_,_,_,_,_,money,_⟩ := (Presentation.Prefix.complete ..).mp g
      obtain ⟨_,_,_,_,_,kind,_⟩ := h.2.2.2.2.2.2.1
      simp [kind] at money
  unfold Takeover.Order.question
  rw [time,if_pos ((linked ..).mpr h.1)]
  have old : Presentation.Prefix.reviewAt f.view f.book d f.complete = none := by
    simp [Presentation.Prefix.reviewAt,mismatch]
  exact congrArg some ((Takeover.Order.procedure ..).mpr ⟨h.2.1,old⟩)

end Dogma.Assumption.Takeover.InKindNext
