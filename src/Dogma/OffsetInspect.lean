import Dogma.OffsetRegisterTests
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit

inductive Problem where
  | missingCopy (id : Key)
  | missingAct (id : Key)
  | altered (id : Key)
  | chronology (id : Key)
  | title (id : Key)
  | payment (id : Key)
  | unresolved
  | limit
  deriving Repr, DecidableEq

inductive Failure where
  | order
  | atEntry (key : Key) (issue : Problem)
  deriving Repr, DecidableEq

def wrong (e : Event) (c : Copy) (f : Hearing.File) :=
  c.act != f.d.notice.uid || c.text != f.d.notice.what ||
  e.deal != f.d.notice.deal || f.d.notice.what.received != none

def reason (r : Registry) (e : Event) : Problem :=
  match e.what with
  | .payment d => .payment d.forKey
  | .delivery k _ =>
    match r.copies k with
    | none => .missingCopy k
    | some c =>
      match r.acts c.act with
      | none => .missingAct c.act
      | some f =>
        if wrong e c f then .altered k
        else if !f.d.notice.time.through e.time then .chronology k
        else if !recorded r f.d.active f.bornActive then .title f.d.active.b.key
        else if !recorded r f.d.passive f.bornPassive then .title f.d.passive.b.key
        else .unresolved

def decideRow (r : Registry) (p : Policy) (s : Ledger) (e : Event) : Except Problem Change :=
  match inspect r p s e with
  | none => .error (reason r e)
  | some c => if safe r s c then .ok c else .error .limit

theorem stepView (r p s e) : (decideRow r p s e).toOption=step r p s e := by
  cases q : inspect r p s e with
  | none => simp [decideRow,q,step,Except.toOption]
  | some c => cases a : safe r s c <;> simp [decideRow,q,step,Except.toOption,a]

theorem okRow (r p s e d) :
    decideRow r p s e=.ok d ↔ inspect r p s e=some d ∧ safe r s d=true := by
  rw [← step_iff,←stepView]
  cases decideRow r p s e <;> simp [Except.toOption]

theorem noCopy (r p s e k who) (h : e.what=.delivery k who) (q : r.copies k=none) :
    decideRow r p s e=.error (.missingCopy k) := by
  simp [decideRow,inspect,h,delivered,reason,q]

theorem noAct (r p s e k who c) (h : e.what=.delivery k who)
    (q : r.copies k=some c) (a : r.acts c.act=none) :
    decideRow r p s e=.error (.missingAct c.act) := by
  simp [decideRow,inspect,h,delivered,reason,q,a]

theorem changed (r p s e k who c f) (h : e.what=.delivery k who)
    (q : r.copies k=some c) (a : r.acts c.act=some f) (x : wrong e c f=true) :
    decideRow r p s e=.error (.altered k) := by
  have test : decideAct p s e c who f=none := by
    have w : c.act ≠ f.d.notice.uid ∨ c.text ≠ f.d.notice.what ∨ e.deal ≠ f.d.notice.deal ∨
        f.d.notice.what.received ≠ none ∨ f.d.notice.time.through e.time ≠ true := by
      simp [wrong,or_assoc] at x
      rcases x with y|y|y|y
      · exact .inl y
      · exact .inr (.inl y)
      · exact .inr (.inr (.inl y))
      · exact .inr (.inr (.inr (.inl y)))
    unfold decideAct
    rw [if_pos w]
    rfl
  have none : delivered r p s e k who=Option.none := by
    cases u : delivered r p s e k who with
    | none => rfl
    | some d =>
      obtain ⟨c',f',q',a',_,_,good⟩ := (delivered_iff ..).mp u
      cases Option.some.inj (q.symm.trans q')
      cases Option.some.inj (a.symm.trans a')
      rw [test] at good
      contradiction
  simp [decideRow,inspect,h,none,reason,q,a,x]

end Dogma.Offset.Register.Audit
