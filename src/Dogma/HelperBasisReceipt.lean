import Dogma.HelperBasisDuty




set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis
open Actor PersonalOffer

structure Journal where
  cut : Moment
  replies : List (Item Response)
  deriving Repr, DecidableEq

structure Report where
  assessment : Assessment
  mode : Modality
  reply : Option Choice
  received : Option Bool
  deriving Repr, DecidableEq



def received (t : Tender) (c : Option Choice) : Option Bool :=
  c.map fun a => taken t (a == .accept)

def make (v : Reading) (f : File) (s : EndPoint) (c : Option Choice) : Report :=
  ⟨assess f s,decision v f s,c,received (tender f s) c⟩

def visible (f : File) (j : Journal) := given (plain f) j.cut j.replies



def evaluate (v : Reading) (f : File) (s : EndPoint) (j : Journal) : Option Report :=
  if valid f && available (plain f) j.cut j.replies then
    (single (visible f j)).map (make v f s)
  else none

def Seen (f : File) (j : Journal) : Option Choice → Prop
  | none => visible f j = []
  | some a => ∃ x, visible f j = [x] ∧ x.what.act = a

theorem seen_iff (f j c) : single (visible f j) = some c ↔ Seen f j c := by
  cases c <;> simp only [Seen]
  all_goals
    match visible f j with
    | [] | [_] | _::_::_ => simp [single]

theorem observed (f s c) (w : Within f) :
    received (tender f s) c = c.map (fun a => a == .accept) := by
  have u : f.frame.remote = true := (remote_iff ..).mpr w.2.2.1
  have t : f.frame.same = true := (same_iff ..).mpr w.2.2.2.1
  cases c <;> simp [received, taken, tender, plain, u, t]

def Attributed (f : File) (s : EndPoint) : Assessment → Prop
  | .excludesInStrictSense k => Justified f s k
  | .unaddressed => ¬∃ k, Justified f s k

theorem attribution (f s a) : assess f s = a ↔ Attributed f s a := by
  cases a with
  | excludesInStrictSense k => exact strict_iff f s k
  | unaddressed => exact limit_iff f s

def Account (v : Reading) (f : File) (s : EndPoint) (j : Journal) (z : Report) :=
  Within f ∧ available (plain f) j.cut j.replies = true ∧
  Attributed f s z.assessment ∧ Meaning v f s z.mode ∧ Seen f j z.reply ∧
  z.received = z.reply.map (fun a => a == .accept)

theorem evaluate_iff (v f s j z) : evaluate v f s j = some z ↔ Account v f s j z := by
  unfold evaluate
  simp only [Account, ← attribution, ← decision_iff, ← seen_iff]
  split <;> rename_i h <;> simp only [Bool.and_eq_true, valid_iff] at h
  · rw [Option.map_eq_some']
    constructor
    · rintro ⟨c,g,rfl⟩
      exact ⟨h.1,h.2,rfl,rfl,g,observed f s c h.1⟩
    · rintro ⟨w,_,a,d,g,b⟩
      exact ⟨z.reply,g,by simp [make,observed f s _ w,a,d,← b]⟩
  · exact ⟨(fun e => by cases e), fun q => (h ⟨q.1,q.2.1⟩).elim⟩

theorem receipt_iff (v f s j z) (ok : evaluate v f s j = some z) :
    z.received = some true ↔ Outsider f.frame ∧ Same f.frame ∧
    ∃ x, visible f j = [x] ∧ x.what.act = .accept := by
  obtain ⟨w,_,_,_,c,b⟩ := (evaluate_iff ..).mp ok
  have u : z.received = some true ↔ z.reply = some .accept := by
    rw [b]
    cases z.reply with
    | none => simp
    | some a => simp
  rw [u]
  have g := (seen_iff ..).mpr c
  constructor
  · intro e
    exact ⟨w.2.2.1,w.2.2.2.1,(seen_iff ..).mp (g.trans (congrArg some e))⟩
  · rintro ⟨_,_,x,m,a⟩
    exact Option.some.inj (g.symm.trans ((seen_iff ..).mpr ⟨x,m,a⟩))



theorem original_receipt (v f s j z) (ok : evaluate v f s j = some z)
    (got : z.received = some true) :
    taken (tender f s) (z.reply == some .accept) = true ∧
    f.frame.principal.answer.against ≠ f.frame.proposal.what.giver ∧
    ∃ x ∈ j.replies, x.time.through j.cut = true ∧
      x.what.byWhom = f.frame.principal.creditor ∧
      x.what.toWhom = f.frame.proposal.what.giver ∧ x.what.debt = f.frame.principal ∧
      x.what.offer = f.frame.proposal.uid ∧ f.frame.proposal.time.earlier x.time = true ∧
      x.what.act = .accept := by
  obtain ⟨o,d,x,m,a⟩ := (receipt_iff v f s j z ok).mp got
  have g := ((evaluate_iff ..).mp ok).2.2.2.2.1
  have r : z.reply = some .accept :=
    Option.some.inj (((seen_iff ..).mpr g).symm.trans ((seen_iff ..).mpr ⟨x,m,a⟩))
  have i : x ∈ visible f j := by simp [m]
  obtain ⟨u,t,_,_,p,q,k,y,b,_⟩ := (directed (plain f) j.cut j.replies x).mp i
  exact ⟨(Foreign.receipt_iff ..).mpr ⟨o,d,by simp [r]⟩,Ne.symm o.1,x,u,t,p,q,k,y,b,a⟩



theorem previous (v f s j z) (ok : evaluate v f s j = some z) :
    judge v (tender f s) j.cut j.replies = some (result v (tender f s) z.reply) ↔
    z.mode = .required ∨ z.mode = .mayDecline := by
  obtain ⟨w,u,_,m,c,_⟩ := (evaluate_iff ..).mp ok
  have a : available (tender f s) j.cut j.replies = true := u
  have g : single (given (tender f s) j.cut j.replies) = some z.reply :=
    (seen_iff ..).mpr c
  rw [← (decision_iff ..).mpr m, decision_iff, decision_iff]
  unfold judge
  rw [a, Bool.and_true, g]
  have test (b : Bool) (r : Result) : (if b then some r else none) = some r ↔ b = true := by
    cases b <;> simp
  simp only [Option.map]
  rw [test, scope_on_file v f s w]
  simp only [Meaning, w, true_and]
  by_cases p : f.personal = [] <;> by_cases q : TextBasis v f s <;> simp [p,q]

theorem same_observation (v v' f s s' j z) (ok : evaluate v f s j = some z) :
    evaluate v' f s' j = some {z with assessment := assess f s', mode := decision v' f s'} := by
  obtain ⟨w,u,_,_,c,b⟩ := (evaluate_iff ..).mp ok
  exact (evaluate_iff ..).mpr
    ⟨w,u,(attribution ..).mp rfl,(decision_iff ..).mp rfl,c,b⟩

end Dogma.Foreign.HelperBasis
