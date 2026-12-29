import Dogma.CessionTwoWills

set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen
open Holder.Document






structure Window where
  since : Moment
  last : Option Moment := none
  withdrawn : Option Moment := none
  deriving DecidableEq

def Window.ordered (w : Window) :=
  w.last.all w.since.through && w.withdrawn.all w.since.through

def Window.live (w : Window) (d : Moment) :=
  w.since.through d && w.last.all d.through && w.withdrawn.all d.earlier

def Ordered (w : Window) : Prop :=
  (∀ u, w.last = some u → w.since.through u = true) ∧
  (∀ u, w.withdrawn = some u → w.since.through u = true)

def Live (w : Window) (d : Moment) : Prop :=
  w.since.through d = true ∧ (∀ u, w.last = some u → d.through u = true) ∧
    ∀ u, w.withdrawn = some u → d.earlier u = true

theorem ordered_iff (w) : Window.ordered w = true ↔ Ordered w := by
  cases a : w.last <;> cases b : w.withdrawn <;>
    simp [Window.ordered, Ordered, Option.all, a, b]

theorem live_iff (w d) : Window.live w d = true ↔ Live w d := by
  cases a : w.last <;> cases b : w.withdrawn <;>
    simp [Window.live, Live, Option.all, a, b, and_assoc]



structure Roll where
  right : Right
  who : Person
  windows : List Window
  closed : Moment
  known : Moment
  complete : Bool
  deriving DecidableEq

def covers (x : Draft) (r : Roll) (seen : Moment) :=
  sameRight x.right x.m && r.right == x.right && r.who == x.m.old &&
  r.complete && x.m.date.through r.closed && r.closed.through r.known &&
  r.known.through seen && r.windows.all Window.ordered

def Covers (x : Draft) (r : Roll) (seen : Moment) : Prop :=
  Matches x.right x.m ∧ r.right = x.right ∧ r.who = x.m.old ∧ r.complete = true ∧
  x.m.date.through r.closed = true ∧ r.closed.through r.known = true ∧
  r.known.through seen = true ∧ ∀ w ∈ r.windows, Ordered w

theorem covers_iff (x r seen) : covers x r seen = true ↔ Covers x r seen := by
  simp [covers, Covers, matches_iff, List.all_eq_true, ordered_iff, and_assoc]

def Active (x : Draft) (r : Roll) := ∃ w ∈ r.windows, Live w x.m.date


def power (x : Draft) (r : Roll) (seen : Moment) : Option Bool :=
  if covers x r seen then some (r.windows.any (fun w => w.live x.m.date)) else none

theorem power_iff (x r seen) :
    power x r seen = some true ↔ Covers x r seen ∧ Active x r := by
  cases h : covers x r seen <;>
    simp [power, ← covers_iff, h, Active, List.any_eq_true, live_iff]

theorem lack_iff (x r seen) :
    power x r seen = some false ↔ Covers x r seen ∧ ¬ Active x r := by
  have e : r.windows.any (fun w => w.live x.m.date) = true ↔ Active x r := by
    simp [Active, List.any_eq_true, live_iff]
  rw [← e, Bool.not_eq_true, ← covers_iff]
  cases h : covers x r seen <;> simp [power, h]

theorem unknown_iff (x r seen) : power x r seen = none ↔ ¬ Covers x r seen := by
  cases h : covers x r seen <;> simp [power, ← covers_iff, h]



def Signed (x : Draft) (a : Actor) (seen : Moment) (ps : List Proof) :=
  (∃ p ∈ ps, Points x a seen p ∧ p.stance = .yes) ∧
    ∀ p ∈ ps, Points x a seen p → p.stance = .yes ∨ p.stance = .unknown

theorem signed_iff (x a seen ps) : Holder.Document.complete x a seen ps ↔ Signed x a seen ps := by
  constructor
  · rintro ⟨ok, no⟩
    have good : ∀ p ∈ ps, Points x a seen p → p.stance = .yes ∨ p.stance = .unknown := by
      intro p i q
      have k := ok p i q
      cases h : p.stance <;> simp [h, Evidence.allows] at *
    refine ⟨?_, good⟩
    apply Classical.byContradiction
    intro absent
    apply no
    intro p i q
    rcases good p i q with y | u
    · exact (absent ⟨p,i,q,y⟩).elim
    · rw [u]; rfl
  · rintro ⟨⟨p,i,q,y⟩, good⟩
    constructor
    · intro z j k
      rcases good z j k with e | e <;> rw [e] <;> rfl
    · intro h
      have n := h p i q
      rw [y] at n
      contradiction

structure Sale where
  doc : Draft
  proofs : List Proof
  roll : Roll
  votes : Votes.Facts := {}



structure Book where
  before : Moment
  known : Moment
  bonds : List Bond

def current (b : Book) (x : Draft) (seen : Moment) :=
  b.before == x.m.date && b.before.through b.known && b.known.through seen

def Current (b : Book) (x : Draft) (seen : Moment) :=
  b.before = x.m.date ∧ b.before.through b.known = true ∧ b.known.through seen = true

theorem current_iff (b x seen) : current b x seen = true ↔ Current b x seen := by
  simp [current, Current, and_assoc]

def original (b : Book) (a : Sale) (seen : Moment) :=
  transfer b.bonds a.doc seen a.proofs a.votes

def post (b : Book) (a : Sale) (seen : Moment) :=
  if current b a.doc seen && power a.doc a.roll seen == some true
  then original b a seen else none



def Posted (b : Book) (a : Sale) (seen : Moment) (z : Share) (ys : List Bond) :=
  let x := a.doc
  Current b x seen ∧ Covers x a.roll seen ∧ Active x a.roll ∧
  Signed x .assignor seen a.proofs ∧ Signed x .assignee seen a.proofs ∧
  Votes.lawfulSubject x.right x.m x.right.b.units a.votes = true ∧
  Votes.Permitted x.right x.m x.right.b.units a.votes ∧
  Change x.right ⟨x.m,.agreement (choice x),some x.m.date⟩ seen true z ∧
  x.exchange.title.basis = .agreement ∧ x.exchange.price.basis = .agreement ∧
  Holder.describes x.right x.m x.exchange = true ∧
  portfolio b.bonds x.right.b .creditor x.m.next = some ys

theorem post_iff (b a seen z ys) :
    post b a seen = some (z,ys) ↔ Posted b a seen z ys := by
  have aux (g : Bool) (u : Option (Share × List Bond)) :
      (if g then u else none) = some (z,ys) ↔ g = true ∧ u = some (z,ys) := by
    cases g <;> simp
  simp [post, aux, original, Holder.Document.proved, current_iff, power_iff,
    signed_iff, Votes.title_iff, Posted, choice, and_assoc]

theorem compatible (b a seen) :
    post b a seen = original b a seen ↔
    original b a seen = none ∨
      Current b a.doc seen ∧ Covers a.doc a.roll seen ∧ Active a.doc a.roll := by
  rw [← power_iff, ← current_iff]
  unfold post
  simp only [Bool.and_eq_true, beq_iff_eq]
  split
  · next h => exact ⟨fun _ => .inr h, fun _ => rfl⟩
  · next h => exact ⟨fun e => .inl e.symm, fun e => (e.resolve_right h).symm⟩

theorem combined (b a seen z ys) (h : post b a seen = some (z,ys)) :
    b.before = a.doc.m.date ∧ a.doc.right.b ∈ b.bonds ∧
    a.doc.right.b.creditor = a.doc.m.old ∧ z.atDate = a.doc.m.date ∧
    z.acquired.b.creditor = a.doc.m.next ∧ z.prior.b.units = 0 ∧
    ∃ p ∈ a.proofs, ∃ w ∈ a.roll.windows,
      p.about = a.doc ∧ p.person = a.doc.m.old ∧ p.speaks = .assignor ∧
      p.toParty = a.doc.m.next ∧ p.stance = .yes ∧ p.empowered = true ∧
      p.made.through a.doc.m.date = true ∧ a.roll.who = p.person ∧
      a.roll.right = a.doc.right ∧ Live w z.atDate := by
  obtain ⟨time, roll, ⟨w,i,live⟩, ⟨⟨p,j,pt,y⟩,_⟩, _, _, _, ch, _, _, _, port⟩ :=
    (post_iff ..).mp h
  obtain ⟨about,side,person,dest,ok,made,_⟩ := pt
  obtain ⟨_,_,matchesR,_,_,_,_,_,split⟩ := ch
  obtain ⟨prior, moved, _, date⟩ := split
  refine ⟨time.1, (acquired _ _ _ _ _ port).1, matchesR.2.2.2.1, date, ?_, ?_,
    p,j,w,i,about,person,side,dest,y,ok,made,roll.2.2.1.trans person.symm,roll.2.1,?_⟩
  · rw [moved]
  · simp [prior, count, choice]
  · rw [date]; exact live



def replaceWindow (a : Sale) (w : Window) :=
  {a with roll:={a.roll with windows:=[w]}}

theorem oneWindow (b a k z ys w)
    (ok : original b a k = some (z,ys)) (time : Current b a.doc k)
    (available : Covers a.doc (replaceWindow a w).roll k) :
    post b (replaceWindow a w) k = some (z,ys) ↔ Live w a.doc.m.date := by
  have dated := (current_iff ..).mpr time
  have old : original b (replaceWindow a w) k = some (z,ys) := ok
  have cover : Covers (replaceWindow a w).doc (replaceWindow a w).roll k := available
  have atTime : current b (replaceWindow a w).doc k = true := dated
  simp [post, atTime, old, power_iff, cover, Active]
  simp [replaceWindow]

theorem varyWithdrawal (b a k z ys) (w : Window) (u v : Moment)
    (ok : original b a k = some (z,ys)) (time : Current b a.doc k)
    (left : Covers a.doc (replaceWindow a {w with withdrawn:=some u}).roll k)
    (right : Covers a.doc (replaceWindow a {w with withdrawn:=some v}).roll k)
    (began : w.since.through a.doc.m.date = true)
    (valid : ∀ d, w.last = some d → a.doc.m.date.through d = true) :
    (post b (replaceWindow a {w with withdrawn:=some u}) k = some (z,ys) ∧
     post b (replaceWindow a {w with withdrawn:=some v}) k ≠ some (z,ys)) ↔
      a.doc.m.date.earlier u = true ∧ v.through a.doc.m.date = true := by
  rw [Ne, oneWindow _ _ _ _ _ _ ok time left, oneWindow _ _ _ _ _ _ ok time right]
  have test (d : Moment) :
      Live {w with withdrawn:=some d} a.doc.m.date ↔ a.doc.m.date.earlier d = true := by
    exact ⟨fun h => h.2.2 d rfl, fun h =>
      ⟨began,valid,fun _ e => (Option.some.inj e) ▸ h⟩⟩
  rw [test,test, Moment.before_iff, Moment.before_iff, Moment.through_iff]
  omega

end Dogma.Cession.AuthorityThen
