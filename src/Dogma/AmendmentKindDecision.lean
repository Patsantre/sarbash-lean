import Dogma.AmendmentKind



set_option autoImplicit false
namespace Dogma.Unilateral.AmendmentKind
open TermRevision

def Delivered (x : Case) :=
  x.selected ∈ x.mailbox ∧ x.selected.time.through x.cut = true

def listed (x : Case) :=
  decide (x.selected ∈ Fees.Terms.visible x.cut x.mailbox)

theorem listed_iff (x) : listed x = true ↔ Delivered x := by
  simp [listed, Delivered, Fees.Terms.visible, List.mem_filter]

theorem inLog (x) (h : Delivered x) : x.file.letter.notice ∈ x.file.log.notice := by
  apply List.mem_filter.mpr
  exact ⟨List.mem_map.mpr ⟨_, h.1, rfl⟩, h.2⟩



def circumstance (x : Case) := validLog x.file && occurred x.file

def notified (x : Case) :=
  listed x && exercise .notAll x.q [header x.selected] x.doc.pact.lag x.reasonable x.cut

def NoticeMet (x : Case) :=
  Delivered x ∧ (∃ g, Power .notAll x.q g) ∧ Served x.file

theorem circumstance_iff (x) :
    circumstance x = true ↔ History x.file ∧ Triggered x.file := by
  simp only [circumstance, Bool.and_eq_true, validLog_iff, occurred_iff]

theorem notified_iff (x) : notified x = true ↔ NoticeMet x := by
  simp only [notified, Bool.and_eq_true, listed_iff, exercise_iff, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_left]
  exact ⟨fun ⟨d,p,ok,t⟩ => ⟨d,p,rfl,ok,t⟩,
    fun ⟨d,p,_,ok,t⟩ => ⟨d,p,ok,t⟩⟩



def payment (v : View) (x : Case) :=
  match x.doc.pact.charge with
  | .silent | .gratis => true
  | .due f =>
    !barred x.file && f.id != x.doc.pact.debt.key && checkFee .notAll v.fee x.q f &&
    (f.when == Timing.onExit ||
      decide (f.amount ≤ volume (obligation f) x.cut x.file.log.paid))

theorem payment_iff (v x) : payment v x = true ↔ PriceMet v.fee x.file := by
  have eq : x.file.p = x.doc.pact := rfl
  have law : x.file.q = x.q := rfl
  have t : x.file.account.day = x.cut := rfl
  cases c : x.doc.pact.charge <;>
    simp [payment, PriceMet, c, eq, law, t, ← barred_iff, fee_iff, ← received_iff, and_assoc]



def inCase (v : View) (x : Case) := authorized v x && circumstance x

theorem inCase_iff (v x) : inCase v x = true ↔
    Authorized v x ∧ History x.file ∧ Triggered x.file := by
  simp only [inCase, Bool.and_eq_true, authorized_iff, circumstance_iff]

def exerciseAt (v : View) (x : Case) :=
  inCase v x && notified x && payment v x

def Exercised (v : View) (x : Case) :=
  Authorized v x ∧ Delivered x ∧ Facts x.file ∧ PriceMet v.fee x.file

theorem exercise_iff (v x) : exerciseAt v x = true ↔ Exercised v x := by
  simp only [exerciseAt, Bool.and_eq_true, inCase_iff, notified_iff,
    payment_iff, NoticeMet, Exercised, Facts]
  constructor
  · rintro ⟨⟨⟨a,h,t⟩,d,_,n⟩,f⟩
    exact ⟨a,d,⟨inLog _ d,h,t,n⟩,f⟩
  · rintro ⟨a,d,⟨_,h,t,n⟩,f⟩
    exact ⟨⟨⟨a,h,t⟩,d,⟨_,a.1.2.2.2.2⟩,n⟩,f⟩



structure Revision where
  previous : Key
  notice : Key
  text : Document
  deriving Repr, DecidableEq

inductive Effect where
  | revised (version : Revision)
  | refused (previous notice : Key)
  deriving Repr, DecidableEq

def update (x : Case) (p : Pact) : Effect :=
  .revised ⟨x.signed.uid, x.selected.uid, {x.doc with pact := p}⟩

def outcome (x : Case) : Effect :=
  let p := x.doc.pact
  match x.req with
  | .price n => update x {p with debt := {p.debt with units := n}}
  | .revise e => update x {p with current := replace p.current e}
  | .warning b n => update x {p with prior := b, lag := n}
  | .withdraw => .refused x.signed.uid x.selected.uid

def execute (v : View) (x : Case) :=
  if exerciseAt v x then some (outcome x) else none


def Content (x : Case) (y : Effect) : Prop :=
  let p := x.doc.pact
  let revision := fun z => y = .revised ⟨x.signed.uid, x.selected.uid,
    ⟨z, x.doc.provision, x.doc.form⟩⟩
  match x.req with
  | .price n => revision {p with debt := {p.debt with units := n}}
  | .revise (.term n) => revision {p with current := ⟨n, p.current.trigger⟩}
  | .revise (.condition k) => revision {p with current := ⟨p.current.days, k⟩}
  | .revise (.both n k) => revision {p with current := ⟨n, k⟩}
  | .warning b n => revision {p with lag := n, prior := b}
  | .withdraw => y = .refused x.signed.uid x.selected.uid

theorem content_iff (x y) : outcome x = y ↔ Content x y := by
  cases h : x.req with
  | revise e => cases e <;> simp only [Content, outcome, h] <;> exact eq_comm
  | _ => simp only [Content, outcome, h]; exact eq_comm

theorem execute_iff (v x y) :
    execute v x = some y ↔ Exercised v x ∧ Content x y := by
  simp [execute, exercise_iff, content_iff]

theorem none_iff (v x) : execute v x = none ↔ ¬ Exercised v x := by
  simp [execute, exercise_iff]

structure Answer where
  source : Option Ground
  mandate : Bool
  circumstance : Bool
  notice : Bool
  payment : Bool
  effect : Option Effect
  deriving Repr, DecidableEq

def evaluate (v : View) (x : Case) : Answer :=
  ⟨if power v x then some x.doc.pact.source else none, authorized v x, circumstance x,
    notified x, payment v x, execute v x⟩

def Conclusion (v : View) (x : Case) (a : Answer) :=
  (∀ g, a.source = some g ↔ Entitled v x ∧ x.doc.pact.source = g) ∧
  (a.mandate = true ↔ Authorized v x) ∧
  (a.circumstance = true ↔ History x.file ∧ Triggered x.file) ∧
  (a.notice = true ↔ NoticeMet x) ∧
  (a.payment = true ↔ PriceMet v.fee x.file) ∧
  (∀ y, a.effect = some y ↔ Exercised v x ∧ Content x y)

theorem result_iff (v x a) : evaluate v x = a ↔ Conclusion v x a := by
  have opt {α : Type} (p q : Option α) (h : ∀ z, p = some z ↔ q = some z) : p = q := by
    cases p with
    | some z => exact ((h z).mp rfl).symm
    | none =>
      cases q with
      | none => rfl
      | some z => exact (h z).mpr rfl
  have src (g : Ground) :
      (evaluate v x).source = some g ↔ Entitled v x ∧ x.doc.pact.source = g := by
    simp [evaluate, power_iff]
  constructor
  · rintro rfl
    exact ⟨src, authorized_iff v x, circumstance_iff x, notified_iff x, payment_iff v x,
      execute_iff v x⟩
  · rintro ⟨g,m,c,w,p,e⟩
    cases a
    apply (Answer.mk.injEq ..).mpr
    exact ⟨opt _ _ fun z => (src z).trans (g z).symm,
      Bool.eq_iff_iff.mpr ((authorized_iff ..).trans m.symm),
      Bool.eq_iff_iff.mpr ((circumstance_iff ..).trans c.symm),
      Bool.eq_iff_iff.mpr ((notified_iff ..).trans w.symm),
      Bool.eq_iff_iff.mpr ((payment_iff ..).trans p.symm),
      opt _ _ fun z => (execute_iff ..).trans (e z).symm⟩



def confirms (v : View) (x : Case) (z : Revision) :=
  (evaluate v x).effect == some (Effect.revised z)

theorem confirms_iff (v x z) :
    confirms v x z = true ↔ Exercised v x ∧ Content x (.revised z) := by
  simp only [confirms, evaluate, beq_iff_eq, execute_iff]




abbrev Receipt := Item (Person × Revision)

def fresh (x : Case) (k : Key) :=
  k != x.signed.uid && x.file.cs.all (fun e => k != e.uid) &&
  x.file.log.notice.all (fun e => k != e.uid) && x.file.log.paid.all (fun e => k != e.uid)

def acknowledges (v : View) (x : Case) (e : Receipt) (z : Revision) :=
  e.deal == x.q.c.deal && e.what == (x.q.c.second.id,z) && e.time.through x.cut &&
  fresh x e.uid && confirms v {x with cut := e.time} z && confirms v x z

theorem acknowledges_iff (v x e z) : acknowledges v x e z = true ↔
    e.deal = x.q.c.deal ∧ e.what = (x.q.c.second.id,z) ∧ e.time.through x.cut = true ∧
    e.uid ≠ x.signed.uid ∧ (∀ a ∈ x.file.cs, e.uid ≠ a.uid) ∧
    (∀ m ∈ x.file.log.notice, e.uid ≠ m.uid) ∧ (∀ p ∈ x.file.log.paid, e.uid ≠ p.uid) ∧
    Exercised v {x with cut := e.time} ∧ Exercised v x ∧ Content x (.revised z) := by
  have c : Content {x with cut := e.time} (.revised z) = Content x (.revised z) := rfl
  have drop (a b : Prop) : (a ∧ b ∧ a) ↔ (b ∧ a) :=
    ⟨fun h => h.2, fun h => ⟨h.2,h⟩⟩
  simp only [acknowledges, fresh, Bool.and_eq_true, beq_iff_eq, bne_iff_ne,
    List.all_eq_true, confirms_iff, c, and_assoc, drop]


def readings (u v : View) (x : Case) :=
  [(u, evaluate u x), (v, evaluate v x)]

theorem readings_iff (u v x w a) : (w, a) ∈ readings u v x ↔
    (w = u ∨ w = v) ∧ Conclusion w x a := by
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
  constructor
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨.inl rfl, (result_iff ..).mp rfl⟩
    · exact ⟨.inr rfl, (result_iff ..).mp rfl⟩
  · rintro ⟨rfl|rfl,h⟩
    · exact .inl ⟨rfl, ((result_iff ..).mpr h).symm⟩
    · exact .inr ⟨rfl, ((result_iff ..).mpr h).symm⟩

end Dogma.Unilateral.AmendmentKind
