import Dogma.OffsetInspect
set_option autoImplicit false
namespace Dogma.Offset.Register.Audit

abbrev Action := Key × Change
abbrev Result := List Action × Ledger

def walk (r : Registry) (p : Policy) : Ledger → List Event → Except Failure Result
  | s,[] => .ok ([],s)
  | s,e::es =>
    match decideRow r p s e with
    | .error h => .error (.atEntry e.uid h)
    | .ok d =>
      match walk r p (apply s d) es with
      | .error h => .error h
      | .ok (xs,z) => .ok ((e.uid,d)::xs,z)

def answer (r : Registry) (p : Policy) (es : List Event) (t : Moment) :=
  if Trace.ordered (through es t) then walk r p {} (through es t) else .error .order

inductive Details (r : Registry) (p : Policy) :
    Ledger → List Event → List Action → Ledger → Prop where
  | nil (s) : Details r p s [] [] s
  | next {s e es d ds z} : inspect r p s e=some d → safe r s d=true →
    Details r p (apply s d) es ds z → Details r p s (e::es) ((e.uid,d)::ds) z

theorem legal (r p s es ds z) :
    walk r p s es=.ok (ds,z) ↔ Details r p s es ds z := by
  induction es generalizing s ds with
  | nil =>
    constructor
    · intro h; cases Except.ok.inj h; exact .nil _
    intro h; cases h; rfl
  | cons e es ih =>
    constructor
    · intro h
      cases a : decideRow r p s e with
      | error q => simp [walk,a] at h
      | ok d =>
        obtain ⟨i,y⟩ := (okRow ..).mp a
        cases b : walk r p (apply s d) es with
        | error q => simp [walk,a,b] at h
        | ok pair =>
          obtain ⟨as_,tail⟩ := pair
          simp only [walk,a,b] at h
          cases Except.ok.inj h
          exact .next i y ((ih _ _).mp b)
    intro h
    cases h with
    | next i y tail =>
      simp only [walk,(okRow ..).mpr ⟨i,y⟩,(ih _ _).mpr tail]

theorem view (r p s es) :
    (walk r p s es).toOption.map Prod.snd=run r p s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [walk,run,← stepView]
    cases decideRow r p s e with
    | error q => rfl
    | ok d =>
      change _ = run r p (apply s d) es
      rw [←ih]
      simp only
      cases walk r p (apply s d) es <;> rfl

theorem exact (r p es t ds z) :
    answer r p es t=.ok (ds,z) ↔
    Trace.Admissible (through es t) ∧ Details r p {} (through es t) ds z := by
  rw [answer,← Trace.ordered_iff,←legal]
  split <;> simp_all

theorem projected (r p es t) :
    (answer r p es t).toOption.map Prod.snd=report r p es t := by
  cases h : Trace.ordered (through es t) <;> simp [answer,report,h,view]
  rfl

theorem failure (r p s es i h) : walk r p s es=.error (.atEntry i h) ↔
    ∃ xs e ys ds z, es=xs++e::ys ∧ Details r p s xs ds z ∧
      e.uid=i ∧ decideRow r p z e=.error h := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro no; contradiction
    rintro ⟨xs,e,ys,ds,z,u,_⟩; cases xs <;> contradiction
  | cons e es ih =>
    constructor
    · intro k
      cases a : decideRow r p s e with
      | error q =>
        rw [walk,a] at k
        cases Except.error.inj k
        exact ⟨[],e,es,[],s,rfl,.nil _,rfl,a⟩
      | ok d =>
        have b : walk r p (apply s d) es=.error (.atEntry i h) := by
          cases v : walk r p (apply s d) es <;> simp [walk,a,v] at k ⊢
          exact k
        obtain ⟨xs,f,ys,ds,z,u,w,eq,bad⟩ := (ih _).mp b
        obtain ⟨l,m⟩ := (okRow ..).mp a
        exact ⟨e::xs,f,ys,(e.uid,d)::ds,z,congrArg (List.cons e) u,.next l m w,eq,bad⟩
    rintro ⟨xs,f,ys,ds,z,u,w,eq,bad⟩
    cases xs with
    | nil =>
      cases u
      cases w
      rw [walk,bad,eq]
    | cons g xs =>
      obtain ⟨rfl,q⟩ := List.cons.inj u
      cases w with
      | next l m seq =>
        simp only [walk,(okRow ..).mpr ⟨l,m⟩,(ih _).mpr ⟨xs,f,ys,_,z,q,seq,eq,bad⟩]

namespace Trial
open Tests
def second (e : Event) (r : Registry := source) (t : Moment := ⟨4,0⟩) :=
  (answer r {} [x,e] t).map (fun z => (z.1,z.2.offset 10,z.2.offset 20))

def unknownAct : Registry := {source with acts:=fun k => if k=32 then none else source.acts k}
def newWord := Change.net 31 10 20 3
def firstOnly : List Action := [(41,newWord)]
def more (d : Change) := firstOnly++[(42,d)]

theorem receipts :
    second q=.ok (more (.net 32 10 20 2),5,5) ∧
    second again=.ok (more .duplicate,3,3) ∧
    second (receipt 42 136 3 1)=.ok (more .duplicate,3,3) ∧
    second (receipt 42 132 3 1 7)=.ok (more .ignored,3,3) ∧
    second defect=.error (.atEntry 42 (.altered 130)) ∧
    second q unknownAct=.error (.atEntry 42 (.missingAct 32)) ∧
    second (receipt 42 199 3 1)=.error (.atEntry 42 (.missingCopy 199)) ∧
    second q unknownAct ⟨3,0⟩=.ok (firstOnly,3,3) ∧
    second defect source ⟨3,1⟩=.error (.atEntry 42 (.altered 130)) ∧
    second (receipt 42 132 2 1)=.error .order ∧
    second x=.error .order := by
  repeat' first | apply And.intro | rfl
end Trial
end Dogma.Offset.Register.Audit
