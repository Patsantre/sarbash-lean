import Dogma.OffsetStamped
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Offset.Register.Audit

structure Roll where
  ledger : Ledger
  lines : List Line
  failure : Option (Key × Issue)

def advance (m : Copies) (r : Registry) (p : Policy) : Ledger → List Event → Roll
  | s,[] => ⟨s,[],none⟩
  | s,e::es =>
    match row m r p s e with
    | .error h => ⟨s,[],some (e.uid,h)⟩
    | .ok l =>
      let tail := advance m r p (apply s l.action) es
      {tail with lines:=l::tail.lines}



def explainAll (m : Copies) (r : Registry) (p : Policy) (es : List Event) (t : Moment) :=
  let rows := through es t
  if Trace.ordered rows then some (advance m r p {} rows) else none

inductive Admits (m : Copies) (r : Registry) (p : Policy) :
    Ledger → List Event → List Line → Ledger → Prop where
  | nil (s) : Admits m r p s [] [] s
  | next {s e es l ls z} : row m r p s e=.ok l →
    Admits m r p (apply s l.action) es ls z →
      Admits m r p s (e::es) (l::ls) z

def Retains (m : Copies) (r : Registry) (p : Policy) (s : Ledger) (es : List Event) (v : Roll) :=
  match v.failure with
  | none => Admits m r p s es v.lines v.ledger
  | some (i,h) => ∃ (xs : List Event) (e : Event) (ys : List Event), es=xs++e::ys ∧ Admits m r p s xs v.lines v.ledger ∧
        e.uid=i ∧ row m r p v.ledger e=Except.error h

theorem advance_iff (m r p s es v) :
    advance m r p s es=v ↔ Retains m r p s es v := by
  induction es generalizing s v with
  | nil =>
    constructor
    · rintro rfl; exact Admits.nil _
    rintro h
    obtain ⟨z,ls,_|⟨i,f⟩⟩ := v
    · change Admits _ _ _ _ _ _ _ at h
      cases h; rfl
    · obtain ⟨xs,e,ys,eq,_⟩ := h; cases xs <;> contradiction
  | cons e es ih =>
    constructor
    · rintro rfl
      rw [advance]
      cases a : row m r p s e with
      | error h => exact ⟨[],e,es,rfl,.nil _,rfl,a⟩
      | ok l =>
        have b := (ih (apply s l.action) _).mp rfl
        cases c : advance m r p (apply s l.action) es with
        | mk z ls h =>
          simp only [c] at b ⊢
          cases h with
          | none => exact Admits.next a b
          | some q =>
            obtain ⟨xs,x,ys,eq,ad,k,bad⟩ := b
            exact ⟨e::xs,x,ys,congrArg (List.cons e) eq,.next a ad,k,bad⟩
    intro h
    obtain ⟨z,ls,_|⟨i,f⟩⟩ := v
    · change Admits _ _ _ _ _ _ _ at h
      cases h with
      | @next _ _ _ l ls _ a tail =>
        have b := (ih _ ⟨z,ls,none⟩).mpr tail
        rw [advance,a]; simp only [b]
    · obtain ⟨xs,x,ys,eq,ad,k,bad⟩ := h
      cases xs with
      | nil =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj eq
        cases ad
        rw [advance,bad,k]
      | cons y xs =>
        obtain ⟨rfl,rest⟩ := List.cons.inj eq
        cases ad with
        | @next _ _ _ l ls _ a tail =>
          have b := (ih _ ⟨z,ls,some (i,f)⟩).mpr ⟨xs,x,ys,rest,tail,k,bad⟩
          rw [advance,a]; simp only [b]

theorem complete (m r p es t v) :
    explainAll m r p es t=some v ↔
      Trace.Admissible (through es t) ∧ Retains m r p {} (through es t) v := by
  rw [explainAll,←Trace.ordered_iff,←advance_iff]
  cases w : Trace.ordered (through es t) <;> simp [w]

def actions (ls : List Line) : List Action := ls.map fun l => (l.event,l.action)

theorem detail {m r p s es ls z} (h : Admits m r p s es ls z) :
    Details r p s es (actions ls) z := by
  induction h with
  | nil => exact .nil _
  | next a _ ih =>
    obtain ⟨_,ok,id,_⟩ := (row_iff ..).mp a
    obtain ⟨u,w⟩ := (okRow ..).mp ok
    simp only [actions,List.map,id.symm]
    exact .next u w ih

theorem keeps {m r p es t v} (h : explainAll m r p es t=some v) :
    Lawful r v.ledger ∧ (v.failure=none → answer r p es t=.ok (actions v.lines,v.ledger)) := by
  obtain ⟨order,ad⟩ := (complete ..).mp h
  have empty : Lawful r {} := by intro i c _; exact Nat.zero_le _
  unfold Retains at ad
  cases k : v.failure with
  | none =>
    rw [k] at ad
    exact ⟨(allSteps (steps (detail ad)) empty 0).1,fun _ => (exact ..).mpr ⟨order,detail ad⟩⟩
  | some q =>
    rw [k] at ad
    obtain ⟨_,_,_,_,proof,_⟩ := ad
    exact ⟨(allSteps (steps (detail proof)) empty 0).1,by intro; contradiction⟩

end Dogma.Offset.Register.Audit
