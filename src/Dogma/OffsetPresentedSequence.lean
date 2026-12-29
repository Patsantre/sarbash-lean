import Dogma.OffsetPresentedJournal
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Offset.Register.Audit.Catalog.Presented




def run (q : Case) : Ledger → List Event → Option (List Change × Ledger)
  | y,[] => some ([],y)
  | y,e::es => do
    let c ← commit q y e
    let (cs,z) ← run q (apply y c) es
    pure (c::cs,z)

def inspect (q : Case) (xs : List Event) (t : Moment) :=
  if clean q.s.entries && Trace.ordered (through xs t) && q.s.bar.statute.allows q.facts.1 &&
      q.s.bar.agreement.allows q.facts.2 && q.p.law.view.early == .whenReceived
  then run q {} (through xs t) else none

inductive Course (q : Case) : Ledger → List Event → List Change → Ledger → Prop
  | nil (y) : Course q y [] [] y
  | cons {y e es c cs z} (entry : propose q y e=some c) (guard : safe (index q) y c=true)
      (rest : Course q (apply y c) es cs z) : Course q y (e::es) (c::cs) z

theorem run_iff (q y es cs z) : run q y es=some (cs,z) ↔ Course q y es cs z := by
  induction es generalizing y cs with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil _
    · intro h; cases h; rfl
  | cons e es ih =>
    simp only [run,bind,Option.bind_eq_some]
    constructor
    · rintro ⟨c,hit,⟨tail,w⟩,u,h⟩
      cases Option.some.inj h
      exact .cons ((commit_iff ..).mp hit).1 ((commit_iff ..).mp hit).2 ((ih ..).mp u)
    · intro h
      cases h with
      | cons a b k => exact ⟨_,(commit_iff ..).mpr ⟨a,b⟩,_,(ih ..).mpr k,rfl⟩

theorem inspect_iff (q xs t cs z) : inspect q xs t=some (cs,z) ↔
    clean q.s.entries=true ∧ Trace.Admissible (through xs t) ∧
    q.s.bar.statute.allows q.facts.1=true ∧ q.s.bar.agreement.allows q.facts.2=true ∧
    q.p.law.view.early=.whenReceived ∧ Course q {} (through xs t) cs z := by
  unfold inspect
  split <;> rename_i h <;> simp only [Bool.and_eq_true,Trace.ordered_iff,beq_iff_eq,and_assoc] at h
  · simp only [run_iff,←and_assoc]
    exact ⟨fun x => ⟨by simpa [and_assoc] using h,x⟩,And.right⟩
  constructor
  · intro x; contradiction
  · rintro ⟨a,b,c,d,e,_⟩; exact (h ⟨a,b,c,d,e⟩).elim

theorem bound {q y es cs z} (ok : Course q y es cs z) (valid : Lawful (index q) y) (i : Key) :
    Lawful (index q) z ∧ (y.seen i=true → z.seen i=true) := by
  induction ok with
  | nil => exact ⟨valid,fun h => h⟩
  | @cons y _ _ c _ _ _ g _ ih =>
    have h := ih (safePost valid g)
    exact ⟨h.1, fun seen => h.2 ((Register.increases y c i).2.2 seen)⟩

theorem noRepeat (q y e i a b n es cs z u j k m)
    (first : commit q y e=some (.net i a b n)) (valid : Lawful (index q) y)
    (between : Course q (apply y (.net i a b n)) es cs z) :
    commit q z u ≠ some (.net i j k m) := by
  have moved := movement _ _ _ _ _ _ _ first
  have h := bound between (safePost valid ((commit_iff ..).mp first).2) i
  intro again
  have no := (movement _ _ _ _ _ _ _ again).2.2.1
  have used := h.2 moved.2.2.2.1
  simp [no] at used

theorem ceiling (q xs t cs z i c) (ok : inspect q xs t=some (cs,z))
    (right : (index q).rights i=some c) : z.money i+z.offset i ≤ c.b.units := by
  have all := ((inspect_iff ..).mp ok).2.2.2.2.2
  have start : Lawful (index q) {} := fun _ _ _ => Nat.zero_le _
  exact (bound all start i).1 i c right

end Dogma.Offset.Register.Audit.Catalog.Presented
