import Dogma.SalePartsTests




set_option autoImplicit false
namespace Dogma.SoloGrant
open Origin Specific

inductive Clause where
  | ownership
  | use
  | atAgreement
  deriving Repr, DecidableEq

structure Record where
  task : Bond
  clause : Clause
  version : Key
  deriving Repr, DecidableEq

structure Presentation where
  event : Item Delivery
  taken : Bool
  deriving Repr, DecidableEq

structure Case where
  instrument : Record
  file : List Record
  parties : Assembly
  signed : Moment
  owner : Person
  items : List Presentation
  asOf : Moment
  complete : Bool
  deriving Repr, DecidableEq

def obligation (c : Case) := c.instrument.task

def texts (c : Case) : List Proposal :=
  c.file.map fun a => ⟨a.version,none,.create a.task⟩

def creates (c : Case) (b : Bond) :=
  meeting c.parties (texts c) none (.create b) == some (.established b)

def properly (c : Case) (k : Key) :=
  let b := obligation c
  c.complete && c.signed.through c.asOf &&
  (c.file.filter (fun a => a.version == c.parties.draft)) == [c.instrument] &&
  creates c b && b.debtor != b.creditor && c.owner == b.debtor &&
  b.conduct == Mode.doAct && b.object == Object.thing k && b.units == 1

def Granted (c : Case) (k : Key) :=
  let b := obligation c
  c.complete=true ∧ c.signed.through c.asOf=true ∧
  c.file.filter (fun a => a.version == c.parties.draft)=[c.instrument] ∧
  ((texts c).filter (fun a => a.version == c.parties.draft) =
     [⟨c.parties.draft,none,.create b⟩] ∧
    CanChange ⟨.bilateral c.parties,false,false,0⟩ b ∧ b.basis=.agreement ∧ 0<b.units) ∧
  b.debtor≠b.creditor ∧ c.owner=b.debtor ∧ b.conduct=.doAct ∧
  b.object=.thing k ∧ b.units=1

theorem grant_iff (c k) : properly c k=true ↔ Granted c k := by
  simp [properly,Granted,creates,
    meeting_iff,Permitted,Formation,and_assoc]

theorem sole {c k} (g : Granted c k) (b : Bond) :
    creates c b=true ↔ b=obligation c := by
  have ok : creates c (obligation c)=true := by
    have a := (grant_iff ..).mpr g
    simp only [properly,Bool.and_eq_true,and_assoc] at a
    exact a.2.2.2.1
  constructor
  · intro h
    simp only [creates,beq_iff_eq] at h ok
    have same := (oneText _ _ _ _ _ _ _ _ h ok).2.1
    exact Change.create.inj same
  · rintro rfl
    exact ok

def counted (c : Case) := c.items.filter fun e => e.event.time.through c.asOf
def history (c : Case) := (counted c).map Presentation.event
def deliveries (c : Case) := ((counted c).filter Presentation.taken).map Presentation.event

def fits (c : Case) (e : Item Delivery) :=
  c.signed.earlier e.time && e.uid != (obligation c).source &&
    (obligation c).direct e && e.what.units == 1

def evidence (c : Case) :=
  Trace.ordered (history c) && (history c).all (fits c) &&
  Trace.ordered (deliveries c) && decide ((deliveries c).length ≤ 1)

def Inventory (c : Case) :=
  Trace.Admissible (history c) ∧
    (∀ e ∈ history c, c.signed.earlier e.time = true ∧ e.uid ≠ (obligation c).source ∧
      Qualifies (obligation c) e ∧ e.what.units=1) ∧
    Trace.Admissible (deliveries c) ∧ (deliveries c).length ≤ 1

theorem history_iff (c) : evidence c=true ↔ Inventory c := by
  simp [evidence,Inventory,Trace.ordered_iff,List.all_eq_true,fits,direct_iff,and_assoc]

theorem actual (c) (h : Inventory c) :
    Received (obligation c) c.asOf (deliveries c) (deliveries c).length := by
  have a (e) (m : e ∈ deliveries c) :
      e.time.through c.asOf=true ∧ Qualifies (obligation c) e ∧ e.what.units=1 := by
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp m
    have cnt := (List.mem_filter.mp y).1
    exact ⟨(List.mem_filter.mp cnt).2,
      (h.2.1 _ (List.mem_map.mpr ⟨x,cnt,rfl⟩)).2.2⟩
  have le := h.2.2.2
  generalize deliveries c = es at a le ⊢
  cases es with
  | nil => exact .start
  | cons e es =>
    cases es with
    | nil =>
      obtain ⟨cut,q,u⟩ := a _ (List.mem_cons_self ..)
      simpa only [u] using (Received.includeEvent Received.start cut q)
    | cons v vs => simp at le

end Dogma.SoloGrant
