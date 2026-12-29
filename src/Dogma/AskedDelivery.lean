import Dogma.Defects





set_option autoImplicit false
namespace Dogma.AskedDelivery



structure Mandate where
  terms : Bond
  due : Moment
  order : Item Actor.Order
  deriving DecidableEq, Repr

structure History where
  debt : Bond
  due : Moment
  asked : Mandate
  rows : List (Item Delivery)
  asOf : Moment
  complete : Bool
  jobs : List Actor.Employment := []
  deriving DecidableEq, Repr

def History.agent (h : History) := h.asked.order.what.performer

def frame (h : History) (e : Item Delivery) : Actor.Frame :=
  ⟨h.debt, e, h.jobs, [h.asked.order]⟩



def planned (h : History) : Actor.Frame :=
  frame h ⟨0, h.debt.deal, h.due,
    ⟨h.debt.key, h.agent, h.debt.creditor, h.debt.object, h.debt.units⟩⟩

def material : Object → Bool
  | .thing _ | .work _ => true
  | _ => false

theorem material_iff (o) :
    material o = true ↔ (∃ n, o = .thing n) ∨ (∃ n, o = .work n) := by
  cases o <;> simp [material]


def receipts (h : History) (t : Moment) :=
  h.rows.filter fun e =>
    Defects.arrived ⟨frame h e, true, false, false, false, h.due, t⟩

def Arrived (h : History) (t : Moment) (e : Item Delivery) : Prop :=
  e ∈ h.rows ∧ e.time.through t = true ∧ e.deal = h.debt.deal ∧
  e.what.forKey = h.debt.key ∧ e.what.recipient = h.debt.creditor ∧ 0 < e.what.units

theorem receipts_iff (h t e) : e ∈ receipts h t ↔ Arrived h t e := by
  simp [receipts, List.mem_filter, Defects.arrival_iff, frame, Arrived]

def visible (h : History) := h.rows.filter fun e => e.time.through h.asOf



def valid (h : History) : Bool :=
  h.complete && h.due.earlier h.asOf &&
  h.asked.terms == h.debt && h.asked.due == h.due &&
  h.debt.debtor != h.debt.creditor && h.debt.conduct == .doAct &&
  material h.debt.object && decide (0 < h.debt.units) &&
  Defects.orderedBy (planned h) && (planned h).remote &&
  Trace.ordered (visible h) &&
  (visible h).all (fun e => e.uid != h.asked.order.uid) &&
  (receipts h h.asOf).all (fun e => (frame h e).assigned && (frame h e).remote)

def Valid (h : History) : Prop :=
  h.complete = true ∧ h.due.earlier h.asOf = true ∧
  h.asked.terms = h.debt ∧ h.asked.due = h.due ∧
  h.debt.debtor ≠ h.debt.creditor ∧ h.debt.conduct = .doAct ∧
  ((∃ n, h.debt.object = .thing n) ∨ (∃ n, h.debt.object = .work n)) ∧
  0 < h.debt.units ∧ Defects.Ordered (planned h) ∧ Actor.Outsider (planned h) ∧
  Trace.Admissible (visible h) ∧ (∀ e ∈ visible h, e.uid ≠ h.asked.order.uid) ∧
  ∀ e, Arrived h h.asOf e → Actor.Commissioned (frame h e) ∧ Actor.Outsider (frame h e)

theorem valid_iff (h) : valid h = true ↔ Valid h := by
  simp [valid, Valid, material_iff, Defects.byDeadline, Actor.remote_iff,
    Trace.ordered_iff, List.all_eq_true, receipts_iff, Actor.assigned_iff, and_assoc]

theorem mandate_before (h) (ok : Valid h) :
    Actor.Instruction h.debt (planned h).proposal h.asked.order ∧
    h.asked.order.time.earlier h.due = true := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,before,⟨z,mem,ins⟩⟩,_⟩ := ok
  have early := before z (List.mem_filter.mpr ⟨mem,ins.2.2.2.2.2.1⟩) ins
  have eq : z = h.asked.order := by simpa [planned, frame] using mem
  subst z
  exact ⟨ins, early⟩

theorem actual_agent (h t e) (ok : Valid h) (seen : t.through h.asOf = true)
    (recorded : Arrived h t e) :
    e.what.giver = h.agent ∧ h.asked.order.time.earlier e.time = true ∧
    Actor.Outsider (frame h e) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,all⟩ := ok
  obtain ⟨m,u,v⟩ := recorded
  have now : e.time.through h.asOf = true := by
    simp only [Moment.through_iff] at u seen ⊢
    omega
  obtain ⟨c,o⟩ := all e ⟨m,now,v⟩
  obtain ⟨_,z,mem,i,_,before⟩ := Actor.visibleOrder _ c
  have eq : z = h.asked.order := by simpa [planned, frame] using mem
  subst z
  exact ⟨i.2.2.1.symm, before, o⟩




def post (h : History) (e : Item Delivery) := (frame h e).asDebtor

def book (h : History) := h.rows.map (post h)

theorem counted_iff (h t e) (ok : Valid h) (seen : t.through h.asOf = true)
    (mem : e ∈ h.rows) :
    ((post h e).time.through t = true ∧ Qualifies h.debt (post h e)) ↔
    Arrived h t e ∧ e.what.giver = h.agent ∧ e.what.object = h.debt.object := by
  have mode := ok.2.2.2.2.2.1
  rw [← direct_iff]
  simp only [post, Actor.Frame.asDebtor, frame, Bond.direct, mode, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨time,⟨⟨⟨⟨⟨⟨_,deal⟩,key⟩,_⟩,who⟩,obj⟩,pos⟩⟩
    have r : Arrived h t e := ⟨mem,time,deal,key,who,pos⟩
    exact ⟨r,(actual_agent h t e ok seen r).1,obj⟩
  · rintro ⟨⟨_,time,deal,key,who,pos⟩,_,obj⟩
    exact ⟨time,⟨⟨⟨⟨⟨⟨True.intro,deal⟩,key⟩,True.intro⟩,who⟩,obj⟩,pos⟩⟩

def foreignAtTerm (h : History) :=
  (receipts h h.due).any fun e => e.what.object != h.debt.object

def Other (h : History) :=
  ∃ e, Arrived h h.due e ∧ e.what.object ≠ h.debt.object

theorem foreign_iff (h) : foreignAtTerm h = true ↔ Other h := by
  simp [foreignAtTerm, List.any_eq_true, receipts_iff, Other]

structure Figures where
  initial : Account
  current : Account
  other : Bool
  deriving DecidableEq, Repr

def measure (h : History) : Figures :=
  ⟨balance h.debt h.due (book h), balance h.debt h.asOf (book h), foreignAtTerm h⟩

def calculate (h : History) : Option Figures :=
  if valid h then some (measure h) else none



def At (h : History) (t : Moment) (a : Account) : Prop :=
  ∃ n, Received h.debt t (book h) n ∧ Balances h.debt.units n a

def Accounting (h : History) (f : Figures) :=
  Valid h ∧ At h h.due f.initial ∧ At h h.asOf f.current ∧ (f.other = true ↔ Other h)

theorem calculate_iff (h f) : calculate h = some f ↔ Accounting h f := by
  cases f with
  | mk a b o =>
    have other : foreignAtTerm h = o ↔ (o = true ↔ Other h) := by
      rw [← foreign_iff]
      cases o <;> cases foreignAtTerm h <;> simp
    simp [calculate, Defects.if_result, valid_iff, measure, Accounting, At,
      balance_iff, other, and_assoc]

theorem bounds (h f) (res : calculate h = some f) :
    f.current.openAmount ≤ f.initial.openAmount ∧
    f.initial.credited + f.initial.openAmount = h.debt.units ∧
    f.current.credited + f.current.openAmount = h.debt.units := by
  obtain ⟨ok,⟨_,_,a,_⟩,⟨_,_,b,_⟩,_⟩ := (calculate_iff ..).mp res
  have le : h.due.through h.asOf = true := by simp [Moment.through,ok.2.1]
  have eq : measure h = f := by simpa [calculate,(valid_iff _).mpr ok] using res
  exact ⟨by rw [← eq]; exact decreasing h.debt (book h) _ _ le,a,b⟩



theorem shortage_iff (h f) (res : calculate h = some f) :
    0 < f.initial.openAmount ↔
    ∃ n, Received h.debt h.due (book h) n ∧ n < h.debt.units := by
  obtain ⟨_,⟨n,r,a,b,c⟩,_⟩ := (calculate_iff ..).mp res
  constructor
  · exact fun _ => ⟨n,r,by omega⟩
  · rintro ⟨m,q,lt⟩
    have eq := ((received_iff ..).mpr r).symm.trans ((received_iff ..).mpr q)
    omega


inductive Kind where
  | covered | missing | short | wrong | mixed
  deriving DecidableEq, Repr

def Figures.kind (f : Figures) : Kind :=
  if f.initial.openAmount = 0 then .covered
  else if f.initial.credited = 0 then
    if f.other then .wrong else .missing
  else if f.other then .mixed else .short

def TypeOf (f : Figures) : Kind → Prop
  | .covered => f.initial.openAmount = 0
  | .missing => 0 < f.initial.openAmount ∧ f.initial.credited = 0 ∧ f.other = false
  | .short => 0 < f.initial.openAmount ∧ 0 < f.initial.credited ∧ f.other = false
  | .wrong => 0 < f.initial.openAmount ∧ f.initial.credited = 0 ∧ f.other = true
  | .mixed => 0 < f.initial.openAmount ∧ 0 < f.initial.credited ∧ f.other = true

theorem kind_iff (f k) : Figures.kind f = k ↔ TypeOf f k := by
  cases k <;> cases o : f.other <;> simp [Figures.kind, TypeOf, o] <;>
    (repeat' split) <;> simp_all <;> try omega

theorem positive_iff (b : Bond) (t : Moment) (es : List (Item Delivery)) :
    0 < volume b t es ↔ ∃ e ∈ es, e.time.through t = true ∧ Qualifies b e := by
  induction es with
  | nil => simp [volume]
  | cons a es ih =>
    have plus (x y : Nat) : 0 < x + y ↔ 0 < x ∨ 0 < y := by omega
    rw [volume, plus, ih]
    have head : (0 < if a.time.through t = true ∧ b.direct a = true then
        a.what.units else 0) ↔ a.time.through t = true ∧ Qualifies b a := by
      rw [← direct_iff]
      split
      · next h => exact ⟨fun _ => h, fun _ => ((direct_iff _ _).mp h.2).2.2.2⟩
      · next h => simp [h]
    rw [head]
    constructor
    · rintro (x | ⟨e,m,r⟩)
      · exact ⟨a, List.mem_cons_self .., x⟩
      · exact ⟨e,List.mem_cons_of_mem _ m,r⟩
    · rintro ⟨e,m,r⟩
      rcases List.mem_cons.mp m with rfl|k
      · exact .inl r
      · exact .inr ⟨e,k,r⟩

theorem credited_iff (h f) (res : calculate h = some f) :
    0 < f.initial.credited ↔ ∃ e, Arrived h h.due e ∧ e.what.object = h.debt.object := by
  have ok := ((calculate_iff ..).mp res).1
  have seen : h.due.through h.asOf = true := by simp [Moment.through,ok.2.1]
  have eq : measure h = f := by simpa [calculate,(valid_iff _).mpr ok] using res
  have pos := ok.2.2.2.2.2.2.2.1
  have credit : 0 < f.initial.credited ↔ 0 < volume h.debt h.due (book h) := by
    rw [← eq]
    simp only [measure, balance, settle]
    omega
  rw [credit,positive_iff,book]
  constructor
  · rintro ⟨x,m,v⟩
    obtain ⟨e,k,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,_,o⟩ := (counted_iff h _ e ok seen k).mp v
    exact ⟨e,a,o⟩
  · rintro ⟨e,a,o⟩
    exact ⟨post h e,List.mem_map.mpr ⟨e,a.1,rfl⟩,
      (counted_iff h _ e ok seen a.1).mpr ⟨a,(actual_agent _ _ _ ok seen a).1,o⟩⟩

theorem missing_iff (h f) (res : calculate h = some f) :
    f.kind = .missing ↔ ¬ ∃ e, Arrived h h.due e := by
  have right := credited_iff _ _ res
  obtain ⟨ok,_,_,other⟩ := (calculate_iff ..).mp res
  have pos := ok.2.2.2.2.2.2.2.1
  have total := (bounds _ _ res).2.1
  rw [kind_iff,TypeOf]
  constructor
  · rintro ⟨_,z,no⟩ ⟨e,a⟩
    by_cases g : e.what.object = h.debt.object
    · have p := right.mpr ⟨e,a,g⟩
      omega
    · have p := other.mpr ⟨e,a,g⟩
      simp [no] at p
  · intro none
    have z : ¬ 0 < f.initial.credited := fun g =>
      let ⟨e,a,_⟩ := right.mp g
      none ⟨e,a⟩
    refine ⟨by omega,by omega,?_⟩
    rw [← Bool.not_eq_true,other]
    exact fun ⟨e,a,_⟩ => none ⟨e,a⟩



theorem one_receipt (h f e) (res : calculate h = some f)
    (single : h.rows = [e]) (here : Arrived h h.due e) :
    f.initial = settle h.debt.units (if e.what.object = h.debt.object then e.what.units else 0) ∧
    (f.other = true ↔ e.what.object ≠ h.debt.object) := by
  obtain ⟨ok,_,_,alien⟩ := (calculate_iff ..).mp res
  have mode := ok.2.2.2.2.2.1
  have parts := here
  obtain ⟨_,t,d,k,r,n⟩ := parts
  constructor
  · have eq : measure h = f := by simpa [calculate,(valid_iff _).mpr ok] using res
    rw [← eq]
    simp [measure,balance,book,single,volume,post,Actor.Frame.asDebtor,frame,
      Bond.direct,t,mode,d,k,r,n]
  · rw [alien]
    constructor
    · rintro ⟨x,a,u⟩
      have eq : x = e := by simpa [single] using a.1
      exact eq ▸ u
    · exact fun u => ⟨e,here,u⟩

theorem single_short (h f e) (res : calculate h = some f) (single : h.rows = [e])
    (here : Arrived h h.due e) (obj : e.what.object = h.debt.object) :
    f.kind = .short ↔ e.what.units < h.debt.units := by
  obtain ⟨b,o⟩ := one_receipt _ _ _ res single here
  have n := here.2.2.2.2.2
  have no : f.other = false := by rw [← Bool.not_eq_true,o]; simp [obj]
  rw [kind_iff,TypeOf,b,if_pos obj]
  simp [settle,no]
  omega

theorem single_wrong (h f e) (res : calculate h = some f) (single : h.rows = [e])
    (here : Arrived h h.due e) :
    f.kind = .wrong ↔ e.what.object ≠ h.debt.object := by
  obtain ⟨b,o⟩ := one_receipt _ _ _ res single here
  have n := ((calculate_iff ..).mp res).1.2.2.2.2.2.2.2.1
  rw [kind_iff,TypeOf,b,o]
  by_cases eq : e.what.object = h.debt.object <;> simp [eq,settle,n]

end Dogma.AskedDelivery
