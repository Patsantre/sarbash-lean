import Dogma.AskedDelivery
import Dogma.OrderWork





set_option autoImplicit false
namespace Dogma.AskedDelivery
open Redress.Actors (Destination route)



structure Statute where
  missing : Evidence
  short : Evidence
  wrong : Evidence
  mixed : Evidence
  deriving DecidableEq, Repr

def Statute.atKind (s : Statute) : Kind → Evidence
  | .covered => .no
  | .missing => s.missing
  | .short => s.short
  | .wrong => s.wrong
  | .mixed => s.mixed




structure File where
  mandate : Mandate
  timely : List (Item Delivery)
  link : Defects.Link
  special : Statute
  within313 : Evidence
  deriving DecidableEq, Repr

def fits (h : History) (a : File) :=
  a.mandate == h.asked && a.timely == receipts h h.due &&
  a.link.order == h.asked.order.uid && a.link.debt == h.debt.key &&
  a.link.performer == h.agent && a.link.occasion == h.due

def Fits (h : History) (a : File) :=
  a.mandate = h.asked ∧ a.timely = receipts h h.due ∧
  a.link.order = h.asked.order.uid ∧ a.link.debt = h.debt.key ∧
  a.link.performer = h.agent ∧ a.link.occasion = h.due

theorem fits_iff (h a) : fits h a = true ↔ Fits h a := by
  simp [fits,Fits,and_assoc]

def defect (a : File) : Kind → Evidence
  | .missing | .covered => .no
  | _ => a.within313


def select (h : History) (a : File) (v : Defects.Reading) (f : Figures) : Destination :=
  if f.initial.openAmount = 0 then .absent
  else if fits h a then
    match a.link.caused with
    | .unknown => .needFact
    | .conflict => .conflict
    | .no => .absent
    | .yes => route v h.debt.debtor h.agent (.entrusted true)
        (a.special.atKind f.kind) (defect a f.kind)
  else .needFact

structure Result where
  figures : Figures
  liable : Destination
  deriving DecidableEq, Repr

def evaluate (h : History) (a : File) (v : Defects.Reading) : Option Result :=
  (calculate h).map fun f => ⟨f,select h a v f⟩



def Choice (v : Defects.Reading) (d p : Person) (law qual : Evidence) : Destination → Prop
  | .party x =>
    law ≠ .conflict ∧ (v = .context ∨ qual ≠ .conflict) ∧
    (((law = .yes ∨ v = .literal ∧ qual = .yes) ∧ x = p) ∨
      (law = .no ∧ (v = .context ∨ qual = .no) ∧ x = d))
  | .needLaw => law = .unknown ∧ (v = .context ∨ qual = .unknown ∨ qual = .no)
  | .needFact => law = .no ∧ v = .literal ∧ qual = .unknown
  | .conflict => law = .conflict ∨ v = .literal ∧ qual = .conflict
  | .absent => False

theorem choice_iff (v d p law qual z) :
    route v d p (.entrusted true) law qual = z ↔ Choice v d p law qual z := by
  cases v <;> cases law <;> cases qual <;> cases z <;> simp [route,Choice] <;> exact eq_comm

def Allocation (h : History) (a : File) (v : Defects.Reading) (f : Figures) (z : Destination) :=
  (f.initial.openAmount = 0 ∧ z = .absent) ∨
  (0 < f.initial.openAmount ∧
    ((¬ Fits h a ∧ z = .needFact) ∨
      (Fits h a ∧
        ((a.link.caused = .no ∧ z = .absent) ∨
         (a.link.caused = .unknown ∧ z = .needFact) ∨
         (a.link.caused = .conflict ∧ z = .conflict) ∨
         (a.link.caused = .yes ∧ Choice v h.debt.debtor h.agent
            (a.special.atKind f.kind) (defect a f.kind) z)))))

theorem select_iff (h a v f z) : select h a v f = z ↔ Allocation h a v f z := by
  by_cases eq : f.initial.openAmount = 0
  · simp [select,Allocation,eq,eq_comm]
  have pos : 0 < f.initial.openAmount := by omega
  cases m : fits h a
  · simp [select,Allocation,eq,pos,← fits_iff,m,eq_comm]
  cases c : a.link.caused <;>
    simp [select,Allocation,eq,pos,← fits_iff,m,c,choice_iff] <;> exact eq_comm

theorem evaluate_iff (h a v f z) :
    evaluate h a v = some ⟨f,z⟩ ↔ Accounting h f ∧ Allocation h a v f z := by
  rw [← calculate_iff, ← select_iff]
  cases e : calculate h <;> simp [evaluate,e]
  exact fun e => by rw [e]

theorem outside_iff (h a v) : evaluate h a v = none ↔ ¬ Valid h := by
  cases eq : valid h <;> simp [evaluate,calculate,← valid_iff,eq]

theorem party_iff (h a v f p) :
    evaluate h a v = some ⟨f,.party p⟩ ↔
    Accounting h f ∧ 0 < f.initial.openAmount ∧ Fits h a ∧ a.link.caused = .yes ∧
    Choice v h.debt.debtor h.agent (a.special.atKind f.kind) (defect a f.kind) (.party p) := by
  simp [evaluate_iff,Allocation]

theorem context_iff (h a f p) :
    evaluate h a .context = some ⟨f,.party p⟩ ↔
    Accounting h f ∧ 0 < f.initial.openAmount ∧ Fits h a ∧ a.link.caused = .yes ∧
    ((a.special.atKind f.kind = .no ∧ p = h.debt.debtor) ∨
     (a.special.atKind f.kind = .yes ∧ p = h.agent)) := by
  rw [party_iff]
  cases a.special.atKind f.kind <;> simp [Choice]


theorem projection (h a v) :
    (evaluate h a v).map Result.figures = calculate h := by
  cases e : calculate h <;> simp [evaluate,e]

theorem no_transfer (h a v f p) (r : evaluate h a v = some ⟨f,.party p⟩) :
    h.debt.answer.against = h.debt.debtor ∧
    h.debt.answer.against ≠ h.agent ∧
    (¬∃ b ∈ Assumption.oweDelivery .delegate h.debt h.agent, b.debtor = h.agent) ∧
    (∃ b ∈ Assumption.oweDelivery .replacement h.debt h.agent, b.debtor = h.agent) := by
  have ok := ((party_iff ..).mp r).1.1
  obtain ⟨_,_,_,_,_,_,_,_,_,outsider,_⟩ := ok
  have ne : h.agent ≠ h.debt.debtor := outsider.1
  refine ⟨rfl, Ne.symm ne,?_,?_⟩
  · rw [Assumption.distinct _ _ _ ne]
    simp
  · exact (Assumption.distinct _ _ _ ne).mpr (.inl rfl)



theorem same_record (h g a v w f k p q)
    (r : evaluate h a v = some ⟨f,.party p⟩)
    (s : evaluate g a w = some ⟨k,.party q⟩) :
    h.debt = g.debt ∧ h.due = g.due ∧ h.asked = g.asked ∧
    receipts h h.due = receipts g g.due := by
  obtain ⟨⟨⟨_,_,bill,term,_⟩,_⟩,_,⟨m,u,_⟩,_⟩ := (party_iff ..).mp r
  obtain ⟨⟨⟨_,_,bill',term',_⟩,_⟩,_,⟨n,z,_⟩,_⟩ := (party_iff ..).mp s
  have eq := m.symm.trans n
  exact ⟨by rw [← bill,← bill',eq],by rw [← term,← term',eq],eq,u.symm.trans z⟩

theorem missing_agreement (h a f) (miss : f.kind = .missing) :
    select h a .literal f = select h a .context f := by
  cases l : a.special.missing <;>
    simp [select,miss,defect,Statute.atKind,route,l]



theorem divergence (h a f) (ok : Accounting h f) (gap : 0 < f.initial.openAmount)
    (e : Fits h a) (c : a.link.caused = .yes)
    (no : a.special.atKind f.kind = .no) (bad : defect a f.kind = .yes) :
    evaluate h a .context = some ⟨f,.party h.debt.debtor⟩ ∧
    evaluate h a .literal = some ⟨f,.party h.agent⟩ ∧ h.debt.debtor ≠ h.agent := by
  obtain ⟨_,_,_,_,_,_,_,_,_,o,_⟩ := ok.1
  exact ⟨(context_iff ..).mpr ⟨ok,gap,e,c,.inl ⟨no,rfl⟩⟩,
    (party_iff ..).mpr ⟨ok,gap,e,c,by simp [Choice,no,bad]⟩, Ne.symm o.1⟩

theorem last_volume (b : Bond) (t : Moment) (es : List (Item Delivery))
    (x : Item Delivery) :
    volume b t (es ++ [x]) =
      volume b t es + (if x.time.through t = true ∧ b.direct x = true then x.what.units else 0) := by
  induction es with
  | nil => simp [volume]
  | cons y ys ih =>
    change volume b t (y :: (ys ++ [x])) = _
    rw [volume,volume,ih,Nat.add_assoc]

theorem unchanged_if_late (b : Bond) (t : Moment) (es : List (Item Delivery))
    (x : Item Delivery) (late : t.earlier x.time = true) :
    volume b t (es ++ [x]) = volume b t es := by
  have cut : x.time.through t = false := by
    rw [Moment.before_iff] at late
    rw [← Bool.not_eq_true,Moment.through_iff]
    omega
  rw [last_volume]
  simp [cut]

def append (h : History) (e : Item Delivery) := {h with rows := h.rows ++ [e]}

theorem later (h : History) (e : Item Delivery) (late : h.due.earlier e.time = true) :
    (measure (append h e)).initial = (measure h).initial ∧
    receipts (append h e) h.due = receipts h h.due := by
  have cut : e.time.through h.due = false := by
    rw [Moment.before_iff] at late
    rw [← Bool.not_eq_true,Moment.through_iff]
    omega
  constructor
  · change settle h.debt.units (volume h.debt h.due ((h.rows ++ [e]).map (post h))) = _
    rw [List.map_append]
    exact congrArg (settle h.debt.units) (unchanged_if_late h.debt h.due (book h) (post h e) late)
  · have omit (p : Item Delivery → Bool) (xs : List (Item Delivery)) (bad : p e = false) :
        (xs ++ [e]).filter p = xs.filter p := by
      induction xs with
      | nil => simp [bad]
      | cons x xs ih =>
        change (x :: (xs ++ [e])).filter p = _
        simp only [List.filter,ih]
    unfold receipts
    apply omit _ h.rows
    simp [Defects.arrived,frame,cut]



theorem preserved (h : History) (e : Item Delivery) (a v f z k w)
    (late : h.due.earlier e.time = true)
    (r : evaluate h a v = some ⟨f,z⟩)
    (s : evaluate (append h e) a v = some ⟨k,w⟩) :
    k.initial = f.initial ∧ k.other = f.other ∧ k.kind = f.kind ∧ w = z := by
  obtain ⟨i,t⟩ := later h e late
  have form (g : History) (x y) (ok : evaluate g a v = some ⟨x,y⟩) :
      measure g = x ∧ select g a v x = y := by
    obtain ⟨u,d⟩ := (evaluate_iff ..).mp ok
    exact ⟨by simpa [calculate,(valid_iff _).mpr u.1] using (calculate_iff ..).mpr u,
      (select_iff ..).mpr d⟩
  obtain ⟨rfl,rfl⟩ := form h _ _ r
  obtain ⟨rfl,rfl⟩ := form (append h e) _ _ s
  have o : (measure (append h e)).other = (measure h).other :=
    congrArg (fun es => List.any es (fun x : Item Delivery => x.what.object != h.debt.object)) t
  have j : (measure (append h e)).kind = (measure h).kind := by simp [Figures.kind,i,o]
  have m : fits (append h e) a = fits h a := by
    unfold fits
    rw [show (append h e).due = h.due from rfl,t]
    rfl
  refine ⟨i,o,j,?_⟩
  simp only [select,i,m,j]
  rfl



theorem top_up (h : History) (e : Item Delivery) (f k)
    (late : h.due.earlier e.time = true)
    (arr : Arrived (append h e) h.asOf e)
    (r : calculate h = some f) (s : calculate (append h e) = some k) :
    k.initial = f.initial ∧ k.current.openAmount =
      f.current.openAmount - (if e.what.object = h.debt.object then e.what.units else 0) := by
  have ok := ((calculate_iff ..).mp r).1
  have more := ((calculate_iff ..).mp s).1
  have x : measure h = f := by simpa [calculate,(valid_iff _).mpr ok] using r
  have y : measure (append h e) = k := by simpa [calculate,(valid_iff _).mpr more] using s
  rw [← x,← y]
  refine ⟨(later h e late).1,?_⟩
  obtain ⟨_,time,deal,key,recipient,pos⟩ := arr
  change e.deal = h.debt.deal at deal
  change e.what.forKey = h.debt.key at key
  change e.what.recipient = h.debt.creditor at recipient
  have mode := ok.2.2.2.2.2.1
  change h.debt.units - volume h.debt h.asOf ((h.rows ++ [e]).map (post h)) =
    (h.debt.units - volume h.debt h.asOf (book h)) - _
  rw [List.map_append]
  change h.debt.units - volume h.debt h.asOf (book h ++ [post h e]) = _
  rw [last_volume]
  have right : h.debt.direct (post h e) = true ↔ e.what.object = h.debt.object := by
    simp [post,frame,Actor.Frame.asDebtor,Bond.direct,mode,deal,key,recipient,pos]
  simp only [right,Nat.sub_sub]
  simp only [post,frame,Actor.Frame.asDebtor,time,true_and]

open Redress.Actors.Work (Job)



def extend (j : Job) (m : Mandate) (more : List (Item Delivery)) (complete : Bool) : History :=
  ⟨j.frame.principal,j.due,m,(if j.delivered then [j.frame.proposal] else []) ++ more,
    j.asOf,complete,j.frame.jobs⟩



def fromJob (j : Job) (m : Mandate) (more : List (Item Delivery)) (complete : Bool)
    (a : File) (v : Defects.Reading) : Option Result :=
  if j.personal = [] ∧ j.frame.directions = [m.order] then
    evaluate (extend j m more complete) a v
  else none

theorem fromJob_iff (j m more complete a v f z) :
    fromJob j m more complete a v = some ⟨f,z⟩ ↔
    j.personal = [] ∧ j.frame.directions = [m.order] ∧
    Accounting (extend j m more complete) f ∧ Allocation (extend j m more complete) a v f z := by
  rw [fromJob,Defects.if_result,evaluate_iff,and_assoc]

end Dogma.AskedDelivery
