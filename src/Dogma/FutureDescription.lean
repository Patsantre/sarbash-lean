import Dogma.FutureIdentityTransfer






set_option autoImplicit false
namespace Dogma.Cession.Prospect.FutureDescription
open Individual Named.General.Sums

inductive Limit where
  | birth | transfer
  deriving DecidableEq, Repr



inductive Way where
  | words (text : Description) (meaning : Meaning) (circle : Circle)
  | onlyLive
  | register (deal : Deal) (cell : Key)
  deriving DecidableEq, Repr

structure Version where
  document : Key
  first : Moment
  untilExcl : Option Moment
  assented : Option Bool
  way : Way
  deriving DecidableEq, Repr

structure Entry where
  document : Key
  cell : Key
  deal : Deal
  number : Key
  fixed : Moment
  received : Moment
  deriving DecidableEq, Repr

structure Input where
  terms : Agreement
  obligationBorn : Option Moment
  target : Sale
  versions : List Version
  textComplete : Bool
  entry : Option Entry
  book : Book
  seen : Moment
  deriving Repr

inductive Gap where
  | origin | chronology | original | assent | versions | date
  | entry | source | proof | ledger | order
  deriving DecidableEq, Repr

inductive Defect where
  | missing | late | empty | noMatch | multiple | other
  deriving DecidableEq, Repr

inductive Stop where
  | outside | ask (what : Gap) | fails (why : Defect)
  deriving DecidableEq, Repr

inductive Result (α : Type) where
  | ok (a : α) | stop (why : Stop)
  deriving DecidableEq, Repr

variable {α β : Type}

theorem guard_ok (p : Prop) [Decidable p] (e : Stop) (q : Result α) (a : α) :
    (if p then Result.stop e else q) = .ok a ↔ ¬p ∧ q = .ok a := by
  split <;> simp_all

def nextStep (s : Result α) (k : α → Result β) : Result β :=
  match s with
  | .ok a => k a
  | .stop e => .stop e



def duty (i : Input) : Result Unit :=
  match i.obligationBorn with
  | none => .stop (.ask .origin)
  | some b =>
    if !(b.through i.target.born && i.target.born.through i.seen) ||
        b == i.terms.agreed then .stop (.ask .chronology)
    else if i.terms.agreed.earlier b then .ok ()
    else .stop .outside

def Applies (i : Input) :=
  ∃ b, i.obligationBorn = some b ∧ i.terms.agreed.earlier b = true ∧
    b.through i.target.born = true ∧ i.target.born.through i.seen = true

theorem duty_iff (i) : duty i = .ok () ↔ Applies i := by
  cases h : i.obligationBorn with
  | none => simp [duty,h,Applies]
  | some b =>
    have ne : i.terms.agreed.earlier b = true → b ≠ i.terms.agreed := by
      rintro t rfl
      simp [Moment.before_iff] at t
    simp [duty,h,Applies]
    split
    · rename_i z
      simp
      intro u a
      apply Bool.eq_false_iff.mpr
      intro c
      simp [ne u,a,c] at z
    split <;> simp_all



def current (a : Agreement) (v : Version) :=
  v.document == a.id && v.first.through a.agreed &&
    (v.untilExcl.all (a.agreed.earlier ·)) && v.assented != some false

def AtSigning (a : Agreement) (v : Version) :=
  v.document = a.id ∧ v.first.through a.agreed = true ∧
    (∀ u, v.untilExcl = some u → a.agreed.earlier u = true) ∧ v.assented ≠ some false

theorem current_iff (a v) : current a v = true ↔ AtSigning a v := by
  cases h : v.untilExcl <;> simp [current,AtSigning,h,Option.all,and_assoc]

def originals (i : Input) := i.versions.filter (current i.terms)

theorem originals_iff (i v) :
    v ∈ originals i ↔ v ∈ i.versions ∧ AtSigning i.terms v := by
  simp [originals,List.mem_filter,current_iff]

def signed (i : Input) : Result Way :=
  if !i.textComplete then .stop (.ask .original) else
  match originals i with
  | [] => .stop (.fails .missing)
  | [v] => if v.assented == some true then .ok v.way else .stop (.ask .assent)
  | _::_::_ => .stop (.ask .versions)

def Signed (i : Input) (w : Way) :=
  i.textComplete = true ∧ ∃ v, originals i = [v] ∧ v.assented = some true ∧ v.way = w

theorem signed_iff (i w) : signed i = .ok w ↔ Signed i w := by
  cases h : i.textComplete <;> simp [signed,h,Signed]
  cases originals i with
  | nil => simp
  | cons v vs => cases vs <;> simp
                 split <;> simp_all

theorem inDocument (i w) (h : Signed i w) :
    ∃ v ∈ i.versions, AtSigning i.terms v ∧ v.assented = some true ∧ v.way = w := by
  obtain ⟨_,v,e,a,k⟩ := h
  have m := (originals_iff i v).mp (by rw [e]; simp)
  exact ⟨v,m.1,m.2,a,k⟩

theorem laterUnchanged (i : Input) (v : Version)
    (after : i.terms.agreed.earlier v.first = true) :
    signed {i with versions:=i.versions ++ [v]} = signed i := by
  have miss : current i.terms v = false := by
    rw [← Bool.not_eq_true,current_iff]
    intro h
    have t := h.2.1
    rw [Moment.through_iff] at t
    rw [Moment.before_iff] at after
    omega
  have ext (vs : List Version) :
      (vs ++ [v]).filter (current i.terms) = vs.filter (current i.terms) := by
    induction vs with
    | nil => simp [miss]
    | cons u vs ih => simp only [List.cons_append,List.filter_cons,ih]
  simp [signed,originals,ext]


def deadline (i : Input) : Limit → Option Moment
  | .birth => some i.target.born
  | .transfer => whenAt i.terms i.target i.target.born

theorem noDelay (i : Input) (h : Applies i) (law : i.terms.special = .ordinary)
    (delay : i.terms.waitUntil = none) :
    deadline i .transfer = deadline i .birth := by
  obtain ⟨b,_,before,byBirth,_⟩ := h
  apply immediately _ _ _ law delay
  simp only [Moment.through_iff,Moment.before_iff] at before byBirth ⊢
  omega

structure Test where
  method : Method
  clause : Clause
  deriving DecidableEq, Repr

def form (i : Input) (r : Limit) (t : Moment) (m : Method) (d : Description)
    (basis : Meaning) (c : Circle) : Test :=
  ⟨m,⟨i.terms,d,.one,basis,t,if r = .birth then .birth else .transfer,.future,c⟩⟩



def prepare (i : Input) (r : Limit) (t : Moment) : Way → Result Test
  | .words d b c => .ok (form i r t .described d b c)
  | .onlyLive => .ok (form i r t .soleLive {seller:=i.terms.seller} .nominal .live)
  | .register d k =>
    match i.entry with
    | none => .stop (.ask .entry)
    | some e =>
      if e.document != i.terms.id || e.cell != k || e.deal != d then .stop (.ask .source)
      else if e.received.earlier e.fixed then .stop (.ask .chronology)
      else if !e.received.through i.seen then .stop (.ask .proof)
      else if !e.fixed.through t then .stop (.fails .late)
      else .ok (form i r t .described
        {seller:=i.terms.seller,deal:=some d,key:=some e.number} .nominal .live)

def FromCell (i : Input) (d : Deal) (k : Key) (e : Entry) :=
  i.entry = some e ∧ e.document = i.terms.id ∧ e.cell = k ∧ e.deal = d ∧
    e.received.earlier e.fixed = false ∧ e.received.through i.seen = true

def Prepared (i : Input) (r : Limit) (t : Moment) (w : Way) (q : Test) :=
  match w with
  | .words d b c => q = form i r t .described d b c
  | .onlyLive => q = form i r t .soleLive {seller:=i.terms.seller} .nominal .live
  | .register d k =>
    ∃ e, FromCell i d k e ∧ e.fixed.through t = true ∧
      q = form i r t .described
        {seller:=i.terms.seller,deal:=some d,key:=some e.number} .nominal .live

theorem prepare_iff (i r t w q) : prepare i r t w = .ok q ↔ Prepared i r t w q := by
  cases w with
  | words | onlyLive => simp [prepare,Prepared,eq_comm]
  | register d k =>
    cases h : i.entry with
    | none => simp [prepare,Prepared,FromCell,h]
    | some e =>
      simp [prepare,Prepared,FromCell,h,guard_ok,and_assoc]
      intros
      exact eq_comm

theorem splitWindow (i : Input) (d k e) (src : FromCell i d k e)
    (t : Moment) (dt : deadline i .transfer = some t) :
    (prepare i .birth i.target.born (.register d k) = .stop (.fails .late) ∧
      ∃ q, prepare i .transfer t (.register d k) = .ok q) ↔
    i.target.born.through t = true ∧ i.target.born.earlier e.fixed = true ∧
      e.fixed.through t = true := by
  obtain ⟨a,b,c,g,o,s⟩ := src
  have through := (never_early _ _ _ _ dt).1
  simp [prepare,a,b,c,g,o,s,guard_ok,through]
  intro _
  rw [Bool.eq_iff_iff]
  simp [← Bool.not_eq_true,Moment.through_iff,Moment.before_iff]
  <;> omega



def reliable (i : Input) (w : Clause) :=
  let t := w.date
  let x := i.target
  let j := i.book
  x.right.b.creditor == i.terms.seller && decide (x ∈ j.claims) &&
    t.through i.seen && j.complete && timing .strict w x &&
    t == compared w x t && w.terms.seller == w.wording.seller &&
    Many.distinct ((stock j.claims t).map pair) && posted w j t

def Data (i : Input) (w : Clause) :=
  i.target.right.b.creditor = i.terms.seller ∧ i.target ∈ i.book.claims ∧
    w.date.through i.seen = true ∧ Frame .strict w i.book i.target w.date

theorem reliable_iff (i w) : reliable i w = true ↔ Data i w := by
  have h : w.date.through w.date = true := by simp [Moment.through]
  simp only [reliable,Data,Frame,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    h,Many.distinct_iff,posted_iff,true_and,and_assoc]

def reason (before after : List Sale) : Stop :=
  if before != after then .ask .order else
    match after with
    | [] => .fails .noMatch
    | [_] => .fails .other
    | _::_::_ => .fails .multiple

def verify (i : Input) (q : Test) : Result Test :=
  let w := q.clause
  if !stipulated q.method w then .stop (.fails .empty)
  else if !reliable i w then .stop (.ask .ledger)
  else if identifies .strict q.method w i.book i.target then .ok q
  else .stop (reason (finalists .strict w (earlierCash w i.book))
                     (finalists .strict w i.book))

def UniqueTarget (i : Input) (q : Test) :=
  Warrant q.method q.clause ∧
    Only .strict q.clause (earlierCash q.clause i.book) i.target ∧
    Only .strict q.clause i.book i.target

theorem identifies_target (i q) (h : Data i q.clause) :
    identifies .strict q.method q.clause i.book i.target = true ↔ UniqueTarget i q :=
  identifies_iff _ _ _ _ _
    (smaller _ _ _ _ h.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1)

theorem verify_iff (i q z) :
    verify i q = .ok z ↔ q = z ∧ Data i q.clause ∧ UniqueTarget i q := by
  simp [verify,guard_ok,reliable_iff,stipulated_iff]
  by_cases h : Data i q.clause
  · have f := identifies_target i q h
    split
    · rename_i pos
      have k := f.mp pos
      simp [h,k,k.1]
    · rename_i neg
      simp [h,← f,neg]
  simp [h]

def inspectText (i : Input) (r : Limit) (w : Way) : Result Test :=
  match deadline i r with
  | none => .stop (.ask .date)
  | some t => nextStep (prepare i r t w) (verify i)


def assess (i : Input) (r : Limit) : Result Test :=
  nextStep (duty i) fun _ => nextStep (signed i) (inspectText i r)

def Basis (i : Input) (r : Limit) (q : Test) :=
  Applies i ∧ ∃ w, Signed i w ∧ ∃ t, deadline i r = some t ∧ Prepared i r t w q

def Complies (i : Input) (r : Limit) (q : Test) :=
  Basis i r q ∧ Data i q.clause ∧ UniqueTarget i q

theorem next_ok (s : Result α) (k : α → Result β) (b : β) :
    nextStep s k = .ok b ↔ ∃ a, s = .ok a ∧ k a = .ok b := by
  cases s <;> simp [nextStep]

theorem next_stop (s : Result α) (k : α → Result β) (e) :
    nextStep s k = .stop e ↔ s = .stop e ∨ ∃ a, s = .ok a ∧ k a = .stop e := by
  cases s <;> simp [nextStep]

theorem assess_iff (i r q) : assess i r = .ok q ↔ Complies i r q := by
  unfold assess
  simp only [next_ok]
  constructor
  · rintro ⟨⟨⟩,a,w,s,k⟩
    unfold inspectText at k
    split at k
    · contradiction
    rename_i t d
    obtain ⟨z,p,v⟩ := (next_ok ..).mp k
    obtain ⟨rfl,f,u⟩ := (verify_iff ..).mp v
    exact ⟨⟨(duty_iff _).mp a,w,(signed_iff ..).mp s,t,d,(prepare_iff ..).mp p⟩,f,u⟩
  rintro ⟨⟨a,w,s,t,d,p⟩,f,u⟩
  refine ⟨(),(duty_iff _).mpr a,w,(signed_iff ..).mpr s,?_⟩
  rw [inspectText,d]
  exact (next_ok ..).mpr ⟨q,(prepare_iff ..).mpr p,(verify_iff ..).mpr ⟨rfl,f,u⟩⟩

theorem basis_run (i r q) (h : Basis i r q) : assess i r = verify i q := by
  obtain ⟨a,w,s,t,d,p⟩ := h
  simp only [assess,(duty_iff _).mpr a,nextStep,(signed_iff ..).mpr s,
    inspectText,d,(prepare_iff ..).mpr p]



theorem later_assess (i : Input) (v : Version) (r)
    (after : i.terms.agreed.earlier v.first = true) :
    assess {i with versions:=i.versions ++ [v]} r = assess i r := by
  unfold assess
  rw [laterUnchanged i v after]
  rfl



def First (p : Prop) (why e : Stop) (rest : Prop) :=
  (p ∧ why = e) ∨ (¬p ∧ rest)

private theorem stop_if (p : Prop) [Decidable p] (e f : Stop) (s : Result α) :
    (if p then Result.stop f else s) = .stop e ↔ First p f e (s = .stop e) := by
  split <;> simp_all [First]

def ScopeIssue (i : Input) (e : Stop) :=
  match i.obligationBorn with
  | none => Stop.ask .origin = e
  | some b =>
    First (¬(b.through i.target.born = true ∧ i.target.born.through i.seen = true) ∨
      b = i.terms.agreed) (.ask .chronology) e
      (i.terms.agreed.earlier b = false ∧ Stop.outside = e)

theorem duty_stop (i e) : duty i = .stop e ↔ ScopeIssue i e := by
  cases h : i.obligationBorn with
  | none => simp [duty,ScopeIssue,h]
  | some b =>
    simp only [duty,ScopeIssue,h,stop_if,Bool.or_eq_true,
      beq_iff_eq,Bool.not_eq_true,Bool.and_eq_true]
    cases i.terms.agreed.earlier b <;> cases b.through i.target.born <;>
      cases i.target.born.through i.seen <;> simp

def TextIssue (i : Input) (e : Stop) :=
  First (i.textComplete = false) (.ask .original) e
    (match originals i with
    | [] => Stop.fails .missing = e
    | [v] => v.assented ≠ some true ∧ Stop.ask .assent = e
    | _::_::_ => Stop.ask .versions = e)

theorem signed_stop (i e) : signed i = .stop e ↔ TextIssue i e := by
  cases h : i.textComplete <;> simp [signed,TextIssue,h,First]
  cases originals i with
  | nil => simp
  | cons v vs =>
    cases vs <;> simp
    split <;> simp_all

def ParameterIssue (i : Input) (t : Moment) (w : Way) (e : Stop) :=
  match w with
  | .register d k =>
    match i.entry with
    | none => Stop.ask .entry = e
    | some a =>
      First (a.document ≠ i.terms.id ∨ a.cell ≠ k ∨ a.deal ≠ d) (.ask .source) e
        (First (a.received.earlier a.fixed = true) (.ask .chronology) e
          (First (a.received.through i.seen = false) (.ask .proof) e
            (a.fixed.through t = false ∧ Stop.fails .late = e)))
  | _ => False

theorem prepare_stop (i r t w e) :
    prepare i r t w = .stop e ↔ ParameterIssue i t w e := by
  cases w with
  | words | onlyLive => simp [prepare,ParameterIssue]
  | register d k =>
    cases h : i.entry <;> simp [prepare,h,ParameterIssue,stop_if,or_assoc,First]

def SelectionIssue (i : Input) (q : Test) (e : Stop) :=
  First (¬ Warrant q.method q.clause) (.fails .empty) e
    (First (¬ Data i q.clause) (.ask .ledger) e
      (¬ UniqueTarget i q ∧
        reason (finalists .strict q.clause (earlierCash q.clause i.book))
          (finalists .strict q.clause i.book) = e))

theorem verify_stop (i q e) :
    verify i q = .stop e ↔ SelectionIssue i q e := by
  by_cases m : Warrant q.method q.clause
  · by_cases h : Data i q.clause
    · simp [verify,SelectionIssue,First,(stipulated_iff ..).mpr m,(reliable_iff ..).mpr h,
        h,m,← identifies_target i q h]
      split <;> simp_all
    simp [verify,SelectionIssue,First,← Bool.not_eq_true,reliable_iff,stipulated_iff,h,m]
  simp [verify,SelectionIssue,First,← Bool.not_eq_true,stipulated_iff,m]

def Blocked (i : Input) (r : Limit) (e : Stop) :=
  ScopeIssue i e ∨ Applies i ∧
    (TextIssue i e ∨ ∃ w, Signed i w ∧
      match deadline i r with
      | none => Stop.ask .date = e
      | some t => ParameterIssue i t w e ∨ ∃ q, Prepared i r t w q ∧ SelectionIssue i q e)

theorem assess_stop_iff (i r e) : assess i r = .stop e ↔ Blocked i r e := by
  have applyToUnit (u : Unit) : duty i = .ok u ↔ Applies i := by cases u; exact duty_iff i
  cases h : deadline i r <;>
    simp [assess,Blocked,inspectText,h,next_stop,applyToUnit,duty_stop,signed_iff,signed_stop,
      prepare_iff,prepare_stop,verify_stop]

end Dogma.Cession.Prospect.FutureDescription
