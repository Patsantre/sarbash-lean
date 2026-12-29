import Dogma.OffsetAsIssued
import Dogma.OffsetAddressed
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Offset.Register.Audit.Catalog
inductive Fault where
  | duplicateName
  | order
  | earlyData (events : List Key)
  | paper (issues : List (Key × Issue))
  | hearing (error : Dates.Fault)
  deriving Repr, DecidableEq

def problems (s : Source) (e : Event) : Option (Key × Issue) :=
  match e.what with
  | .payment _ => none
  | .delivery k _ => (verify s k).map fun u => (e.uid,u)
abbrev Results := List ((Bool × Bool) × Option (Roll × List Detail.Record))
def basis (s : Source) := grounds s.entries s.trade


def initial (v : Hearing.Policy) (f : Hearing.File) (t : Moment) :=
  if v.checkAt=.sent then f.d.notice.time
  else if v.view.early=.whenReceived then t else waitUntil f.d.active t

theorem noWait (x t) (u : Mature t x.term) : waitUntil x t=t := by
  have b := (due_iff ..).mpr u
  unfold waitUntil
  cases q : x.term with
  | missing | demand => rfl
  | on d =>
    simp [q,due] at b
    dsimp
    split
    · rfl
    rw [latest]
    split
    · rename_i a
      cases d
      cases t
      simp only [Moment.through_iff,Moment.mk.injEq] at *
      omega
    rfl

theorem fixedPoint (v f t) (m : Mature (initial v f t) f.d.passive.term) :
    Hearing.point v f t=initial v f t := by
  by_cases s : v.checkAt=.sent
  · simp [Hearing.point,initial,s]
  by_cases e : v.view.early=.whenReceived
  · simp [Hearing.point,initial,operative,s,e]
  simp only [initial,s,e,if_false] at m
  have u : (Hearing.adjusted v f).active=f.d.active := by
    simp [Hearing.adjusted];split <;> rfl
  have w : (Hearing.adjusted v f).passive.term=f.d.passive.term := by
    simp [Hearing.adjusted];split <;> rfl
  simp only [Hearing.point,initial,s,e,operative,if_false,u]
  exact noWait _ _ (by rwa [w])




def addresses (v : Hearing.Policy) (f : Hearing.File) :=
  identified (LocalKey.convert (LocalKey.labels f.d) f.d) &&
  address v.view.parties f.d && sameKind f.d.active f.d.passive

theorem addressable (v f) : addresses v f=true ↔
    LocalKey.Tied f.d ∧ Direction v.view.parties f.d ∧
    f.d.active.b.object=f.d.passive.b.object ∧
    ((∃ c, f.d.active.b.object=.money c) ∨ (∃ g, f.d.active.b.object=.thing g) ∧
      f.d.active.fungible=true ∧ f.d.passive.fungible=true) := by
  simp [addresses,identified_iff,LocalKey.tied_iff,direction_iff,kind_iff,and_assoc]

theorem required (v f t ok) (g : LocalKey.Admission v f t ok) : addresses v f=true :=
  (addressable ..).mpr ⟨g.2.2.2.1,g.2.2.2.2.1,g.2.2.2.2.2.1,g.2.2.2.2.2.2.1⟩

def sufficient (s : Source) (p : Policy) (e : Event) : Bool :=
  match e.what with
  | .payment _ => true
  | .delivery i who =>
    match s.copies i with
    | none => false
    | some c =>
      match s.acts c.act with
      | none => false
      | some f =>
        who != c.text.toParty || !addresses p.law (stamped f c e) ||
        ((basis s).setting (serial f.d.passive.b)).isSome ||
        due (initial p.law (stamped f c e) e.time) f.d.passive.term

theorem sufficient_iff (s p e i who c f) (msg : e.what=.delivery i who)
    (cp : s.copies i=some c) (fd : s.acts c.act=some f) :
    sufficient s p e=true ↔
      who≠c.text.toParty ∨ addresses p.law (stamped f c e)=false ∨ (∃ u, (basis s).setting (serial f.d.passive.b)=some u) ∨
      Mature (initial p.law (stamped f c e) e.time) f.d.passive.term := by
  cases a : (basis s).setting (serial f.d.passive.b) <;>
    simp [sufficient,msg,cp,fd,a,due_iff,or_assoc]

theorem otherAddressee (s p e i who c f) (msg : e.what=.delivery i who)
    (cp : s.copies i=some c) (fd : s.acts c.act=some f) (wrong : who≠c.text.toParty) :
    sufficient s p e=true :=
  (sufficient_iff s p e i who c f msg cp fd).mpr (.inl wrong)

def hearing (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment) :=
  Dates.Roles.review (basis s) (.grounded (docs s)) (register s) p v (common s.entries s.bar)
    (es.map action) d

def review (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment) :
    Except Fault Results :=
  let xs := through es d
  let errs := xs.filterMap (problems s)
  if !(clean s.entries) then .error .duplicateName
  else if !Trace.ordered xs then .error .order
  else if errs≠[] then .error (.paper errs)
  else if !xs.all (sufficient s p) then
    .error (.earlyData ((xs.filter fun e => !sufficient s p e).map Item.uid))
  else match hearing s p v es d with
  | .ok rows => .ok rows
  | .error e => .error (.hearing e)

theorem accepted (s p v es d rows) :
    review s p v es d=.ok rows ↔ clean s.entries=true ∧ Trace.ordered (through es d)=true ∧
    ((through es d).filterMap (problems s)=[] ∧
      (through es d).all (sufficient s p)=true) ∧ hearing s p v es d=.ok rows := by
  cases h : hearing s p v es d <;> cases a : clean s.entries <;>
    cases b : Trace.ordered (through es d) <;>
    cases u : (through es d).all (sufficient s p) <;>
    by_cases c : (through es d).filterMap (problems s)=[] <;> simp [review,h,a,b,c,u]

theorem missingMature (s p v es d rows) (ok : review s p v es d=.ok rows)
    (e) (m : e∈through es d) (i who c f) (msg : e.what=.delivery i who)
    (cp : s.copies i=some c) (fd : s.acts c.act=some f)
    (dest : who=c.text.toParty) (req : addresses p.law (stamped f c e)=true)
    (u : (query s.entries (id f.d.passive.b)).bind Entry.setting=none) :
    Mature (Hearing.point p.law (stamped f c e) e.time) f.d.passive.term := by
  have h := List.all_eq_true.mp ((accepted ..).mp ok).2.2.1.2 e m
  rcases (sufficient_iff s p e i who c f msg cp fd).mp h with ne|no|⟨a,b⟩|k
  · exact False.elim (ne dest)
  · simp [req] at no
  · change ((query s.entries (id f.d.passive.b)).bind Entry.setting).map setting=some a at b
    rw [u] at b
    contradiction
  rw [fixedPoint _ _ _ k]
  exact k

def book (s : Source) (v : Veto.Social) (x : Bool × Bool) :=
  Ban.registry (Dates.Roles.register (basis s) (register s)) v (common s.entries s.bar) x

theorem each (s p v es d rows) (ok : review s p v es d=.ok rows) (x z ds) :
    (x,some (z,ds))∈rows ↔ s.bar.statute.allows x.1=true ∧ s.bar.agreement.allows x.2=true ∧
      Retains (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {} ((through es d).map action) z ∧
      ds=Detail.explainRows (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
        ((through es d).map action) := by
  have ans := ((accepted ..).mp ok).2.2.2
  rw [←cut]
  exact Dates.Roles.each _ _ _ _ _ _ _ _ _ ans _ _ _

theorem populated (s p v es d rows) (ok : review s p v es d=.ok rows) :
    (∃ x z ds, (x,some (z,ds))∈rows) ∧ ∀ x, (x,none)∉rows :=
  Dates.Roles.populated _ _ _ _ _ _ _ _ _ ((accepted ..).mp ok).2.2.2

theorem fits (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds) (mem : (x,some (z,ds))∈rows) :
    Lawful (book s v x) z.ledger := by
  have a := ((each _ _ _ _ _ _ ok _ _ _).mp mem).2.2.1
  have start : Lawful (book s v x) {} := fun _ _ _ => Nat.zero_le _
  unfold Retains at a
  split at a
  · exact (allSteps (steps (detail a)) start 0).1
  obtain ⟨xs,e,ys,_,adm,_⟩ := a
  exact (allSteps (steps (detail adm)) start 0).1

abbrev Amount := Nat × Nat × Nat
inductive View where
  | blocked
  | missing
  | conflict
  | future (born : Moment)
  | present (x : Amount)
  deriving DecidableEq,Repr

def chronology (e : Entry) :=
  match e.right.term with | .on t => e.born.through t | _ => true

theorem chronological (e : Entry) :
    chronology e=true ↔ ∀ t, e.right.term=.on t → e.born.through t=true := by
  cases h : e.right.term <;> simp [chronology,h]

def position (s : Source) (z : Roll) (d : Moment) (i : Name) : View :=
  if z.failure.isSome then .blocked else
    match query s.entries i with
    | none => .missing
    | some e =>
      if e.born.through d then
        if chronology e then .present
          (z.ledger.money (number i),z.ledger.offset (number i),e.right.b.units-used z.ledger (number i))
        else .conflict
      else .future e.born

def read (s : Source) (z : Roll) (d : Moment) (i : Name) : Option Amount :=
  match position s z d i with
  | .present x => some x
  | _ => none

theorem notBorn (s : Source) (z : Roll) (d : Moment) (i : Name) (e : Entry)
    (h : query s.entries i=some e) (u : e.born.through d=false) :
    read s z d i=none := by
  cases a : z.failure <;> simp [read,position,h,u,a]

theorem title (s v x e) (ok : clean s.entries) (h : e∈s.entries) :
    (book s v x).rights (serial e.right.b)=some ((titleOf e.right).asActive (basis s)) := by
  simp [book,Ban.registry,Dates.Roles.register,register,complete s.entries e ok h]

theorem count (s p v es d rows) (ok : review s p v es d=.ok rows)
    (x z ds) (mem : (x,some (z,ds))∈rows) (i m a b) :
    read s z d i=some (m,a,b) ↔ z.failure=none ∧
    ∃ e∈s.entries, id e.right.b=i ∧ e.born.through d=true ∧ chronology e=true ∧ z.ledger.money (number i)=m ∧
      z.ledger.offset (number i)=a ∧ m+a+b=e.right.b.units := by
  have pure := ((accepted ..).mp ok).1
  have bound (e : Entry) (h : e∈s.entries) (eq : id e.right.b=i) :
      used z.ledger (number i) ≤ e.right.b.units := by
    rw [←eq]
    exact fits _ _ _ _ _ _ ok _ _ _ mem _ _ (title s v x e pure h)
  cases eq : z.failure with
  | some u => simp [read,position,eq]
  | none =>
    simp only [read,position,eq,Option.isSome_none,Bool.false_eq_true,if_false,true_and]
    constructor
    · intro r
      cases q : query s.entries i with
      | none => simp [q] at r
      | some e =>
        have h := (listed _ _ _ pure).mp q
        cases k : e.born.through d with
        | false => simp [q,k] at r
        | true =>
          cases w : chronology e with
          | false => simp [q,k,w] at r
          | true =>
            simp [q,k,w] at r
            obtain ⟨rfl,rfl,rfl⟩ := r
            exact ⟨e,h.1,h.2,k,w,rfl,rfl,Nat.add_sub_of_le (bound e h.1 h.2)⟩
    rintro ⟨e,em,name,existsAt,term,rfl,rfl,bal⟩
    rw [(listed _ _ _ pure).mpr ⟨em,name⟩]
    simp [existsAt,term,←bal,used,Nat.add_sub_cancel_left]

abbrev Report := (Bool × Bool) × Option (Option (Key × Issue) × List (Option Amount))
def balances (s : Source) (p : Policy) (v : Veto.Social) (es : List Event) (d : Moment)
    (ns : List Name) : Except Fault (List Report) :=
  (review s p v es d).map fun rs =>
    rs.map fun r => (r.1,r.2.map fun z => (z.1.failure,ns.map (read s z.1 d)))

theorem noPartial (s : Source) (z : Roll) (d : Moment) (i : Name) (h : z.failure≠none) :
    read s z d i=none := by
  cases k : z.failure <;> simp_all [read,position]
end Dogma.Offset.Register.Audit.Catalog
