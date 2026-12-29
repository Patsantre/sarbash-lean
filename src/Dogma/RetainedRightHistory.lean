import Dogma.ReturnAssetScope
import Dogma.LateAcceptance
import Dogma.AgencyPositions





set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight

structure Entry where
  act : Item Delivery
  decision : Option Accepted.Decision
  deriving DecidableEq, Repr


def Entry.sound (x : Entry) :=
  match x.decision with
  | none => true
  | some d => d.byWhom == x.act.what.recipient && d.debt == x.act.what.forKey &&
      d.forEvent == x.act.uid && ((d.finalReceipt == Evidence.yes) || (d.finalReceipt == Evidence.no))

def Entry.Documented (x : Entry) :=
  ∀ d, x.decision = some d → d.byWhom = x.act.what.recipient ∧
    d.debt = x.act.what.forKey ∧ d.forEvent = x.act.uid ∧
    (d.finalReceipt = .yes ∨ d.finalReceipt = .no)

theorem Entry.sound_iff (x : Entry) : x.sound = true ↔ x.Documented := by
  cases h : x.decision <;> simp [sound, Documented, h, and_assoc]

def Entry.taken (x : Entry) := x.decision.any (fun d => d.finalReceipt == .yes)


def posted (xs : List Entry) : History := (xs.filter Entry.taken).map Entry.act

def Signed (xs : List Entry) (e : Item Delivery) :=
  Entry.mk e (some ⟨e.what.recipient,e.what.forKey,e.uid,.yes⟩) ∈ xs

theorem posted_iff {xs : List Entry} (h : ∀ x ∈ xs, Entry.Documented x) (e) :
    e ∈ posted xs ↔ Signed xs e := by
  simp only [posted,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,d⟩,⟨m,t⟩,rfl⟩
    cases d with
    | none => contradiction
    | some d =>
      obtain ⟨b,k,j,_⟩ := h _ m d rfl
      simp only [Entry.taken,Option.any,beq_iff_eq] at t
      cases d
      simp only at b k j t
      subst_vars
      exact m
  · intro m
    exact ⟨_,⟨m,rfl⟩,rfl⟩

structure Side where
  link : Relation
  deadline : Moment
  inKind : Option Bool
  property : Option Bool
  related : Option Bool
  note : Certificate

structure File where
  invalid : Evidence
  first : Side
  second : Side
  rows : List Entry
  cut : Moment

def request (f : File) (s : Side) : AssetReturn.Request :=
  ⟨⟨s.link.main,posted f.rows⟩,f.cut,s.deadline,s.inKind,s.property,s.related,s.note⟩

def exchange (f : File) : Exchange :=
  ⟨(request f f.first).lane,(request f f.second).lane⟩



def supported (o : Object) :=
  simple o || match o with | .right _ => true | _ => false

def Side.ready (s : Side) :=
  attaches s.link && s.link.method == s.note.conditions.method && supported s.link.main.object

def Side.Proper (s : Side) :=
  Tied s.link ∧ s.link.method = s.note.conditions.method ∧
  (Asset s.link.main.object ∨ ∃ k, s.link.main.object = .right k)

theorem Side.ready_iff (s : Side) : s.ready = true ↔ s.Proper := by
  have g (o) : supported o = true ↔ Asset o ∨ ∃ k, o = .right k := by
    cases o <;> simp [supported,simple,Asset]
  simp [ready,Proper,attaches_iff,g,and_assoc]

def aligned (f : File) :=
  f.invalid == .yes && Trace.ordered (f.rows.map Entry.act) &&
    f.rows.all Entry.sound && paired (exchange f) && f.first.ready && f.second.ready

def Frame (f : File) :=
  let a := f.first.link.main
  let b := f.second.link.main
  f.invalid = .yes ∧ Trace.Admissible (f.rows.map Entry.act) ∧
    (∀ x ∈ f.rows, Entry.Documented x) ∧
    a.key ≠ b.key ∧ a.deal = b.deal ∧ a.source = b.source ∧
    a.creditor = b.debtor ∧ b.creditor = a.debtor ∧ f.first.Proper ∧ f.second.Proper

theorem aligned_iff (f) : aligned f = true ↔ Frame f := by
  simp [aligned,Frame,Trace.ordered_iff,List.all_eq_true,Entry.sound_iff,
    paired,exchange,request,Side.ready_iff,and_assoc]



theorem differentKeys {f : File} (h : Frame f) (e : Item Delivery)
    (a : e.what.forKey = f.first.link.main.key) :
    ¬ Qualifies f.second.link.main e ∧ ¬ Qualifies (issue f.second.link.main) e := by
  have ne := h.2.2.2.1
  exact ⟨fun k => ne (a.symm.trans k.2.1), fun k => ne (a.symm.trans k.2.1)⟩

theorem occurs (b : Bond) (t : Moment) (xs : History) :
    0 < volume b t xs ↔ ∃ e ∈ xs, e.time.through t = true ∧ Qualifies b e := by
  induction xs with
  | nil => simp [volume]
  | cons e es ih =>
    rw [volume]
    by_cases g : e.time.through t = true ∧ Qualifies b e
    · rw [if_pos ⟨g.1,(direct_iff ..).mpr g.2⟩]
      exact ⟨fun _ => ⟨e,.head _,g⟩,fun _ => Nat.add_pos_left g.2.2.2.2 _⟩
    · rw [if_neg (by rwa [direct_iff]),Nat.zero_add,ih]
      constructor
      · rintro ⟨x,m,h⟩
        exact ⟨x,.tail _ m,h⟩
      · rintro ⟨x,m,h⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact False.elim (g h)
        · exact ⟨x,m,h⟩



theorem priorReceipt {f : File} {s : Side} {e : Item Delivery}
    (frame : Frame f) (ok : AssetReturn.Valid (request f s).lane f.cut)
    (m : Signed f.rows e) (time : e.time.through f.cut = true)
    (back : Qualifies s.link.main e) :
    paid (request f s).lane e.time ≤ received (request f s).lane e.time ∧
    ∃ a, Signed f.rows a ∧ a.time.earlier e.time = true ∧ Qualifies (issue s.link.main) a := by
  have doc := frame.2.2.1
  have mem := (posted_iff doc e).mpr m
  have lim := (within_iff ..).mpr (ok.2.2.2.2.2 e mem time)
  simp only [within,decide_eq_true_eq] at lim
  have pos : 0 < paid (request f s).lane e.time :=
    (occurs ..).mpr ⟨e,mem,by simp [Moment.through],back⟩
  obtain ⟨a,ha,atime,good⟩ := (occurs ..).mp (Nat.lt_of_lt_of_le pos lim.1)
  refine ⟨lim.1,a,(posted_iff doc a).mp ha,?_,good⟩
  have neq : a ≠ e := by
    intro he
    subst a
    exact ok.2.1 (back.2.2.1.1.trans good.2.2.1.1.symm)
  have ne : a.time ≠ e.time := fun eq => neq (Agency.Ledger.uniqueTime _ ok.1 a e ha mem eq)
  simpa [Moment.through,ne] using atime

end Dogma.Backing.Return.RetainedRight
