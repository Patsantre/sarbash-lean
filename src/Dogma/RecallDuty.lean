import Dogma.DocumentRecall




set_option autoImplicit false
namespace Dogma.Personal.DocumentPortion.Recall
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet Viewpoint Status)
open OriginalReceipt (Duty Needed)

def money (x : Input) := x.a.actual :: (priorCash x ++ debtors x)
def separateIDs (x : Input) (es : Acts) :=
  es.events.all fun a => (money x).all fun m =>
    !(a.packet.time.through x.a.cut && m.time.through x.a.cut) || a.packet.uid != m.uid

def Apart (x : Input) (es : Acts) :=
  ∀ a ∈ es.events, ∀ m ∈ money x, a.packet.time.through x.a.cut = true →
    m.time.through x.a.cut = true → a.packet.uid ≠ m.uid

theorem separate_iff (x es) : separateIDs x es = true ↔ Apart x es := by
  simp only [separateIDs,Apart,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true,
    bne_iff_ne]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  apply forall_congr'
  intro m
  apply forall_congr'
  intro _
  cases a.packet.time.through x.a.cut <;> cases m.time.through x.a.cut <;> simp

def disclose (x : Input) (es : Acts) : Acts :=
  if separateIDs x es then es else {es with complete := .unknown}

theorem known_iff (x y v f es) :
    Known y v f (disclose x es) ↔ Apart x es ∧ Known y v f es := by
  unfold disclose
  rw [← separate_iff]
  split
  next ok => simp [ok]
  next no => simp [Known,no]

theorem sat_iff (x y es w p) :
    Satisfied y (disclose x es) w p ↔ Satisfied y es w p := by
  unfold disclose
  split <;> rfl

def past (x k v f es w) :=
  (recover x k).bind fun y => read y v f (disclose x es) w

theorem past_iff (x k v f es w r) :
    past x k v f es w = some r ↔
      ∃ y, Recovered x k y ∧ read y v f (disclose x es) w = some r := by
  simp only [past,Option.bind_eq_some,recover_iff]

theorem duty_iff (x k v f es w d) :
    (∃ r, past x k v f es w = some r ∧ r.report.duty = some d) ↔
      ∃ y, Recovered x k y ∧ Due y v d := by
  constructor
  · rintro ⟨r,h,g⟩
    obtain ⟨y,t,u⟩ := (past_iff ..).mp h
    exact ⟨y,t,(due_iff ..).mp ⟨r,u,g⟩⟩
  · rintro ⟨y,t,u⟩
    obtain ⟨r,h,g⟩ := (due_iff y v f (disclose x es) w d).mpr u
    exact ⟨r,(past_iff ..).mpr ⟨y,t,h⟩,g⟩

theorem slip {x k v f es w r d} (h : past x k v f es w = some r)
    (g : r.report.duty = some d) :
    d.receipt = k ∧ d.since.through x.a.cut = true ∧
    ∃ all, History x all ∧ Found k all r.report.payment r.previous ∧
      r.report.payment.attributed = d.amount ∧ d.amount + r.report.excess =
        r.report.payment.delivery.what.units := by
  obtain ⟨y,t,u⟩ := (past_iff ..).mp h
  obtain ⟨n,_,clock,all,rs,z,b,old,l,_⟩ := identity t
  obtain ⟨_,pay,eq,sum,_⟩ := linked u g
  have j := (transfer_iff ..).mpr ((read_iff ..).mp u).1
  rw [(transfer_iff ..).mpr old] at j
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj j)
  refine ⟨by rw [eq]; exact n,by rw [eq]; exact clock,all,b,?_,by rw [pay],by rw [pay]; exact sum⟩
  rw [pay,eq]
  exact l

def Missing (x k v f es w d p) :=
  ∃ r ps, past x k v f es w = some r ∧ r.report.duty = some d ∧
    r.report.papers = .remaining ps ∧ p ∈ ps

theorem missing_iff (x k v f es w d p) :
    Missing x k v f es w d p ↔
    ∃ y, Recovered x k y ∧ Due y v d ∧ Apart x es ∧ Known y v f es ∧
      Needed v f p ∧ ¬ Satisfied y es w p := by
  have aux : Missing x k v f es w d p ↔
      ∃ y, Recovered x k y ∧ Outstanding y v f (disclose x es) w d p := by
    constructor
    · rintro ⟨r,ps,h,g,t,j⟩
      obtain ⟨y,l,u⟩ := (past_iff ..).mp h
      exact ⟨y,l,r,ps,u,g,t,j⟩
    · rintro ⟨y,l,r,ps,u,g,t,j⟩
      exact ⟨r,ps,(past_iff ..).mpr ⟨y,l,u⟩,g,t,j⟩
  simp only [aux,outstanding_iff,known_iff,sat_iff,and_assoc]

theorem delivered_iff (x k v f es w d) :
    (∃ r, past x k v f es w = some r ∧ r.report.duty = some d ∧
      r.report.papers = .remaining []) ↔
    ∃ y, Recovered x k y ∧ Due y v d ∧ Apart x es ∧ Known y v f es ∧
      ∀ p, Needed v f p → Satisfied y es w p := by
  constructor
  · rintro ⟨r,h,g,t⟩
    obtain ⟨y,l,u⟩ := (past_iff ..).mp h
    obtain ⟨a,b,c⟩ := (every_iff ..).mp ⟨r,u,g,t⟩
    exact ⟨y,l,a,((known_iff ..).mp b).1,((known_iff ..).mp b).2,
      fun p q => (sat_iff ..).mp (c p q)⟩
  · rintro ⟨y,l,a,b,c,j⟩
    obtain ⟨r,h,g,t⟩ := (every_iff y v f (disclose x es) w d).mpr
      ⟨a,(known_iff ..).mpr ⟨b,c⟩,fun p q => (sat_iff ..).mpr (j p q)⟩
    exact ⟨r,(past_iff ..).mpr ⟨y,l,h⟩,g,t⟩



inductive Later where
  | offered
  | paid
  deriving Repr, DecidableEq

inductive Next where
  | notYet
  | proposal (e : MoneyEvent)
  | reported (e : MoneyEvent) (title : Option Answer)
  deriving Repr, DecidableEq

def joint (x k v old new es w) (how : Later) :=
  (past x k v old es w,if x.a.actual.time.through x.a.cut then
    match how with
    | .offered => Next.proposal x.a.actual
    | .paid => Next.reported x.a.actual (read x v new es w)
   else Next.notYet)

theorem persists (x k v old new es w how) :
    (joint x k v old new es w how).1 = past x k v old es w := rfl

theorem reported_iff (x k v old new es w how e r) :
    (joint x k v old new es w how).2 = .reported e r ↔
    x.a.actual.time.through x.a.cut = true ∧ how = .paid ∧
      x.a.actual = e ∧ read x v new es w = r := by
  cases h : x.a.actual.time.through x.a.cut <;> cases how <;> simp [joint,h]

end Dogma.Personal.DocumentPortion.Recall
