import Dogma.OffsetPortions
set_option autoImplicit false
namespace Dogma.Offset.Hearing.Opinion




structure Record where
  d : Pair
  bornActive : Moment
  bornPassive : Moment
  canPrepay : Bool := false
  protested : Bool := false
  prohibited : Bool := false
  deriving DecidableEq, Repr
structure Facts where
  title : Bool
  obstacle : Bool
  reasonable : Bool
  deriving DecidableEq, Repr
structure Inquiry where
  entry : Record
  title : Evidence
  obstacle : Evidence
  reasonable : Evidence
  deriving DecidableEq, Repr

def usable (x : Facts) := x.title && !x.obstacle
def file (d : Record) (x : Facts) : File :=
  {d:=d.d,bornActive:=d.bornActive,bornPassive:=d.bornPassive,canPrepay:=d.canPrepay,
   protested:=d.protested,reasonable:=x.reasonable,prohibited:=d.prohibited,
   availableRight:=if usable x then .yes else .no}

def worlds (q : Inquiry) : List Facts :=
  q.title.options.bind fun h => q.obstacle.options.bind fun o =>
    q.reasonable.options.map fun k => ⟨h,o,k⟩

def Compatible (q : Inquiry) (x : Facts) :=
  q.title.allows x.title=true ∧ q.obstacle.allows x.obstacle=true ∧
    q.reasonable.allows x.reasonable=true

theorem worlds_iff (q x) : x ∈ worlds q ↔ Compatible q x := by
  cases x
  simp [worlds,Joint.collect,List.mem_map,Compatible,Evidence.option_iff]
  constructor
  · rintro ⟨_,a,_,b,_,c,rfl,rfl,rfl⟩; exact ⟨a,b,c⟩
  · rintro ⟨a,b,c⟩; exact ⟨_,a,_,b,_,c,rfl,rfl,rfl⟩

theorem hearing (v d x t) :
    verdict v (file d x) t =
      if threshold v (file d x) t (usable x) then .yes else .no := by
  have f : (file d x).availableRight.options=[usable x] := by
    simp only [file]; cases usable x <;> rfl
  simp only [verdict,Evidence.conclude,f,List.any_cons,List.any_nil,Bool.or_false]
  cases threshold v (file d x) t (usable x) <;> rfl

def debit (v : Policy) (d : Record) (x : Facts) (t : Moment) :=
  if verdict v (file d x) t=.yes then
    min (min d.d.passive.b.units d.d.active.b.units) d.d.notice.what.amount
  else 0

def Ground (v : Policy) (d : Record) (x : Facts) (t : Moment) :=
  x.title=true ∧ x.obstacle=false ∧ Test v (file d x) t true

theorem grounds (v d x t) :
    verdict v (file d x) t=.yes ↔ Ground v d x t := by
  rw [hearing]
  simp only [ite_eq_left_iff,threshold_iff,Ground]
  cases x with
  | mk h o r =>
    cases h <;> cases o <;> simp [usable,Test]

theorem amount (v d x t n) :
    debit v d x t=n ∧ 0<n ↔ Ground v d x t ∧
    Portions.Spread d.d.active.b.units d.d.passive.b.units d.d.notice.what.amount n := by
  unfold debit
  rw [← grounds]
  by_cases h : verdict v (file d x) t=.yes
  · rw [if_pos h,and_iff_right h]
    unfold Portions.Spread
    constructor <;> intro k <;> omega
  · simp [h]; omega

theorem effect (v d x t) :
    0 < debit v d x t ↔ Ground v d x t ∧
      0 < d.d.active.b.units ∧ 0 < d.d.passive.b.units := by
  have bound (h : Ground v d x t) : 0<d.d.notice.what.amount := by
    have id := h.2.2.2.2.2.1
    exact id.2.2.2.2.2.2.2.2.2.2
  unfold debit
  by_cases h : verdict v (file d x) t=.yes
  · have g := (grounds ..).mp h
    simp only [if_pos h,g,true_and]
    have := bound g
    omega
  · simp [h,← grounds]

def dated (v : Policy) (d : Record) :=
  if v.mature=.symmetric then d.d else
    {d.d with passive:={d.d.passive with permittedEarly:=d.canPrepay}}

def relevant (v : Policy) (d : Record) (r : Moment) :=
  if v.checkAt=.sent then d.d.notice.time else operative v.view (dated v d) r


def Three (v : Policy) (d : Record) (t : Moment) :=
  let a := d.d.active
  let b := d.d.passive
  (a.b.debtor=b.b.creditor ∧ a.b.creditor=b.b.debtor) ∧
  (a.b.object=b.b.object ∧ ((∃ c, a.b.object=.money c) ∨
     (∃ k, a.b.object=.thing k) ∧ a.fungible=true ∧ b.fungible=true)) ∧
  ∃ r, d.d.notice.what.received=some r ∧ d.d.notice.time.through r=true ∧
    (operative v.view (dated v d) r).through t=true ∧
    (a.permittedEarly=true ∨ Mature (relevant v d r) a.term)

theorem together (v d x t) (direct : d.d.delegated=none)
    (positive : 0<debit v d x t) : Three v d t := by
  obtain ⟨⟨_,_,_,_,_,_,⟨m,n⟩,kind,shape,r,arrival,order,when_,_,_,clear⟩,_,_⟩ :=
    (effect ..).mp positive
  have same : d.d.active.b.creditor=d.d.passive.b.debtor := by
    rcases n with h | ⟨_,e,_⟩
    · exact h
    · change d.d.delegated=some _ at e; rw [direct] at e; contradiction
  refine ⟨⟨m,same⟩,⟨kind,shape⟩,r,arrival,order,?_,?_⟩
  · simpa [adjusted,file,dated] using when_
  · have c := clear.1
    unfold adjusted at c
    unfold point at *
    cases h : v.mature <;> simp [adjusted,h,file,dated,relevant] at c ⊢ <;> exact c

end Dogma.Offset.Hearing.Opinion
