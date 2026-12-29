import Dogma.InsolventSource



set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Plural.ShareBack.Fraction.Insolvent.Rational

def base (d : Case) := {d with origin:={d.origin with terms:=.ordinary}}
def count (d : Case) := (ids d.origin).length
def amount (d : Case) := d.origin.b.file.face
def lost (d : Case) (c : Moment) := Ratio.mk
    (amount d-remitted d c*count d) (count d)
def failed (d : Case) (c : Moment) : Failure := ⟨d.openFor,remitted d c,true⟩
def activeDefault (d : Case) (c : Moment) :=
  effective d.origin.b.file d.origin.payer c d.origin.terms=some .ordinary

def valid (d : Case) (c s : Moment) :=
  effective d.origin.b.file d.origin.payer c d.origin.terms==some .ordinary &&
  regular (base d) c s &&
  (Cash.inspect (base d).origin d.fullLedger []).isSome &&
  decide (remitted d c*count d ≤ amount d) &&
  Windup.valid (file d c (amount d)) &&
  Windup.ordinary d.endRecord c s d.noSpecial==.ended

def Closed (d : Case) (c s : Moment) :=
  activeDefault d c ∧ regular (base d) c s=true ∧
  (∃ z,Cash.inspect (base d).origin d.fullLedger []=some z) ∧
  remitted d c*count d ≤ amount d ∧
  Windup.Record (file d c (amount d)) ∧ Windup.Closed d.endRecord c s ∧ d.noSpecial=.yes

theorem exact (d c s) : valid d c s=true ↔ Closed d c s := by
  simp [valid,Closed,activeDefault,Option.isSome_iff_exists,Windup.records,Windup.normal,and_assoc]

theorem amountNeutral (d c n m) :
    Windup.Record (file d c n) ↔ Windup.Record (file d c m) := by
  rw [←Windup.records,←Windup.records];rfl

theorem clear (d c s) (h : Closed d c s) :
    (d.origin.terms=.ordinary ∨ ∃ a,d.origin.terms=.set a ∧
      a.which=d.origin.b.file.key ∧ a.forDeal=d.origin.b.file.deal ∧
      a.payer=d.origin.payer ∧ a.allAgreed=true ∧ a.time.through c=false) ∧
    (∃ k,d.origin.b.file.object=.money k) ∧
    Risk.Good (base d).origin (failed d c) ∧
    remitted d c*(lost d c).count+(lost d c).total=amount d ∧
    0<(lost d c).count ∧
    (∀ e∈d.origin.steps,0<fromStep d.origin c d.openFor e →
      e.time.earlier d.endRecord.when=true) := by
  obtain ⟨a,k,⟨z,j⟩,b,book,_⟩ := h
  obtain ⟨_,_,ne,p,_⟩ := (facts ..).mp k
  obtain ⟨i,u,_,_,_,_⟩ := (Cash.money ..).mp j
  have init : Basis (base d).origin := i
  have good : Risk.Good (base d).origin (failed d c) := ⟨init,rfl,rfl,p,ne,b⟩
  have n := (total _ init).1
  refine ⟨(ShareBack.default_iff ..).mp a,u,good,Nat.add_sub_of_le b,n,?_⟩
  intro e m v
  have w := (originOf d.origin c d.openFor d.origin.steps (slip d.origin c d.openFor e)).mpr
    ⟨e,m,v,rfl⟩
  exact (book.2.2 _ w).2

theorem shared (d c s) (h : Closed d c s) :
    let f := (base d).origin
    let w := failed d c
    let z := Risk.finalShare f w
    Risk.burden f w d.origin.payer=some z ∧ Risk.claim f w d.origin.payer=none ∧
    z.total+remitted d c=amount d ∧ z.count+1=count d ∧ 0<z.count ∧
    (Risk.extra f w).total=(lost d c).total ∧
    (Risk.extra f w).count=(lost d c).count*z.count ∧
    (share f).total*z.count+(lost d c).total=z.total*(share f).count := by
  have g := (clear d c s h).2.2.1
  obtain ⟨own,q,j,_,l,k⟩ := Risk.balance g
  obtain ⟨i,v,_⟩ := Risk.survivors g
  exact ⟨own,q,k,i,v,rfl,j,l⟩

theorem timing (d c s) (a : activeDefault d c) :
    valid d c s=valid (base d) c s := by
  unfold activeDefault at a
  have eq : ∀ es, stream (base d).origin c (base d).openFor es =
      stream d.origin c d.openFor es := by
    intro es
    induction es with
    | nil => rfl
    | cons e es ih =>
      have j : fromStep (base d).origin c (base d).openFor e=fromStep d.origin c d.openFor e := rfl
      have k : slip (base d).origin c (base d).openFor e=slip d.origin c d.openFor e := rfl
      simp only [stream,ih,j,k]
  have same : file (base d) c (amount (base d))=file d c (amount d) := by
    simp only [file,eq];rfl
  have init : effective (base d).origin.b.file (base d).origin.payer c (base d).origin.terms =
      some .ordinary := rfl
  simp only [valid,a,init,same,beq_self_eq_true,Bool.true_and]
  rfl



theorem prior (d c s r) (h : finish d c s=some r) :
    Closed d c s ∧ (lost d c).total=r.extinguished*(lost d c).count := by
  obtain ⟨g,⟨z,b,_⟩,_,e,k⟩ := (finish_iff ..).mp h
  have o := ((facts ..).mp g).1
  have same : base d=d := by simp [base,o.symm]
  obtain ⟨book,_,ended,absent,_⟩ := (Windup.ceased ..).mp k
  have m := (canDivide h).1.2.2.2.2.2
  have l := (canDivide h).2.2
  simp only [failure,Risk.extra,e] at m l
  exact ⟨⟨by simp [activeDefault,o,effective],by rw [same]; exact g,
    ⟨z,by rw [same];exact b⟩,m,(amountNeutral _ _ _ _).mp book,ended,absent⟩,l⟩

end Dogma.Plural.ShareBack.Fraction.Insolvent.Rational
