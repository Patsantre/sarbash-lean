import Dogma.RiderTimeFile

set_option autoImplicit false

namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime



def consequence (v : View) (e : Lost.Event) (t : Term) : Effect Term :=
  if e=.market then .ordinary
  else match v.forSubject (topic e) with
    | none => .ordinary
    | some s => if s.basis.isVoid then .void else .agreed t

theorem consequence_void_iff (v e t) :
    consequence v e t=.void ↔ e≠.market ∧
      ∃ d b, v.forSubject (topic e)=some ⟨d,b⟩ ∧ b.isVoid=true := by
  by_cases k : e=.market
  · simp [consequence,k]
  cases h : v.forSubject (topic e) with
  | none => simp [consequence,k,h]
  | some s =>
    cases s with
    | mk d b => cases u : b.isVoid <;> simp [consequence,k,h,u,and_assoc]

theorem consequence_agreed_iff (v e t u) :
    consequence v e t=.agreed u ↔ e≠.market ∧
      (∃ d b, v.forSubject (topic e)=some ⟨d,b⟩ ∧ b.isVoid=false) ∧ t=u := by
  by_cases k : e=.market
  · simp [consequence,k]
  cases h : v.forSubject (topic e) with
  | none => simp [consequence,k,h]
  | some s =>
    cases s with
    | mk d b => cases z : b.isVoid <;> simp [consequence,k,h,z,and_assoc]

theorem protection (l i q) (same : Consistent i) (hm : i.facts.event≠.market)
    (eq : q=topic i.facts.event) :
    (reason l (origin i) q).isVoid=protectedBy l i.facts := by
  obtain ⟨_,_,c,_⟩ := same
  subst q
  cases e : i.facts.event <;> cases p : i.file.payment.i.citizen <;>
    cases b : l.citizenForDecline <;>
    simp [reason,topic,origin,Basis.isVoid,protectedBy,e,c,p,b] at hm ⊢



theorem bridge (l i r cut x) (h : Linked i) (dates : dated i.facts r=true)
    (id : r.term.instrument=i.file.payment.i.id) (seen : r.agreedAt.through cut=true) :
    effect l i.facts (some r.term) =
      consequence (inspect l (origin i) r cut x) i.facts.event r.term.term := by
  by_cases market : i.facts.event=.market
  · rw [(noMarket l _ (some r.term) market).1]
    simp [consequence,market]
  have project (q : Subject) :
      (inspect l (origin i) r cut x).forSubject q=stamp l (origin i) r cut q := by
    cases q <;> rfl
  have a := appliesAt_iff i r h dates id
  simp only [ne_eq,market,not_false_eq_true,and_true] at a
  rw [effect,consequence,if_neg market,project,stamp]
  have gate : (agreed (origin i) r && covers (topic i.facts.event) r &&
      r.agreedAt.through cut)=true ↔ matchesCase i.facts r.term=true := by
    simp only [Bool.and_eq_true,seen,and_true,agreement_iff,applies_iff,a]
  dsimp only
  by_cases k : matchesCase i.facts r.term=true
  · rw [if_pos k,if_pos (gate.mpr k)]
    simp only [protection l i _ h.same market rfl]
  · rw [if_neg k,if_neg (mt gate.mp k)]

structure Answer where
  observed : Option View
  ceiling : Nat
  decisions : List (Decision × Decision)




def run (w : From) (l : Lost.Reading) (i : Input) (x : Option Expectation)
    (r : Rider) (m : Measure) : Answer :=
  ⟨observe l i r i.file.cut x,Inheritance.cap i.file,
    match x with
    | none => []
    | some p => (considerRider w l i p r m).getD []⟩



theorem observedVoid_iff (w l i x r m q t) :
    (∃ v b, (run w l i x r m).observed=some v ∧
      v.forSubject q=some ⟨t,b⟩ ∧ b.isVoid=true) ↔
    Consistent i ∧ Agreement (origin i) r ∧ covers q r=true ∧
      r.agreedAt.through i.file.cut=true ∧ t=r.agreedAt ∧
      i.file.payment.i.citizen=true ∧ (q=.loss ∨ l.citizenForDecline=true) := by
  have project : (inspect l (origin i) r i.file.cut x).forSubject q =
      stamp l (origin i) r i.file.cut q := by cases q <;> rfl
  constructor
  · rintro ⟨v,b,ok,h,k⟩
    obtain ⟨c,rfl⟩ := (observe_iff ..).mp ok
    rw [project] at h
    exact ⟨c,(voidAt_iff ..).mp ⟨b,h,k⟩⟩
  rintro ⟨c,h⟩
  obtain ⟨b,g,v⟩ := (voidAt_iff l (origin i) r i.file.cut q t).mpr h
  exact ⟨_,b,(observe_iff ..).mpr ⟨c,rfl⟩,project.trans g,v⟩

theorem noProof (w l i r m) :
    (run w l i none r m).decisions=[] ∧
    (run w l i none r m).observed=observe l i r i.file.cut none := ⟨rfl,rfl⟩



def Facts (w : From) (l : Lost.Reading) (i : Input) (x : Expectation) (r : Rider)
    (a b : ResultLine) : Prop :=
  (i.facts.signed=r.term.signature ∧ i.facts.signed.through r.agreedAt=true ∧
    r.agreedAt.through r.term.effective=true ∧ r.term.effective.earlier i.facts.changed=true) ∧
  Addresses i x ∧ r.term.instrument=i.file.payment.i.id ∧ i.facts.waived=false ∧
  (a,b) ∈ readings w l i

theorem linked (w l i x r a b) (h : Facts w l i x r a b) : Linked i :=
  fromComparison w l i .allClaims a ((readings_iff ..).mp h.2.2.2.2).1 h.2.1.2.1



theorem original_iff (w l i x r m d e) :
    (d,e) ∈ (run w l i (some x) r m).decisions ↔
    Facts w l i x r d.previous e.previous ∧
      Verdict i m x.amount (effect l i.facts (some r.term)) d ∧
      Verdict i m x.amount (effect l i.facts (some r.term)) e := by
  have mem : (d,e) ∈ (run w l i (some x) r m).decisions ↔
      ∃ xs, considerRider w l i x r m=some xs ∧ (d,e) ∈ xs := by
    unfold run
    cases h : considerRider w l i x r m <;> simp [h]
  rw [mem,rider_iff,dates_iff]
  simp only [Facts,readings_iff,Supported,BoundTo,Option.some.injEq,forall_eq',and_assoc]



theorem balance_iff (w l i x r m d e) :
    let v := inspect l (origin i) r r.agreedAt none
    let k := consequence v i.facts.event r.term.term
    (d,e) ∈ (run w l i (some x) r m).decisions ↔
      Facts w l i x r d.previous e.previous ∧
      Verdict i m x.amount k d ∧ Verdict i m x.amount k e := by
  dsimp only
  rw [original_iff]
  refine and_congr_right fun h => ?_
  rw [bridge l i r r.agreedAt none (linked _ _ _ _ _ _ _ h)
    ((dates_iff ..).mpr h.1) h.2.2.1 (by simp [Moment.through])]



theorem history (w l i x r m d e)
    (row : (d,e) ∈ (run w l i (some x) r m).decisions) :
    ∃ v, (run w l i (some x) r m).observed=some v ∧ v.proved=some x.amount ∧
      i.facts.relianceAsOf=some i.data.signed ∧ x.forDate=i.data.signed ∧
      x.confirmed.through i.file.cut=true ∧
      r.agreedAt.through r.term.effective=true ∧ r.term.effective.earlier i.facts.changed=true ∧
      i.facts.changed.through i.file.cut=true ∧
      d.applies=consequence v i.facts.event r.term.term ∧ e.applies=d.applies := by
  obtain ⟨f,a,b⟩ := (original_iff ..).mp row
  have z := linked _ _ _ _ _ _ _ f
  obtain ⟨_,_,u,t⟩ := f.1
  have k := z.timely
  have seen : r.agreedAt.through i.file.cut=true := by
    simp only [Moment.through_iff,Moment.before_iff] at k u t ⊢
    omega
  obtain ⟨_,_,_,_,_,_,atSign,_,byCut⟩ := f.2.1
  refine ⟨_,(observe_iff ..).mpr ⟨z.same,rfl⟩,
    (visible_iff _ _ _ z.same).mpr ⟨f.2.1,rfl⟩,z.reliance,
    atSign.trans z.same.2.2.2.1,byCut,u,t,k,?_,b.2.1.trans a.2.1.symm⟩
  exact a.2.1.trans (bridge _ _ _ _ _ z ((dates_iff ..).mpr f.1) f.2.2.1 seen)

theorem beforeEvent (w l i x r m) (h : i.file.cut.earlier i.facts.changed=true) :
    (run w l i x r m).decisions=[] := by
  cases x with
  | none => rfl
  | some p =>
    cases g : (run w l i (some p) r m).decisions with
    | nil => rfl
    | cons a xs =>
      have row : (a.1,a.2) ∈ (run w l i (some p) r m).decisions := by
        rw [g]; exact List.mem_cons_self ..
      have k := (linked _ _ _ _ _ _ _ ((original_iff ..).mp row).1).timely
      simp only [Moment.before_iff,Moment.through_iff] at h k
      omega



theorem samePast (w l i j x r m) (ci : Consistent i) (cj : Consistent j)
    (docs : origin i=origin j) (time : i.file.cut=j.file.cut)
    (cap : Inheritance.cap i.file=Inheritance.cap j.file)
    (a : i.file.cut.earlier i.facts.changed=true)
    (b : j.file.cut.earlier j.facts.changed=true) :
    run w l i x r m=run w l j x r m := by
  have left := beforeEvent w l i x r m a
  have right := beforeEvent w l j x r m b
  unfold run at left right ⊢
  dsimp only at left right
  rw [left,right,cap]
  simp only [observe,if_pos ci,if_pos cj,docs,time]

theorem usedVoid_iff (w l i x r m d e)
    (row : (d,e) ∈ (run w l i (some x) r m).decisions) :
    d.applies=.void ∧ e.applies=.void ↔
      i.facts.event≠.market ∧ Agreement (origin i) r ∧
      covers (topic i.facts.event) r=true ∧ i.file.payment.i.citizen=true ∧
      (i.facts.event=.ended ∨ l.citizenForDecline=true) := by
  obtain ⟨_,a,b⟩ := (balance_iff ..).mp row
  rw [a.2.1,b.2.1,and_self,consequence_void_iff]
  have proj (q) : (inspect l (origin i) r r.agreedAt none).forSubject q =
      stamp l (origin i) r r.agreedAt q := by cases q <;> rfl
  simp only [proj,voidAt_iff]
  simp [origin,topic,Moment.through]



def ordinaryRelease (l : Lost.Reading) (i : Input) (m : Measure) (n : Nat)
    (a : ResultLine) : Nat :=
  if i.facts.event≠.market ∧
      (i.facts.affectedByK=true ∨ (i.facts.event=.ended ∧ l.causeForEnd=false)) then
    measured m n a.before.toNew a.after.toNew
  else 0

theorem release (w l i v a m n) (h : a ∈ compare w l i v)
    (base : i.facts.waived=false) :
    adjust m n a=ordinaryRelease l i m n a := by
  obtain ⟨⟨_,⟨_,s,_⟩,_⟩,_,q,_⟩ := (compare_iff ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,attached,_⟩ := s
  simp [adjust,q,Lost.safeguards,attached,base,ordinaryRelease]

def Remainder (k : Effect Term) (limit relief : Nat) (p : Option Nat) : Prop :=
  match k with
  | .ordinary | .void => p=some (limit-relief)
  | .agreed .unchanged => p=some limit
  | .agreed (.cap n) => p=some (limit-min n relief)
  | .agreed (.separate _) => p=none

theorem payable_iff (w l i v a m n k p) (h : a ∈ compare w l i v)
    (base : i.facts.waived=false) :
    (judgment i m n k a).payable=p ↔
      Remainder k (Inheritance.cap i.file) (ordinaryRelease l i m n a) p := by
  rw [← release _ _ _ _ _ _ _ h base]
  cases k with
  | agreed t => cases t <;> simp [judgment,amount,Remainder,eq_comm]
  | _ => simp [judgment,amount,Remainder,eq_comm]



theorem amounts_iff (w l i x r m a b p q) :
    let k := consequence (inspect l (origin i) r r.agreedAt none) i.facts.event r.term.term
    (∃ d e, (d,e) ∈ (run w l i (some x) r m).decisions ∧
      d.previous=a ∧ e.previous=b ∧ d.payable=p ∧ e.payable=q) ↔
    Facts w l i x r a b ∧
      Remainder k (Inheritance.cap i.file) (ordinaryRelease l i m x.amount a) p ∧
      Remainder k (Inheritance.cap i.file) (ordinaryRelease l i m x.amount b) q := by
  intro k
  have pairs (h : Facts w l i x r a b) :
      (judgment i m x.amount k a).payable=p ∧ (judgment i m x.amount k b).payable=q ↔
      Remainder k (Inheritance.cap i.file) (ordinaryRelease l i m x.amount a) p ∧
      Remainder k (Inheritance.cap i.file) (ordinaryRelease l i m x.amount b) q := by
    obtain ⟨_,_,_,no,g⟩ := h
    obtain ⟨u,v,_⟩ := (readings_iff ..).mp g
    exact and_congr (payable_iff _ _ _ _ _ _ _ _ _ u no) (payable_iff _ _ _ _ _ _ _ _ _ v no)
  constructor
  · rintro ⟨d,e,row,da,eb,dp,eq⟩
    obtain ⟨h,vd,ve⟩ := (balance_iff ..).mp row
    rw [da,eb] at h
    refine ⟨h,(pairs h).mp ?_⟩
    rw [(judgment_iff i m x.amount k a d).mpr ⟨da,vd⟩,
        (judgment_iff i m x.amount k b e).mpr ⟨eb,ve⟩]
    exact ⟨dp,eq⟩
  rintro ⟨h,rem⟩
  refine ⟨judgment i m x.amount k a,judgment i m x.amount k b,
    (balance_iff ..).mpr ⟨h,?_,?_⟩,rfl,rfl,(pairs h).mpr rem⟩
  · exact ((judgment_iff i m x.amount k a _).mp rfl).2
  · exact ((judgment_iff i m x.amount k b _).mp rfl).2

end Dogma.Personal.Transfer.Collateral.Damage.Reliance.RiderTime
