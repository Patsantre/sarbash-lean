import Dogma.AmountQuality



set_option autoImplicit false

namespace Dogma.AmountQuality
open Redress Redress.Release Redress.Release.Later Redress.Release.Later.Extra
open Redress.Release.Later.Extra.Quantity
open Redress.Release.Later.Extra.Quantity.Separate (Version)
open CommonReading

theorem good_views (x : Input) (h : x.f.faulty = false) :
    views x = Separate.views x.ss x.s x.u x.f x.t := by
  have eq : check x = Separate.required x.ss x.s x.f x.t := by
    cases t : Accepted.late x.f <;>
      simp [check,Separate.required,PlaceRelease.grade,h,t]
  rw [views,eq]
  rfl

theorem unchanged (x : Input) (h : x.f.faulty = false) (w : Accepted.View) :
    cash x = Separate.effect x.ss x.s x.u x.f x.t ∧
    remaining x w = Separate.remaining x.ss w x.s x.u x.f x.t := by
  unfold cash remaining aligned
  rw [good_views x h]
  exact ⟨rfl,rfl⟩

private theorem takes {q f r} (k : Taken q f)
    (a : f.decision.what.finalReceipt.allows r = true) : q.allows r = true := by
  rcases k with ⟨j,g|g⟩ | ⟨j,g⟩ <;> rw [j] at a <;> rw [g] <;>
    cases r <;> first | rfl | contradiction




theorem quantity_iff {x} (d : Domain x) (w : Accepted.View) (b : Bool) (a : Answer) :
    (b,a) ∈ Quantity.run x.ss w x.s x.u x.f x.t ↔
      Taken x.u.onAccount x.f ∧ ∃ v, v.pact = b ∧ (v,a) ∈ run x w := by
  have facts := d
  obtain ⟨⟨bound,_⟩,pos,more,fr,other,time,site,ok⟩ := facts
  rw [Quantity.run_iff,Extra.extra_iff _ _ _ _ _ _ _ more]
  constructor
  · rintro (⟨hb,g⟩ | ⟨_,hb,g⟩)
    · obtain ⟨ad,r,e,hr,he,rfl⟩ := (Extra.generated ..).mp ((Extra.allow_iff ..).mpr g)
      have k := ad.2.2.2.2.2.2.2
      exact ⟨k,⟨b,e,r,r⟩,rfl,(generated ..).mpr
        ⟨⟨⟨d,hb,(scope_iff d b e).mp he,hr,takes k hr⟩,rfl⟩,rfl⟩⟩
    · obtain ⟨ad,r,e,hr,he,rfl⟩ := (Quantity.generated ..).mp ((Quantity.allow_iff ..).mpr g)
      have k := ad.2.2.2.2.2.2.2
      exact ⟨k,⟨b,e,r,r⟩,rfl,(generated ..).mpr
        ⟨⟨⟨d,hb,(scope_iff d b e).mp he,hr,takes k hr⟩,rfl⟩,rfl⟩⟩
  · rintro ⟨k,v,rfl,g⟩
    obtain ⟨⟨⟨_,hb,c,hr,_⟩,_⟩,rfl⟩ := (generated ..).mp g
    have he := (scope_iff d v.pact v.scope).mpr c
    have con : (applies x.u x.f v.pact).scope ≠ .conflict := by
      intro z
      rw [z] at he
      contradiction
    cases h : x.f.faulty
    · have grade : PlaceRelease.grade x.f = .yes := by simp [PlaceRelease.grade,time,h,site]
      exact .inr ⟨bound,hb,(Quantity.allow_iff ..).mp ((Quantity.generated ..).mpr
        ⟨⟨pos,more,fr,other,grade,ok,con,k⟩,_,_,hr,he,rfl⟩)⟩
    · have bad := (PlaceRelease.grade_no_iff _).mp ((physical d).2.2.2.2.mpr h)
      exact .inl ⟨hb,(Extra.allow_iff ..).mp ((Extra.generated ..).mpr
        ⟨⟨pos,more,fr,other,bad,ok,con,k⟩,_,_,hr,he,rfl⟩)⟩

theorem old_gap {x} (d : Domain x) (bad : x.f.faulty = true)
    (pending : x.f.decision.what.finalReceipt = .unknown) (w : Accepted.View) :
    Separate.effect x.ss x.s x.u x.f x.t = .empty ∧
    Quantity.run x.ss w x.s x.u x.f x.t = [] := by
  have off : Separate.required x.ss x.s x.f x.t ≠ true := by
    intro h
    have g := ((Separate.required_iff ..).mp h).2.2.2.2.2.1
    rw [(physical d).2.2.2.2.mpr bad] at g
    contradiction
  constructor
  · rw [Separate.effect,empty,Separate.views,if_neg off]
  cases h : Quantity.run x.ss w x.s x.u x.f x.t with
  | nil => rfl
  | cons y ys =>
    have m : (y.1,y.2) ∈ Quantity.run x.ss w x.s x.u x.f x.t := by rw [h]; exact .head _
    have k := ((quantity_iff d ..).mp m).1
    simp [Taken,pending] at k




def terms (x : Input) (v : Version) (fine loss : Nat) : JointAnswer.Terms :=
  ⟨(policy x v).rule, Evidence.ofOption (some (v.scope && selects (policy x v).mode x.f)),
    fine,loss⟩

def cutoff (x : Input) (v : Version) := (policy x v).payUntil.time x.f x.t
def low (x : Input) (v : Version) (fine loss : Nat) :=
  released .both .distinct (JointAnswer.accountFile (terms x v fine loss) x.f)
    (cutoff x v) (wires x.f (cutoff x v))

private theorem ordered {f : Accepted.File} {t u : Moment}
    (tr : Trace.Admissible (Accepted.Back.roll f t).awards) (le : u.through t = true) :
    Trace.Admissible (wires f u) := by
  have sub (xs : List Wire) :
      (xs.filter fun e => e.time.through t).filter (Accepted.relevant f u) =
      xs.filter (Accepted.relevant f u) := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      by_cases g : Accepted.relevant f u a = true
      · have k : a.time.through t = true := by
          have l := ((Bool.and_eq_true ..).mp g).2
          change a.time.through u = true at l
          rw [Moment.through_iff] at l le ⊢
          omega
        simp [List.filter_cons,g,k,ih]
      cases h : a.time.through t <;> simp [List.filter_cons,g,h,ih]
  have h : Trace.Admissible (Accepted.entries f u) := by
    rw [Accepted.entries,← sub]
    exact Trace.ordered_subset tr _
  unfold wires
  generalize Accepted.entries f u = xs at h ⊢
  induction h with
  | nil => exact .nil
  | cons a xs _ sep ih =>
    exact .cons _ _ ih (by
      intro b m
      obtain ⟨e,k,rfl⟩ := List.mem_map.mp m
      exact sep e k)

theorem permitted_at {x} (d : Domain x) (s : JointAnswer.Terms) (q : Moment)
    (h : x.f.decision.time.through q = true ∧ q.through x.t = true) :
    Permitted (JointAnswer.accountFile s x.f) q (wires x.f q) := by
  obtain ⟨_,_,_,⟨_,_,_,_,_,_,_,_,a,_,tr,_⟩,_⟩ := d
  change x.f.goods.act.time.earlier x.f.decision.time = true at a
  have time : x.f.goods.act.time.through q = true := by
    have c := h.1
    rw [Moment.before_iff] at a
    rw [Moment.through_iff] at c ⊢
    omega
  have tr' := ordered (f:=x.f) (t:=x.t) tr h.2
  have inc (i : Nat) (p : 0 < i) : x.f.order.claim.key ≠ x.f.order.claim.key + i :=
    Nat.ne_of_lt (Nat.lt_add_of_pos_right p)
  simp [Permitted,JointAnswer.accountFile,saleWithFault,awardKey,time,tr',
    inc 1 (by decide),inc 16 (by decide),inc 17 (by decide)]

theorem permitted {x} (d : Domain x) (v n k) :
    Permitted (JointAnswer.accountFile (terms x v n k) x.f)
      (cutoff x v) (wires x.f (cutoff x v)) := by
  have b : x.f.decision.time.through x.t = true := d.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  apply permitted_at d
  unfold cutoff
  cases (policy x v).payUntil <;> simp [Horizon.time,b,Moment.through_iff] <;>
    simpa [Moment.through_iff] using b

theorem low_iff {x} (d : Domain x) (v : Version) (n k : Nat)
    (charges : x.s = two (terms x v n k)) (z : Bool) :
    (low x v n k).allows z = true ↔
      (z = true ↔ Authorized (policy x v) x.f v.scope ∧ Full x.s x.f (cutoff x v)) := by
  rw [low,versions,and_iff_right (permitted d v n k),atCut]
  have ord : ordinary (JointAnswer.accountFile (terms x v n k) x.f).arrangement
      (JointAnswer.accountFile (terms x v n k) x.f).incident
      (JointAnswer.accountFile (terms x v n k) x.f).main =
      ((policy x v).rule == Rule.replace) := by
    simp [JointAnswer.accountFile,terms,saleWithFault,ordinary]
  have cover (b : Bool) :
      (JointAnswer.accountFile (terms x v n k) x.f).coverage.allows b = true ↔
      b = (v.scope && selects (policy x v).mode x.f) := by
    change (Evidence.ofOption (some (v.scope && selects (policy x v).mode x.f))).allows b = true ↔ _
    cases (v.scope && selects (policy x v).mode x.f) <;> cases b <;> decide
  simp only [ord,cover,exists_eq_left]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,beq_iff_eq,figures_iff,← charges,selects_iff,Authorized]
  constructor
  · exact fun h => h.symm.trans ⟨fun ⟨⟨r,f⟩,e,g⟩ => ⟨⟨r,e,g⟩,f⟩,
      fun ⟨⟨r,e,g⟩,f⟩ => ⟨⟨r,f⟩,e,g⟩⟩
  · exact fun h => Iff.trans ⟨fun ⟨⟨r,f⟩,e,g⟩ => ⟨⟨r,e,g⟩,f⟩,
      fun ⟨⟨r,e,g⟩,f⟩ => ⟨⟨r,f⟩,e,g⟩⟩ h.symm



theorem linked_iff (x w v a m n k) (charges : x.s = two (terms x v n k)) :
    ((v,a) ∈ run x w ∧ money a = m) ↔
      Text x w v a ∧ (m.1 = true ↔ BothPaid x.s x.f x.t) ∧
        (low x v n k).allows m.2 = true := by
  rw [joint_iff]
  apply and_congr_right
  intro g
  rw [low_iff g.1.1.1 v n k charges]
  exact Iff.rfl

theorem ordinary_no {x : Input} {v : Version} (h : Possible x v)
    (normal : x.u.clause.pact.existsForParties = .no)
    (n k : Nat) :
    released .both .distinct (JointAnswer.accountFile ⟨.usual,.no,n,k⟩ x.f)
      x.t (wires x.f x.t) = .no ∧
    Separate.amount x.s x.u x.f x.t v = some (both x.s x.f x.t,false) := by
  have hb := h.2.1
  rw [normal] at hb
  have off : v.pact = false := by
    cases eq : v.pact <;> rw [eq] at hb <;> first | rfl | contradiction
  have d := h.1
  have b : x.f.decision.time.through x.t = true := d.2.2.2.1.2.2.2.2.2.2.2.2.2.1
  have lowValid := permitted_at d ⟨.usual,.no,n,k⟩ x.t ⟨b,by simp [Moment.through]⟩
  constructor
  · let y := JointAnswer.accountFile ⟨.usual,.no,n,k⟩ x.f
    have neg := (versions .both .distinct y x.t (wires x.f x.t) false).mpr
      ⟨lowValid,false,rfl,by simp⟩
    have pos := notEnough .both .distinct y x.t (wires x.f x.t) rfl (by change Breach.defective ≠ .missing; decide)
    change released .both .distinct y x.t (wires x.f x.t) = .no
    cases e : released .both .distinct y x.t (wires x.f x.t) <;>
      rw [e] at neg pos <;> first | rfl | contradiction
  · apply (Separate.amount_iff ..).mpr
    exact ⟨both_iff ..,iff_of_false Bool.false_ne_true (by
      intro g
      have u := g.1.1
      rw [off] at u
      contradiction)⟩

theorem cash_usual (x : Input) (normal : x.u.clause.pact.existsForParties = .no) :
    cash x = .one (true,false) ↔ Live x ∧ BothPaid x.s x.f x.t := by
  rw [cash_iff,← live_iff]
  constructor
  · rintro ⟨⟨v,g⟩,all⟩
    exact ⟨⟨v,g⟩,(all v g).1.mp rfl⟩
  rintro ⟨live,paid⟩
  refine ⟨live,fun v p => (Separate.amount_iff ..).mp ?_⟩
  rw [(ordinary_no p normal 0 0).2,(both_iff ..).mpr paid]


def Instead (x : Input) (v : Version) :=
  Covers x v.pact ∧ Elected x.u.clause.mode x.f ∧
  Full x.s x.f (x.u.clause.payUntil.time x.f x.t)

theorem payment_iff {x v} (p : Possible x v) :
    (Authorized (policy x v) x.f v.scope ∧ Full x.s x.f (cutoff x v)) ↔ Instead x v := by
  have c := p.2.2.1
  constructor
  · rintro ⟨⟨_,k,i⟩,j⟩
    exact ⟨c.mp k,i,j⟩
  rintro ⟨g,i,j⟩
  exact ⟨⟨by simp [policy,applies,Clause.policy,byPact,PlaceRelease.Pact.terms,g.1],
    c.mpr g,i⟩,j⟩

def ByReceipt (x : Input) (w : Accepted.View) (v : Version) :=
  v.receipt = true ∧ (w = .acceptance ∨ w = .qualitySurvives ∧ x.f.faulty = false)

def Survives (x : Input) (w : Accepted.View) (v : Version) :=
  ((v.receipt = false ∧ w ≠ .quotation) ∨
    w = .qualitySurvives ∧ x.f.faulty = true ∧
    BothPaid x.s x.f (x.u.clause.qualityAt.time x.f x.t)) ∧ ¬Instead x v



theorem balance_iff {x w v a} (h : Text x w v a) :
    (a.current.tender.paymentReleases = true ↔ Instead x v) ∧
    (a.current.units = some 0 ↔ ByReceipt x w v ∨ Instead x v) ∧
    (a.current.units = some x.f.order.claim.units ↔ Survives x w v) ∧
    (a.current.units = none ↔ ¬(ByReceipt x w v ∨ Instead x v) ∧ ¬Survives x w v) ∧
    (∀ n, a.current.units = some n → n = 0 ∨ n = x.f.order.claim.units) := by
  have p := h.1.1
  have pos := p.1.2.1
  have more := p.1.2.2.1
  obtain ⟨⟨_,_,_,_,e,r,i⟩,_,j⟩ := h.2.2.2.2.2
  have pay := i.trans (payment_iff p)
  have z : outstanding x.f (policy x v) a.current.tender = 0 := by
    unfold outstanding
    split <;> omega
  have eq : (a.current.units = some 0 ↔ a.current.debt = .ended) ∧
      (a.current.units = some x.f.order.claim.units ↔ a.current.debt = .remains) ∧
      (a.current.units = none ↔ a.current.debt ≠ .ended ∧ a.current.debt ≠ .remains) ∧
      (∀ n, a.current.units = some n → n = 0 ∨ n = x.f.order.claim.units) := by
    rw [j,h.2.2.2.2.2.2.1]
    simp only [original,openUnits,z,if_true]
    cases a.current.tender.obligation <;> simp [Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)] <;>
      first | exact fun _ h => Or.inl h.symm | exact fun _ h => Or.inr h.symm
  have endEq : a.current.debt = .ended ↔ ByReceipt x w v ∨ Instead x v := by
    rw [h.2.2.2.2.2.2.1,(original_iff ..).1,and_iff_right (Or.inl (Nat.le_of_lt more)),e,pay]
    rfl
  have remEq : a.current.debt = .remains ↔ Survives x w v := by
    rw [h.2.2.2.2.2.2.1,(original_iff ..).2,or_iff_right (fun g => (Nat.not_lt.mpr
      (Nat.le_of_lt more)) g.1),r,show a.current.tender.paymentReleases = false ↔ ¬Instead x v from Bool.eq_false_iff.trans (not_congr pay)]
    rfl
  simp only [Ne,endEq,remEq] at eq
  exact ⟨pay,eq⟩

theorem refused_iff {x w v a} (h : Text x w v a)
    (r : v.receipt = false) (substantive : w ≠ .quotation) :
    (a.current.units = some 0 ↔ Instead x v) ∧
    (a.current.units = some x.f.order.claim.units ↔ ¬Instead x v) := by
  obtain ⟨_,e,k,_⟩ := balance_iff h
  rw [e,k]
  simp [ByReceipt,Survives,r,substantive]


def quality (x : Input) (q : Bool) : Input := {x with f := {x.f with faulty := q}}

def version (r : Bool) : Version := ⟨false,false,r,r⟩

theorem choices {x : Input} (d : Domain x) (normal : x.u.clause.pact.existsForParties = .no)
    (r : x.f.decision.what.finalReceipt = .unknown) (a : x.u.onAccount = .unknown) :
    views x = [⟨false,false,false,false⟩,⟨false,false,false,true⟩,
               ⟨false,false,true,false⟩,⟨false,false,true,true⟩] ∧
    aligned x = [version false,version true] := by
  unfold aligned views
  rw [if_pos ((check_iff ..).mpr d),normal,r,a]
  exact ⟨rfl,rfl⟩




theorem quality_switch {x : Input} (d : Domain x) (normal : x.u.clause.pact.existsForParties = .no)
    (r : x.f.decision.what.finalReceipt = .unknown) (a : x.u.onAccount = .unknown)
    (paid : BothPaid x.s x.f x.t) (atCut : x.u.clause.qualityAt = .observation) (q : Bool) :
    cash (quality x q) = .one (true,false) ∧
    remaining (quality x q) .acceptance = .differs ∧
    remaining (quality x q) .qualitySurvives =
      (if q then .one x.f.order.claim.units else .differs) ∧
    remaining (quality x q) .quotation = .missing := by
  let y := quality x q
  have ok : Domain y := d
  have list := (choices ok normal r a).2
  have realized (w : Accepted.View) (b : Bool) :
      Text y w (version b) (record y w (version b)) := by
    apply (run_iff ..).mp
    apply (generated ..).mpr
    refine ⟨(aligned_iff ..).mp ?_,rfl⟩
    rw [list]
    cases b <;> simp
  have deny (b : Bool) : ¬Instead y (version b) := fun g => Bool.false_ne_true g.1.1
  have paid' : BothPaid y.s y.f (y.u.clause.qualityAt.time y.f y.t) := by
    change BothPaid x.s (quality x q).f (x.u.clause.qualityAt.time (quality x q).f x.t)
    rw [atCut]
    exact paid
  have negative (w : Accepted.View) (hw : w ≠ .quotation) :
      (record y w (version false)).current.units = some x.f.order.claim.units :=
    (refused_iff (realized w false) rfl hw).2.mpr (deny false)
  have broad : (record y .acceptance (version true)).current.units = some 0 :=
    (balance_iff (realized .acceptance true)).2.1.mpr (.inl ⟨rfl,.inl rfl⟩)
  have narrow : (record y .qualitySurvives (version true)).current.units =
      some (if q then x.f.order.claim.units else 0) := by
    by_cases k : q = true
    · rw [if_pos k]
      exact (balance_iff (realized .qualitySurvives true)).2.2.1.mpr
        ⟨.inr ⟨rfl,k,paid'⟩,deny true⟩
    · rw [if_neg k]
      exact (balance_iff (realized .qualitySurvives true)).2.1.mpr
        (.inl ⟨rfl,.inr ⟨rfl,Bool.eq_false_iff.mpr k⟩⟩)
  have silence : remaining y .quotation = .missing := by
    refine (missing_iff ..).mpr ⟨_,_,realized .quotation false,?_⟩
    apply (balance_iff (realized .quotation false)).2.2.2.1.mpr
    simp [ByReceipt,Survives,deny]
  have live : Live x := ⟨d,by simp [normal],by simp [r],by simp [a]⟩
  refine ⟨(cash_usual y normal).mpr ⟨live,paid⟩,?_,?_,silence⟩
  · change remaining y .acceptance = _
    rw [remaining,list]
    simp [ask,negative .acceptance (by decide),broad,Nat.ne_of_gt d.2.1,
      Ne.symm (Nat.ne_of_gt d.2.1)]
  · change remaining y .qualitySurvives = _
    rw [remaining,list]
    simp [ask,negative .qualitySurvives (by decide),narrow]
    cases q <;> simp [Nat.ne_of_gt d.2.1,Ne.symm (Nat.ne_of_gt d.2.1)]




def resolve (x : Input) (v : Version) : Input :=
  let d := x.f.decision
  {x with
    f := {x.f with decision := {d with
      what := {d.what with finalReceipt := Evidence.ofOption (some v.receipt)}}}
    u := {x.u with onAccount := Evidence.ofOption (some v.account)}}

theorem replay_iff (x w v a) :
    (v,a) ∈ run x w ↔
      Possible x v ∧
      (v.pact,a) ∈ Quantity.run x.ss w x.s (resolve x v).u (resolve x v).f x.t := by
  have get (p : Possible x v) :
      (v.pact,a) ∈ Quantity.run x.ss w x.s (resolve x v).u (resolve x v).f x.t ↔
      Taken (resolve x v).u.onAccount (resolve x v).f ∧
        ∃ z : Version, z.pact = v.pact ∧ (z,a) ∈ run (resolve x v) w :=
    quantity_iff (x := resolve x v) p.1 w v.pact a
  have same : Taken (resolve x v).u.onAccount (resolve x v).f ↔ v.receipt = v.account := by
    simp only [Taken,resolve]
    cases v.receipt <;> cases v.account <;> decide
  rw [generated]
  constructor
  · rintro ⟨⟨p,eq⟩,rfl⟩
    have allows (b : Bool) : (Evidence.ofOption (some b)).allows b = true := by cases b <;> rfl
    exact ⟨p,(get p).mpr ⟨same.mpr eq,v,rfl,(generated ..).mpr
      ⟨⟨⟨p.1,p.2.1,p.2.2.1,allows _,allows _⟩,eq⟩,rfl⟩⟩⟩
  · rintro ⟨p,h⟩
    obtain ⟨taken,z,eq,m⟩ := (get p).mp h
    obtain ⟨⟨⟨_,_,scope,recpt,acc⟩,_⟩,rfl⟩ := (generated ..).mp m
    have fixed (b c : Bool) : (Evidence.ofOption (some b)).allows c = true → c = b := by
      cases b <;> cases c <;> decide
    have sc : z.scope = v.scope := by
      rw [eq] at scope
      exact Bool.eq_iff_iff.mpr (scope.trans p.2.2.1.symm)
    have ident : z = v := by
      have r : z.receipt = v.receipt := fixed _ _ recpt
      have k : z.account = v.account := fixed _ _ acc
      cases z
      cases v
      exact Version.mk.injEq .. |>.mpr ⟨eq,sc,r,k⟩
    subst z
    exact ⟨⟨p,same.mp taken⟩,rfl⟩



def compareReadings (x : Input) :=
  (aligned x).map fun v => (v,record x .acceptance v,record x .qualitySurvives v)

theorem compare_iff (x v a b) :
    (v,a,b) ∈ compareReadings x ↔ Text x .acceptance v a ∧
      Text x .qualitySurvives v b ∧ money a = money b := by
  simp only [compareReadings,List.mem_map,aligned_iff,← run_iff,generated,Prod.mk.injEq]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨⟨h,rfl⟩,⟨h,rfl⟩,rfl⟩
  rintro ⟨⟨h,rfl⟩,⟨_,rfl⟩,_⟩
  exact ⟨v,h,rfl,rfl,rfl⟩




theorem cash_no_iff (x : Input) :
    cash x = .one (true,false) ↔
      Live x ∧ BothPaid x.s x.f x.t ∧ ¬∃ v, Possible x v ∧ Instead x v := by
  rw [cash_iff,← live_iff]
  constructor
  · rintro ⟨⟨v,h⟩,g⟩
    refine ⟨⟨v,h⟩,(g v h).1.mp rfl,?_⟩
    rintro ⟨y,p,z⟩
    exact Bool.false_ne_true ((g y p).2.mpr ((payment_iff p).mpr z))
  rintro ⟨l,paid,k⟩
  refine ⟨l,fun v h => ⟨iff_of_true rfl paid,iff_of_false Bool.false_ne_true ?_⟩⟩
  exact fun z => k ⟨v,h,(payment_iff h).mp z⟩

theorem low_no_iff {x v} (p : Possible x v) (n k : Nat)
    (charges : x.s = two (terms x v n k)) :
    low x v n k = .no ↔ ¬Instead x v := by
  have neg := low_iff p.1 v n k charges false
  have pos := low_iff p.1 v n k charges true
  rw [payment_iff p] at neg pos
  constructor
  · intro h
    rw [h] at pos
    exact fun y => Bool.false_ne_true (pos.mpr (iff_of_true rfl y))
  intro g
  have m := neg.mpr (iff_of_false Bool.false_ne_true g)
  have u := fun k => g ((pos.mp k).mp rfl)
  cases e : low x v n k <;> rw [e] at u m <;> first | rfl | contradiction | exact (u rfl).elim

end Dogma.AmountQuality
