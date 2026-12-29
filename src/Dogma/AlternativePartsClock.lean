import Dogma.AlternativePartsChoice



set_option autoImplicit false
namespace Dogma.Alternative.Parts

inductive Report where
  | free (who : Person)
  | fixed (byAct : Event) (payments : Receipts) (account : Account)
  deriving Repr, DecidableEq

variable (r : Rules) (t : Moment)

def line (xs : List Event) := Clock.timeline r.view.count t xs

def Frame (xs : List Event) : Prop :=
  (∀ x ∈ xs, coherent x = true) ∧ EventKeys.Unique (xs.map Item.uid) ∧
  Admissible r.a ∧ r.a.fromTime.through t = true ∧ Trace.Admissible (line r t xs)

theorem visible {xs x} (m : x ∈ line r t xs) : x.time.through t = true := by
  obtain ⟨_,_,h⟩ := (Clock.image ..).mp m
  obtain ⟨_,_,d,rfl⟩ := (Clock.dated ..).mp h
  exact d

theorem dates {xs} (ok : ∀ x ∈ xs, coherent x = true) :
    (line r t xs).all coherent = true := by
  rw [List.all_eq_true]
  intro y m
  obtain ⟨x,j,h⟩ := (Clock.image ..).mp m
  obtain ⟨_,_,_,rfl⟩ := (Clock.dated ..).mp h
  exact ok x j

theorem admittedHistory (xs) :
    (∃ z, Clock.decideAt r.view r.a t xs = .decided z) ↔ Frame r t xs := by
  have valid : (∃ z, result r.view r.a t (line r t xs) = some z) ↔ Well r.a t (line r t xs) := by
    have e : (r.a.suitable && r.a.fromTime.through t && Trace.ordered (line r t xs) &&
        (line r t xs).all coherent) = true ↔ Well r.a t (line r t xs) := by
      simp [Well,suitable_iff,Trace.ordered_iff,and_assoc]
    unfold result state
    by_cases hw : Well r.a t (line r t xs)
    · rw [if_pos (e.mpr hw)]
      cases (line r t xs).find? (can r.view r.a t) <;> simp [hw]
      split <;> simp
    · rw [if_neg (mt e.mp hw)]
      simp [hw]
  simp only [Clock.decided_iff,Frame]
  constructor
  · rintro ⟨z,c,k,ord,g⟩
    have w := valid.mp ⟨z,g⟩
    exact ⟨c,k,w.1,w.2.1,ord⟩
  · rintro ⟨c,k,a,b,ord⟩
    obtain ⟨z,g⟩ := valid.mpr ⟨a,b,ord,dates r t c⟩
    exact ⟨z,c,k,ord,g⟩

def evaluate (ys : List Event) : Report :=
  match winner r ys with
  | none => .free (beforeChoice r.view.reading r.a t)
  | some x =>
    let ps := book r x.what.act (ordinary r x t) 0 ys
    .fixed x ps (balance (owes r.a x.what.act) t ps)

def showAsk (a : Case) : Report → Ask
  | .free p => .selectOne p
  | .fixed x _ z =>
    if z.openAmount = 0 then .discharged
    else .claim {owes a x.what.act with units := z.openAmount}

def inspect (xs : List Event) : Option Report :=
  match Clock.decideAt r.view r.a t xs with
  | .decided _ => some (evaluate r t (line r t xs))
  | _ => none

def decideAt (xs : List Event) : Clock.Decision :=
  match Clock.decideAt r.view r.a t xs with
  | .decided _ => .decided (showAsk r.a (evaluate r t (line r t xs)))
  | error => error

def Specifies (ys : List Event) : Report → Prop
  | .free p =>
    (∀ x ∈ ys, ¬ Eligible r ys x) ∧ beforeChoice r.view.reading r.a t = p
  | .fixed x ps z =>
    Wins r ys x ∧ Register r x.what.act (ordinary r x t) 0 ys ps ∧
    ∃ n, Received (owes r.a x.what.act) t ps n ∧ Balances x.what.act.units n z

theorem evaluate_iff (ys z) (ord : Trace.Admissible ys) :
    evaluate r t ys = z ↔ Specifies r t ys z := by
  cases z with
  | free p =>
    cases h : winner r ys <;> simp [evaluate,Specifies,← nobody,h]
  | fixed x ps z =>
    change evaluate _ _ _ = _ ↔ Wins r ys x ∧ Register _ _ _ _ _ _ ∧
      ∃ n, Received (owes r.a x.what.act) t ps n ∧ Balances (owes r.a x.what.act).units n z
    rw [← winner_iff r ys x ord,← book_iff,← balance_iff]
    cases h : winner r ys with
    | none => simp [evaluate,h]
    | some y =>
      simp only [evaluate,h,Report.fixed.injEq,Option.some.injEq]
      exact and_congr_right fun e => by
        subst y
        exact and_congr_right fun q => by rw [q]

theorem inspect_iff (xs z) :
    inspect r t xs = some z ↔ Frame r t xs ∧ Specifies r t (line r t xs) z := by
  have h : inspect r t xs = some z ↔ Frame r t xs ∧ evaluate r t (line r t xs) = z := by
    rw [← admittedHistory]
    unfold inspect
    cases Clock.decideAt r.view r.a t xs <;> simp
  rw [h]
  exact and_congr_right fun k => evaluate_iff r t _ _ k.2.2.2.2

theorem decided_iff (xs q) :
    decideAt r t xs = .decided q ↔
    Frame r t xs ∧ ∃ z, Specifies r t (line r t xs) z ∧ showAsk r.a z = q := by
  have e : decideAt r t xs = .decided q ↔
      ∃ z, inspect r t xs = some z ∧ showAsk r.a z = q := by
    unfold decideAt inspect
    cases Clock.decideAt r.view r.a t xs <;> simp
  rw [e]
  simp only [inspect_iff]
  exact ⟨fun ⟨z,⟨a,b⟩,c⟩ => ⟨a,z,b,c⟩,fun ⟨a,z,b,c⟩ => ⟨z,⟨a,b⟩,c⟩⟩

def Counted (ys : List Event) (x : Event) (ps : Receipts) (n : Nat) : Prop :=
  Wins r ys x ∧ Register r x.what.act (ordinary r x t) 0 ys ps ∧
  Received (owes r.a x.what.act) t ps n

theorem select_iff (xs p) :
    decideAt r t xs = .decided (.selectOne p) ↔
    Frame r t xs ∧ (∀ x ∈ line r t xs, ¬ Eligible r (line r t xs) x) ∧
      beforeChoice r.view.reading r.a t = p := by
  rw [decided_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨(_ | ⟨x,ps,a⟩),s,e⟩
    · cases e; exact s
    · simp only [showAsk] at e
      split at e <;> contradiction
  · exact fun k => ⟨.free p,k,rfl⟩

theorem claim_iff (xs b) :
    decideAt r t xs = .decided (.claim b) ↔ Frame r t xs ∧
    ∃ x ps n, Counted r t (line r t xs) x ps n ∧
      n < x.what.act.units ∧ rest r.a x.what.act n = b := by
  rw [decided_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨(_ | ⟨x,ps,z⟩),s,e⟩
    · contradiction
    · obtain ⟨w,p,n,g,u⟩ := s
      rw [← settle_iff] at u
      subst z
      simp only [showAsk,settle] at e
      split at e
      · contradiction
      · exact ⟨x,ps,n,⟨w,p,g⟩,by omega,Ask.claim.inj e⟩
  · rintro ⟨x,ps,n,⟨w,p,g⟩,lt,rfl⟩
    exact ⟨.fixed x ps (settle x.what.act.units n),
      ⟨w,p,n,g,(settle_iff ..).mp rfl⟩,
      by simp only [showAsk,settle]; split <;> first | rfl | omega⟩

theorem discharged_iff (xs) :
    decideAt r t xs = .decided .discharged ↔ Frame r t xs ∧
    ∃ x ps n, Counted r t (line r t xs) x ps n ∧ x.what.act.units ≤ n := by
  rw [decided_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨(_ | ⟨x,ps,z⟩),s,e⟩
    · contradiction
    · obtain ⟨w,p,n,g,u⟩ := s
      rw [← settle_iff] at u
      subst z
      simp only [showAsk] at e
      split at e
      · next eq => exact ⟨x,ps,n,⟨w,p,g⟩,(exhausted_iff ..).mp eq⟩
      · contradiction
  · rintro ⟨x,ps,n,⟨w,p,g⟩,ge⟩
    exact ⟨.fixed x ps (settle x.what.act.units n),
      ⟨w,p,n,g,(settle_iff ..).mp rfl⟩,by simp only [showAsk,if_pos ((exhausted_iff ..).mpr ge)]⟩



theorem power (xs p) :
    decideAt r t xs = .decided (.selectOne p) ↔ Frame r t xs ∧
      (∀ x ∈ line r t xs, ¬ Eligible r (line r t xs) x) ∧
      ((t.through r.a.deadline = true ∧ Holder r.view.reading r.a p) ∨
       (r.a.deadline.earlier t = true ∧
        ((Holder r.view.reading r.a r.a.d ∧ r.a.k = p) ∨
         (¬ Holder r.view.reading r.a r.a.d ∧ r.a.d = p)))) := by
  rw [select_iff,transfer]



theorem separate {ys i j w u n m ps qs} (ord : Trace.Admissible ys)
    (a : Register r i w n ys ps) (b : Register r j u m ys qs) (diff : i ≠ j) :
    EventKeys.disjoint ps qs = true := by
  rw [EventKeys.disjoint_iff]
  intro p hp q hq eq
  obtain ⟨x,hx,_,g⟩ := origin _ _ _ a hp
  obtain ⟨y,hy,_,k⟩ := origin _ _ _ b hq
  have s := Trace.unique_id ord hx hy
    (((posted_facts _ _ _ g).1.symm.trans eq).trans (posted_facts _ _ _ k).1)
  subst y
  exact diff (g.2.2.2.2.2.1.symm.trans k.2.2.2.2.2.1)



theorem raw_iff {xs i w ps} (h : Register r i w 0 (line r t xs) ps)
    (ord : Trace.Admissible (line r t xs)) (cut : w.stop = t) (p) :
    p ∈ ps ↔ ∃ y ∈ xs, Posting r i w (prior r i y.time ps) y p := by
  simp only [member_iff r i w h ord,Nat.zero_add]
  constructor
  · rintro ⟨x,j,g⟩
    obtain ⟨y,hy,e⟩ := (Clock.image ..).mp j
    obtain ⟨u,d,_,rfl⟩ := (Clock.dated ..).mp e
    obtain ⟨v,a,_⟩ := g.2.2.2.2.2.2.2.2
    change y.what.way = .conduct v at a
    simp [Clock.moment,a] at d
    subst u
    exact ⟨y,hy,g⟩
  · rintro ⟨y,j,g⟩
    obtain ⟨v,a,_⟩ := g.2.2.2.2.2.2.2.2
    have k := g.2.1
    rw [cut] at k
    exact ⟨y,(Clock.image ..).mpr ⟨y,j,(Clock.dated ..).mpr
      ⟨y.time,by simp [Clock.moment,a],k,rfl⟩⟩,g⟩

theorem auditTrail (xs x ps z) (answer : inspect r t xs = some (.fixed x ps z)) :
    Trace.Admissible ps ∧ EventKeys.Unique (ps.map Item.uid) ∧
    (∀ p, p ∈ ps ↔ ∃ y ∈ xs,
      Posting r x.what.act (ordinary r x t) (prior r x.what.act y.time ps) y p) ∧
    volume (owes r.a x.what.act) t ps = amount ps ∧ Balances x.what.act.units (amount ps) z ∧
    (r.admission = .due → z.extra = 0) := by
  obtain ⟨frame,_,rows,n,g,b⟩ := (inspect_iff ..).mp answer
  have ord := ordered _ _ _ rows frame.2.2.2.2
  obtain ⟨v,bound⟩ := exactVolume _ _ _ rows
  rw [ordinary_stop] at v
  have e := ((received_iff ..).mpr g).symm.trans v
  subst n
  refine ⟨ord,unique ord,raw_iff r t rows frame.2.2.2.2 (ordinary_stop ..),v,b,?_⟩
  intro due
  have le := bound due (Nat.zero_le _)
  rw [← settle_iff] at b
  subst z
  simp only [settle]; omega

theorem completion_paid (xs x d) (valid : Frame r t xs)
    (win : Wins r (line r t xs) x) (way : x.what.way = .conduct d)
    (rule : r.trigger = .completion) : decideAt r t xs = .decided .discharged := by
  apply (discharged_iff ..).mpr
  exact ⟨valid,x,_,_,⟨win,registered ..,(received_iff ..).mp rfl⟩,
    complete r _ _ _ _ valid.2.2.2.2 win.2.1 way (visible r t win.1) rule⟩

theorem noSecondSpend (xs x d ps z) (answer : inspect r t xs = some (.fixed x ps z))
    (way : x.what.way = .conduct d) :
    delivery x d ∈ ps ∧ EventKeys.Unique (ps.map Item.uid) := by
  obtain ⟨valid,win,rows,_⟩ := (inspect_iff ..).mp answer
  obtain ⟨pre,post,_,m,e,_⟩ := retained r _ _ _ _ valid.2.2.2.2 win.2.1 way (visible r t win.1)
  rw [(book_iff ..).mpr rows] at e
  exact ⟨e.symm ▸ (Joint.append.mpr (Or.inl m) : delivery x d ∈ pre ++ post),
    (auditTrail _ _ _ _ _ _ answer).2.1⟩

private theorem prefixAt (as bs : List Event) (a : Trace.Admissible as) (b : Trace.Admissible bs)
    (same : ∀ x, x ∈ as ↔ x ∈ bs ∧ x.time.through t = true) :
    ∃ zs, bs = as ++ zs ∧ ∀ z ∈ zs, t.earlier z.time = true := by
  induction a generalizing bs with
  | nil =>
    refine ⟨bs,rfl,?_⟩
    intro z h
    have bad : ¬ z.time.through t = true := fun k => by
      have m := (same z).mpr ⟨h,k⟩
      cases m
    simp only [Moment.through_iff,Moment.before_iff] at bad ⊢
    omega
  | cons x xs _ sep ih =>
    have m := (same x).mp (List.mem_cons_self ..)
    cases b with
    | nil => cases m.1
    | cons y ys tail before =>
      have eq : x = y := by
        rcases List.mem_cons.mp m.1 with e|j
        · exact e
        have l := (before x j).2
        have h : y.time.through t = true := by
          have k := m.2
          simp only [Moment.through_iff] at k ⊢
          omega
        rcases List.mem_cons.mp ((same y).mpr ⟨List.mem_cons_self ..,h⟩) with g|e
        · exact g.symm
        have f := (sep y e).2
        omega
      subst y
      have restEq : ∀ z, z ∈ xs ↔ z ∈ ys ∧ z.time.through t = true := by
        intro z
        by_cases e : z = x
        · subst z
          have f : x ∉ xs := fun h => (sep x h).1 rfl
          have g : x ∉ ys := fun h => (before x h).1 rfl
          simp [f,g]
        · simpa [e] using same z
      obtain ⟨zs,rfl,k⟩ := ih ys tail restEq
      exact ⟨zs,rfl,k⟩

theorem longer (xs u) (ok : Frame r t xs) (later : t.through u = true) (valid : Frame r u xs) :
    ∃ zs, line r u xs = line r t xs ++ zs ∧ ∀ z ∈ zs, t.earlier z.time = true := by
  apply prefixAt t _ _ ok.2.2.2.2 valid.2.2.2.2
  intro x
  constructor
  · intro j
    refine ⟨?_,visible r t j⟩
    obtain ⟨y,m,h⟩ := (Clock.image ..).mp j
    obtain ⟨d,e,k,rfl⟩ := (Clock.dated ..).mp h
    exact (Clock.image ..).mpr ⟨y,m,(Clock.dated ..).mpr ⟨d,e,Moment.inclusive k later,rfl⟩⟩
  · rintro ⟨j,k⟩
    obtain ⟨y,m,h⟩ := (Clock.image ..).mp j
    obtain ⟨d,e,_,rfl⟩ := (Clock.dated ..).mp h
    exact (Clock.image ..).mpr ⟨y,m,(Clock.dated ..).mpr ⟨d,e,k,rfl⟩⟩



theorem persists (xs x ps z u) (was : inspect r t xs = some (.fixed x ps z))
    (later : t.through u = true) (valid : Frame r u xs) :
    ∃ qs v, inspect r u xs = some (.fixed x (ps ++ qs) v) ∧ v.openAmount ≤ z.openAmount := by
  obtain ⟨ok,win,rows,_⟩ := (inspect_iff ..).mp was
  obtain ⟨ys,g,late⟩ := longer r t xs u ok later valid
  have next : Wins r (line r u xs) x := by
    apply (winner_iff r _ _ valid.2.2.2.2).mp
    rw [g]
    apply irrevocable r _ _ x ((winner_iff r _ _ ok.2.2.2.2).mpr win)
    intro a j b k
    have f := visible r t j
    have l := late b k
    simp only [Moment.through_iff,Moment.before_iff] at f l ⊢
    omega
  have old : book r x.what.act (ordinary r x t) 0 (line r u xs) = ps := by
    rw [g,appendLater, (book_iff ..).mpr rows]
    rwa [ordinary_stop]
  obtain ⟨qs,b⟩ := extend r x.what.act (ordinary r x t) (ordinary r x u) 0 (line r u xs)
    valid.2.2.2.2 (by rw [ordinary_stop,ordinary_stop]; exact later)
    (by intro m _; unfold ordinary; cases x.what.way <;> rfl)
  rw [old] at b
  let v := balance (owes r.a x.what.act) u (ps ++ qs)
  have now : inspect r u xs = some (.fixed x (ps ++ qs) v) := by
    apply (inspect_iff ..).mpr
    exact ⟨valid,next,(book_iff ..).mp b,(balance_iff ..).mp rfl⟩
  refine ⟨qs,v,now,?_⟩
  have a := (auditTrail _ _ _ _ _ _ was).2.2.2.2.1
  have c := (auditTrail _ _ _ _ _ _ now).2.2.2.2.1
  rw [← settle_iff] at a c
  rw [← a,← c,amount_append]
  simp only [settle]; omega





theorem series_iff (xs i) (valid : Frame r t xs) (act : i ∈ r.a.acts)
    (series : ∀ y ∈ line r t xs, y.what.act = i ∧ (∃ d, y.what.way = .conduct d) ∧
      beforeChoice r.view.reading r.a y.time = r.a.d) :
    decideAt r t xs = .decided .discharged ↔
      i.units ≤ volume (owes r.a i) t (book r i (race r t) 0 (line r t xs)) := by
  have ord := valid.2.2.2.2
  have held := fun y m => (series y m).2.2
  rw [discharged_iff]
  constructor
  · rintro ⟨_,x,ps,n,⟨win,reg,paid⟩,ge⟩
    obtain ⟨rfl,way,_⟩ := series _ win.1
    rw [← sameWindow r _ t _ x way held,(book_iff ..).mpr reg,(received_iff ..).mpr paid]
    exact ge
  · intro enough
    obtain ⟨y,m,e⟩ := reaches r valid.2.2.1 act ord (registered ..) enough
    cases h : winner r (line r t xs) with
    | none => exact ((nobody ..).mp h y m e).elim
    | some x =>
      have win := (winner_iff _ _ _ ord).mp h
      obtain ⟨rfl,way,_⟩ := series _ win.1
      rw [← sameWindow r _ t _ x way held] at enough
      exact ⟨valid,x,_,_,⟨win,registered ..,(received_iff ..).mp rfl⟩,enough⟩

end Dogma.Alternative.Parts
