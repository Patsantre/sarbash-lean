import Dogma.OffsetMatureProof



set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dogma.Offset.Register.Audit.Catalog.History

def prior (xs : List Event) (e : Event) :=
  xs.filter fun u => u.time.earlier e.time

theorem prior_exact (xs e ys) (ok : Trace.Admissible (xs ++ e :: ys)) :
    prior (xs ++ e :: ys) e = xs := by
  induction xs with
  | nil =>
    cases ok with
    | cons _ _ _ sep =>
      apply List.filter_eq_nil.mpr
      intro u mem lt
      rw [Moment.before_iff] at lt
      cases mem with
      | head => omega
      | tail _ h =>
        have later := (sep u h).2
        omega
  | cons a xs ih =>
    cases ok with
    | cons _ _ rest sep =>
      have lt := (Moment.before_iff ..).mpr
        (sep e (List.mem_append_of_mem_right _ (List.mem_cons_self ..))).2
      simp only [prior, List.cons_append, List.filter_cons, lt, if_true]
      exact congrArg (a :: ·) (ih rest)

theorem prior_cut (es e d) (atCut : e.time.through d = true) :
    prior (through es d) e = prior es e := by
  induction es with
  | nil => rfl
  | cons u es ih =>
    by_cases h : u.time.earlier e.time = true
    · have k : u.time.through d = true := by
        rw [Moment.before_iff] at h
        rw [Moment.through_iff] at atCut ⊢
        omega
      simp only [prior, through, List.filter_cons, k, h, if_true]
      exact congrArg (u :: ·) ih
    unfold prior through at *
    cases k : u.time.through d <;> simp [List.filter_cons, k, h, ih]

theorem prior_action (es e) :
    prior (es.map action) (action e) = (prior es e).map action := by
  induction es with
  | nil => rfl
  | cons a es ih =>
    unfold prior at *
    simp only [List.map_cons, List.filter_cons, (eventTime a).2.1, (eventTime e).2.1]
    split <;> simp [ih, (eventTime e).2.1] at * <;> assumption



def past (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (xs : List Event) (e : Event) : Roll :=
  advance (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
    ((prior xs e).map action)

theorem atPosition (s p v x es d z e l y) (ok : Trace.ordered (through es d) = true)
    (pos : AtRow s p v x es d z e l y) :
    let u := past s p v x (through es d) e
    u.failure = none ∧ u.ledger = y ∧ ∃ tail, z.lines = u.lines ++ l :: tail := by
  obtain ⟨xs,ys,us,vs,splitAt,lineAt,adm,_⟩ := pos
  rw [cut] at splitAt
  have ord := (Trace.ordered_iff ..).mp ((ordered (through es d)).trans ok)
  rw [splitAt] at ord
  have left := prior_exact _ _ _ ord
  rw [← splitAt, prior_action] at left
  have h : past s p v x (through es d) e = ⟨y,us,none⟩ := by
    unfold past
    rw [left]
    exact (advance_iff ..).mpr adm
  simp only [h]
  exact ⟨trivial,trivial,vs,lineAt⟩

def Marks (i : Key) (l : Line) :=
  l.action = .stop i ∨ ∃ a b n, l.action = .net i a b n

theorem seen_step (s : Ledger) (i : Key) (l : Line) :
    (apply s l.action).seen i = true ↔ s.seen i = true ∨ Marks i l := by
  cases h : l.action <;> simp [apply, Marks, h] <;> exact or_congr Iff.rfl eq_comm

theorem seen_log (m r p s xs i) :
    (advance m r p s xs).ledger.seen i = true ↔
      s.seen i = true ∨ ∃ l ∈ (advance m r p s xs).lines, Marks i l := by
  induction xs generalizing s with
  | nil => simp [advance]
  | cons e es ih =>
    cases h : row m r p s e with
    | error => simp [advance,h]
    | ok l =>
      simp only [advance,h,ih,seen_step,or_assoc]
      simp [List.mem_cons, or_and_right, exists_or]

theorem used_iff (s p v x xs e i) :
    (past s p v x xs e).ledger.seen i = true ↔
      ∃ l ∈ (past s p v x xs e).lines, Marks i l := by
  rw [past, seen_log]
  exact or_iff_right (by simp)

theorem repeatAct (p y e c who f a) (dest : who = c.text.toParty)
    (hit : decideAct p y e c who f = some a) :
    a = .duplicate ↔ y.seen c.act = true := by
  unfold decideAct at hit
  simp only at hit
  split at hit
  · contradiction
  rw [if_neg (show ¬ who ≠ c.text.toParty from fun n => n dest)] at hit
  cases h : y.seen c.act with
  | true =>
    simp only [h, if_true, Option.some.injEq] at hit
    exact ⟨fun _ => rfl, fun _ => (Option.some.inj hit).symm⟩
  | false =>
    rw [h] at hit
    constructor
    · rintro rfl
      repeat' first | split at hit | contradiction | cases hit
    · intro bad; cases bad



theorem duplicate_iff (s p v x es d z e l y k who c)
    (ok : Trace.ordered (through es d) = true) (pos : AtRow s p v x es d z e l y)
    (msg : e.what = .delivery k who) (cp : s.copies k = some c) (dest : who = c.text.toParty) :
    l.action = .duplicate ↔ ∃ a ∈ (past s p v x (through es d) e).lines, Marks c.act a := by
  obtain ⟨_,hy,_⟩ := atPosition _ _ _ _ _ _ _ _ _ _ ok pos
  rw [← used_iff,hy]
  have hit := (Dates.Roles.belongs _ _ _ _ _ _ _ _ _ pos).2.2.2
  have dec := ((okRow ..).mp ((row_iff ..).mp hit).2.1).1
  rw [inspect,(delivery ..).mpr msg] at dec
  obtain ⟨u,f,copy,_,_,_,act⟩ := (delivered_iff ..).mp dec
  change (register s).copies k = some u at copy
  cases a : s.acts c.act with
  | none => simp [register,cp,a] at copy
  | some g =>
    simp [register,cp,a] at copy
    subst u
    exact repeatAct _ _ _ (copyOf g c) _ _ _ dest act



theorem confirmations (s es d) (ok : Maturity.Checked s es d)
    (e u) (em : e ∈ through es d) (um : u ∈ through es d)
    (k j who dst c b) (m : e.what = .delivery k who) (n : u.what = .delivery j dst)
    (p : s.copies k = some c) (q : s.copies j = some b) (eq : c.act = b.act) :
    c.text = b.text ∧ ∃ f o w, s.acts c.act = some f ∧ s.sheets k = some o ∧
      s.sheets j = some w ∧ Mandate.dated (Mandate.expected f).sent o = Mandate.expected f ∧
      Mandate.dated (Mandate.expected f).sent w = Mandate.expected f := by
  obtain ⟨_,f,o,a,h,_,_,t,g,r⟩ :=
    (authentic ..).mp (Maturity.paper _ _ _ ok _ em _ _ m)
  obtain ⟨_,f',w,a',h',_,_,t',g',r'⟩ :=
    (authentic ..).mp (Maturity.paper _ _ _ ok _ um _ _ n)
  cases Option.some.inj (p.symm.trans a)
  cases Option.some.inj (q.symm.trans a')
  rw [← eq] at h'
  cases Option.some.inj (h.symm.trans h')
  exact ⟨t.trans t'.symm, f,o,w,h,g,g',r,r'⟩



def live (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (xs : List Event) (e : Event) :=
  let z := past s p v x xs e
  z.failure.isNone && (Detail.cause (.grounded (docs s)) (book s v x)
    (Dates.Roles.runPolicy p) z.ledger (action e)).isSome

def First (m : Copies) (r : Registry) (y : Ledger) (e : Event) :=
  ∃ k who c f, e.what = .delivery k who ∧ r.copies k = some c ∧ r.acts c.act = some f ∧
    attached m r e = none ∧ Recorded r f.d.active f.bornActive ∧
    Recorded r f.d.passive f.bornPassive ∧ Detail.Received y e c who f

theorem first_iff (m r p y e) :
    (Detail.cause m r p y e).isSome = true ↔ First m r y e := by
  constructor
  · intro yes
    cases h : Detail.cause m r p y e with
    | none => simp [h] at yes
    | some note =>
      obtain ⟨k,u,c,f,a,b,g,d,ra,rb,sv,_⟩ := (Detail.cause_iff ..).mp h
      exact ⟨k,u,c,f,a,b,g,d,ra,rb,sv⟩
  rintro ⟨k,u,c,f,a,b,g,d,ra,rb,sv⟩
  rw [(Detail.cause_iff m r p y e (Detail.describe p y e c f)).mpr
    ⟨k,u,c,f,a,b,g,d,ra,rb,sv,rfl⟩]
  rfl

def ReachedFirst (s : Source) (p : Policy) (v : Veto.Social) (x : Bool × Bool)
    (xs : List Event) (e : Event) :=
  ∃ ls y, Admits (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) {}
    ((prior xs e).map action) ls y ∧ First (.grounded (docs s)) (book s v x) y (action e)

theorem live_iff (s p v x xs e) : live s p v x xs e = true ↔ ReachedFirst s p v x xs e := by
  simp only [live, Bool.and_eq_true, Option.isNone_iff_eq_none, first_iff]
  constructor
  · rintro ⟨h,f⟩
    have path := (advance_iff (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p)
      {} ((prior xs e).map action) (past s p v x xs e)).mp rfl
    simp only [Retains, h] at path
    exact ⟨_,_,path,f⟩
  rintro ⟨ls,y,ad,f⟩
  have eq : past s p v x xs e = ⟨y,ls,none⟩ := (advance_iff ..).mpr ad
  rw [eq]
  exact ⟨rfl,f⟩

theorem live_delivery (s p v x xs e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f) :
    live s p v x xs e = true ↔
      (past s p v x xs e).failure = none ∧
      (past s p v x xs e).ledger.seen c.act = false ∧
      First (.grounded (docs s)) (book s v x) {} (action e) := by
  have copy : (book s v x).copies k = some (copyOf f c) := by
    change (register s).copies k = _
    simp [register,cp,fd]
  simp only [live, Bool.and_eq_true, Option.isNone_iff_eq_none, first_iff]
  apply and_congr_right
  intro _
  have ident (j u a) (m : (action e).what = .delivery j u)
      (q : (book s v x).copies j = some a) : a.act = c.act := by
    cases (Row.delivery.inj (((delivery ..).mpr msg).symm.trans m)).1
    cases Option.some.inj (q.symm.trans copy)
    rfl
  constructor
  · rintro ⟨j,u,a,b,m,q,g,d,ra,rb,r,t,h,w,l,k',fresh⟩
    rw [ident j u a m q] at fresh
    exact ⟨fresh,j,u,a,b,m,q,g,d,ra,rb,r,t,h,w,l,k',rfl⟩
  rintro ⟨fresh,j,u,a,b,m,q,g,d,ra,rb,r,t,h,w,l,k',_⟩
  exact ⟨j,u,a,b,m,q,g,d,ra,rb,r,t,h,w,l,k',by rw [ident j u a m q]; exact fresh⟩



theorem unrelated (s p v x xs ys e k who c f) (msg : e.what = .delivery k who)
    (cp : s.copies k = some c) (fd : s.acts c.act = some f)
    (left : (past s p v x xs e).failure = none) (right : (past s p v x ys e).failure = none)
    (eq : (∃ l ∈ (past s p v x xs e).lines, Marks c.act l) ↔
          (∃ l ∈ (past s p v x ys e).lines, Marks c.act l)) :
    live s p v x xs e = live s p v x ys e := by
  rw [← used_iff, ← used_iff] at eq
  rw [Bool.eq_iff_iff, live_delivery _ _ _ _ _ _ _ _ _ _ msg cp fd,
    live_delivery _ _ _ _ _ _ _ _ _ _ msg cp fd, left, right, Bool.eq_iff_iff.mpr eq]



def Delivered (s : Source) (e : Event) (i : Key) :=
  ∃ k u c, e.what = .delivery k u ∧ s.copies k = some c ∧ c.act = i ∧ u = c.text.toParty

theorem act_seen (p y e c who f a i) (hit : decideAct p y e c who f = some a) :
    (apply y a).seen i = true ↔ y.seen i = true ∨ c.act = i ∧ who = c.text.toParty := by
  unfold decideAct at hit
  simp only at hit
  split at hit
  · contradiction
  by_cases dest : who = c.text.toParty
  · rw [if_neg (show ¬ who ≠ c.text.toParty from fun n => n dest)] at hit
    cases old : y.seen c.act with
    | true =>
      rw [old,if_pos rfl] at hit
      cases Option.some.inj hit
      simp only [apply,dest,and_true]
      exact ⟨Or.inl, fun h => h.elim (fun t => t) (fun eq => eq ▸ old)⟩
    | false =>
      rw [old, if_neg (by decide)] at hit
      have kind : a = .stop c.act ∨ ∃ b d n, a = .net c.act b d n := by
        repeat' first | split at hit | contradiction
        all_goals cases Option.some.inj hit
        all_goals first | exact Or.inl rfl | exact Or.inr ⟨_,_,_,rfl⟩
      rcases kind with rfl | ⟨_,_,_,rfl⟩ <;>
        simp [apply,dest] <;> exact or_congr Iff.rfl eq_comm
  rw [if_pos dest] at hit
  cases Option.some.inj hit
  simp [apply,dest]

theorem row_seen (s p v x y e l i)
    (hit : row (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p) y (action e) = .ok l) :
    (apply y l.action).seen i = true ↔ y.seen i = true ∨ Delivered s e i := by
  have dec := ((okRow ..).mp ((row_iff ..).mp hit).2.1).1
  cases msg : e.what with
  | payment w =>
    simp only [inspect, action, msg, cash_iff] at dec
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := dec
    simp [eq,apply,Delivered,msg]
  | delivery k who =>
    rw [inspect,(delivery ..).mpr msg] at dec
    obtain ⟨c,f,copy,_,_,_,act⟩ := (delivered_iff ..).mp dec
    rw [act_seen _ _ _ _ _ _ _ _ act]
    change (register s).copies k = some c at copy
    cases a : s.copies k with
    | none => simp [register,a] at copy
    | some g =>
      cases b : s.acts g.act with
      | none => simp [register,a,b] at copy
      | some h =>
        simp [register,a,b] at copy
        subst c
        apply or_congr Iff.rfl
        constructor
        · exact fun z => ⟨k,who,g,msg,a,z⟩
        rintro ⟨j,u,q,t,cp,r,dest⟩
        obtain ⟨rfl,rfl⟩ := Row.delivery.inj (msg.symm.trans t)
        cases Option.some.inj (a.symm.trans cp)
        exact ⟨r,dest⟩

theorem prefix_seen (s p v x y) (xs : List Event) (ls z i)
    (path : Admits (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p)
      y (xs.map action) ls z) :
    z.seen i = true ↔ y.seen i = true ∨ ∃ u ∈ xs, Delivered s u i := by
  induction xs generalizing y ls with
  | nil => cases path; simp
  | cons e es ih =>
    cases path with
    | next hit rest =>
      rw [ih _ _ rest,row_seen _ _ _ _ _ _ _ _ hit,or_assoc]
      simp [List.mem_cons,or_and_right,exists_or]

theorem receipt_iff (s p v x xs e i) (ok : (past s p v x xs e).failure = none) :
    (∃ l ∈ (past s p v x xs e).lines, Marks i l) ↔
      ∃ u ∈ xs, u.time.earlier e.time = true ∧ Delivered s u i := by
  have path := (advance_iff (.grounded (docs s)) (book s v x) (Dates.Roles.runPolicy p)
    {} ((prior xs e).map action) (past s p v x xs e)).mp rfl
  simp only [Retains,ok] at path
  rw [← used_iff,prefix_seen _ _ _ _ _ _ _ _ _ path]
  simp [prior,List.mem_filter,and_assoc]

end Dogma.Offset.Register.Audit.Catalog.History
