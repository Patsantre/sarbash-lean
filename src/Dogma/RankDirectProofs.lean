import Dogma.RankDirectPath



set_option autoImplicit false
namespace Dogma.Rank.Direct
open Series (Entry Book Sequence Measure visible total)

section Sources



theorem uniqueCut (pre post : List Row) (x : Row)
    (ord : Trace.Admissible ((pre ++ x::post).map Row.cash)) :
    (∀ y ∈ pre, y.cash.uid ≠ x.cash.uid ∧ y.cash.time.earlier x.cash.time = true) ∧
    (∀ y ∈ post, x.cash.uid ≠ y.cash.uid ∧ x.cash.time.earlier y.cash.time = true) := by
  have h := Local.uniqueCut (pre.map ticket) (ticket x) (post.map ticket)
    (by simpa [List.map_append,Function.comp_def,ticket] using ord)
  exact ⟨fun y m => h.1 _ (List.mem_map.mpr ⟨y,m,rfl⟩),
         fun y m => h.2 _ (List.mem_map.mpr ⟨y,m,rfl⟩)⟩

theorem uniqueRow {xs : List Row} (ord : Trace.Admissible (xs.map Row.cash))
    {x y : Row} (a : x ∈ xs) (b : y ∈ xs) (eq : x.cash.uid = y.cash.uid) : x = y := by
  obtain ⟨pre,post,e⟩ := cut_of_mem a
  rw [e] at ord b
  obtain ⟨l,u⟩ := uniqueCut pre post x ord
  rcases Joint.append.mp b with m|m
  · exact False.elim ((l _ m).1 eq.symm)
  rcases List.mem_cons.mp m with rfl|m
  · rfl
  · exact False.elim ((u _ m).1 eq)

theorem allRows {r c ms xs t a z f} (h : run r c ms xs t a = some (z,f)) :
    Trace.Admissible ((xs.filter (fun x => x.cash.time.through t)).map Row.cash) := by
  have ord := ((run_iff ..).mp h).2.1
  have eq (ys : List Row) : (visible (ys.map shadow) t).map Entry.cash =
      (ys.filter (fun x => x.cash.time.through t)).map Row.cash := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      unfold visible at *
      simp only [List.map_cons,List.filter,show (shadow x).cash = x.cash from rfl]
      split <;> simp [ih,shadow]
  rwa [eq] at ord

theorem fromJunior {r c xs b} (h : Checked r c xs b) {x : Row}
    (m : x ∈ xs) (k : x.route = .junior) : Qualifies c.junior x.cash := by
  have a : ticket x ∈ entries xs := Joint.collect.mpr ⟨x,m,by simp [postings,k]⟩
  simpa [Series.Within,ticket] using Local.within h.2.2.2.2.2 _ a

theorem fromDebtor {r c xs b} (h : Checked r c xs b) {x : Row} (m : x ∈ xs) :
    (x.route = .senior → Qualifies c.senior x.cash) ∧
    (x.route = .junior → Qualifies c.junior x.cash) ∧
    (x.route = .assignee → ∃ n, Qualifies (acquired c n) x.cash ∧ x.cash.what.units ≤ n) := by
  obtain ⟨pre,post,e⟩ := cut_of_mem m
  have g := h.2.2.2.1 pre x post e
  refine ⟨fun k => by simpa [Condition,k] using g,fromJunior h m,?_⟩
  intro k
  simp only [Condition,k] at g
  exact ⟨_,g.1,by omega⟩

theorem positive {r c xs b} (h : Checked r c xs b) {x : Row} (m : x ∈ xs)
    {ps : List Part} (k : x.route = .forward ps) {p : Part} (inPart : p ∈ ps) :
    0 < p.2 ∧ Qualifies (Series.bank c p.1) x.cash := by
  have mem : portion x.cash p ∈ entries xs := by
    apply Joint.collect.mpr
    exact ⟨x,m,by rw [postings,k]; exact List.mem_map.mpr ⟨p,inPart,rfl⟩⟩
  have q : Qualifies (Series.bank c p.1) (portion x.cash p).cash := by
    simpa [Series.Within,portion] using Local.within h.2.2.2.2.2 _ mem
  obtain ⟨d,i,w,pos⟩ := q
  refine ⟨pos,d,i,w,?_⟩
  have g := matching h x m ps k
  obtain ⟨pre,post,e⟩ := cut_of_mem inPart
  rw [e,sum_append,sumBy] at g
  change 0 < p.2 at pos
  omega

private theorem receipt {es : List Row} {e : Entry}
    (m : e ∈ entries es) (none : e.fromReceipt = Option.none) :
    ∃ x ∈ es, x.route = .junior ∧ x.cash = e.cash := by
  obtain ⟨x,q,h⟩ := Joint.collect.mp m
  cases k : x.route with
  | junior =>
    simp [postings,k] at h
    exact ⟨x,q,k,by rw [h]; rfl⟩
  | forward ps =>
    simp only [postings,k,List.mem_map] at h
    obtain ⟨p,_,rfl⟩ := h
    cases none
  | _ => simp [postings,k] at h



theorem origin {r c xs b} (h : Checked r c xs b) {pre post : List Row} {x : Row}
    (cut : xs = pre ++ x::post) {ps : List Part} (fwd : x.route = .forward ps)
    {p : Part} (m : p ∈ ps) :
    0 < p.2 ∧ Qualifies (Series.bank c p.1) x.cash ∧
    ∃ y ∈ pre, y.route = .junior ∧ y.cash.uid = p.1 ∧ Qualifies c.junior y.cash ∧
      y.cash.time.earlier x.cash.time = true ∧
      ∀ u ∈ xs, u.cash.uid = p.1 → u = y := by
  have seq := h.2.2.2.2.2
  have ord := h.2.2.1
  have xm : x ∈ xs := cut.symm ▸ Joint.append.mpr (.inr (List.mem_cons_self ..))
  obtain ⟨pos,proper⟩ := positive h xm fwd m
  obtain ⟨left,right,eq⟩ := cut_of_mem m
  have split : entries xs = (entries pre ++ left.map (portion x.cash)) ++
      portion x.cash p :: (right.map (portion x.cash) ++ entries post) := by
    rw [cut,entries_append]
    change entries pre ++ (postings x ++ entries post) = _
    simp [postings,fwd,eq,List.map_append]
  rw [split] at seq
  obtain ⟨e,em,k,i⟩ := (Series.antecedent (entries pre ++ left.map (portion x.cash))
    seq (i:=p.1) rfl).resolve_left (Nat.not_lt_zero _)
  have first : e ∈ entries pre := by
    rcases Joint.append.mp em with g|g
    · exact g
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    cases k
  obtain ⟨y,ym,kind,cash⟩ := receipt first k
  have id : y.cash.uid = p.1 := by rw [cash,i]
  have mem : y ∈ xs := cut.symm ▸ Joint.append.mpr (.inl ym)
  have time := (uniqueCut pre post x (cut ▸ ord)).1 _ ym
  exact ⟨pos,proper,y,ym,kind,id,fromJunior h mem kind,time.2,
    fun u um s => uniqueRow ord um mem (s.trans id.symm)⟩


theorem addDue_le (v : Measure) (s : Split) (ok : s.legal = true) (j n : Nat) :
    Series.addDue v s j n ≤ n := by
  cases v with
  | payment => exact Series.bound s ok n
  | account =>
    cases s with
    | priority k => simp only [Series.addDue,Split.owed]; omega
    | fraction a d =>
      have law : 0 < d ∧ a ≤ d := of_decide_eq_true ok
      have step := ((fraction_iff a d j (j*a/d) law.1).mp rfl).2
      have more := Nat.mul_le_mul_left n law.2
      have g : (j+n)*a < (j*a/d + n + 1)*d := by
        rw [Nat.add_right_comm (j*a/d) n 1,Nat.add_mul,Nat.add_mul]
        omega
      have := (Nat.div_lt_iff_lt_mul law.1).mpr g
      simp only [Series.addDue,Split.owed]
      omega

def creditAt (i : Key) (x : Row) := if x.cash.uid = i then junior x else 0
private def depositAt (i : Key) (x : Entry) :=
  if x.cash.uid = i ∧ x.fromReceipt = none then x.cash.what.units else 0

private theorem limit_le {v c a es b} (law : c.terms.legal = true)
    (seq : Sequence v c a es b) (i : Key) :
    b.limit i ≤ a.limit i + sumBy (depositAt i) es := by
  induction seq with
  | done => simp [sumBy]
  | @next a e es b _ _ ih =>
    have d := addDue_le v c.terms law a.paid e.cash.what.units
    cases k : e.fromReceipt with
    | none =>
      by_cases eq : e.cash.uid = i <;>
        simp [Series.enter,k,Series.more,eq,sumBy,depositAt] at ih ⊢ <;> omega
    | some l => simpa [Series.enter,k,sumBy,depositAt] using ih

private theorem credit_eq (i : Key) (xs : List Row) :
    sumBy (depositAt i) (entries xs) = sumBy (creditAt i) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change sumBy _ (postings x ++ entries xs) = _
    rw [sum_append,ih,sumBy]
    cases k : x.route with
    | forward ps =>
      have z : sumBy (depositAt i) (ps.map (portion x.cash)) = 0 := by
        clear k
        induction ps <;> simp [sumBy,depositAt,portion, *]
      simp [postings,k,z,creditAt,junior]
    | _ => simp [postings,k,ticket,sumBy,depositAt,creditAt,junior]

theorem noDouble {r c xs b} (h : Checked r c xs b) (i : Key) :
    sumBy (debit i) xs = b.drawn i ∧ b.drawn i ≤ b.limit i ∧
    b.limit i ≤ sumBy (creditAt i) xs := by
  have facts := h
  obtain ⟨⟨⟨_,_,_,_,_,_,_,_,_,ok,_⟩,_⟩,_,_,_,_,seq⟩ := facts
  exact ⟨((counted h).2.2.2 i).symm,(accurate h).2.2.2.2.1 i,
    by simpa [Series.zero,credit_eq] using limit_le ok seq i⟩

theorem oneSource {r c xs b} (h : Checked r c xs b) {x : Row} (m : x ∈ xs)
    (k : x.route = .junior) :
    sumBy (debit x.cash.uid) xs ≤ x.cash.what.units := by
  obtain ⟨a,d,u⟩ := noDouble h x.cash.uid
  obtain ⟨pre,post,cut⟩ := cut_of_mem m
  obtain ⟨l,r⟩ := uniqueCut pre post x (cut ▸ h.2.2.1)
  have none (ys : List Row) (p : ∀ y ∈ ys, y.cash.uid ≠ x.cash.uid) :
      sumBy (creditAt x.cash.uid) ys = 0 := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [sumBy,ih (fun z g => p z (List.mem_cons_of_mem _ g))]
      simp [creditAt,p y (List.mem_cons_self ..)]
  rw [cut,sum_append,sumBy,none pre (fun y g => (l y g).1),
    none post (fun y g => Ne.symm (r y g).1)] at u
  simp [creditAt,junior,k] at u
  omega

end Sources

section Legacy



def mark (cl : Clause) (ss : Order.Acts) : Marks := ss.map fun s => (s,cl)

theorem signatures_mark (cl ss) : signatures cl (mark cl ss) = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    unfold signatures mark at *
    simp [List.filter,ih]

theorem fixedVersion {r c c' xs t a z f r'} (h :
    run r c (mark (.allocation r') (Order.marks c' (Order.version c'))) xs t a = some (z,f)) :
    r = r' ∧ c.serial = c'.serial ∧ c.senior = c'.senior ∧
    c.junior = c'.junior ∧ c.terms = c'.terms := by
  have sig := ((run_iff ..).mp h).1
  have eq := sig.2.1
  simp only [mark,List.mem_map,Prod.mk.injEq,Clause.allocation.injEq] at eq
  obtain ⟨_,_,_,rfl⟩ := eq
  rw [← signed_iff,signatures_mark] at sig
  exact ⟨rfl,Local.same_text _ _ sig⟩

def legacy (v : Measure) : Rule := ⟨v,.nominal⟩

def embed (x : Local.Row) : Row :=
  ⟨x.entry.cash,match x.entry.fromReceipt with
     | none => .junior
     | some i => .forward [(i,x.entry.cash.what.units)],x.received⟩

def liftRows (es : List Entry) := (Local.confirmed es).map embed

theorem shadow_embed (x : Local.Row) : shadow (embed x) = x.entry := by
  rcases x with ⟨⟨e,(_|i)⟩,v⟩ <;> rfl

theorem shadows (xs : List Local.Row) :
    (xs.map embed).map shadow = xs.map Local.Row.entry ∧
    evidence (xs.map embed) = Local.actual xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨a,b⟩ := ih
    unfold evidence Local.actual at b ⊢
    have flag : (embed x).received = x.received := rfl
    cases k : x.received <;>
      simp only [List.map_cons,List.filter,flag,k,shadow_embed,a,b,if_true,
        Bool.false_eq_true,if_false] <;> simp

theorem embedded_actual (xs : List Local.Row) (t : Moment) :
    actual (xs.map embed) t = liftRows (visible (Local.actual xs) t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨e,b⟩
    unfold actual liftRows visible Local.actual Local.confirmed at ih ⊢
    cases b <;> cases k : e.cash.time.through t <;>
      simp only [List.map_cons,List.filter,embed,k,if_true,Bool.false_eq_true,if_false] <;>
      rw [ih]

theorem embedded_facts (c : Pact) (v : Measure) (es : List Entry) (pre : List Row) :
    (liftRows es).map Row.cash = es.map Entry.cash ∧
    entries (liftRows es) = es ∧ sumBy senior (liftRows es) = 0 ∧
    sumBy sent (liftRows es) = total Option.isSome es ∧
    sumBy redeemed (liftRows es) = 0 ∧ scan (legacy v) c pre (liftRows es) = true := by
  induction es generalizing pre with
  | nil => exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    let x := embed ⟨e,true⟩
    have lift : liftRows (e::es) = x::liftRows es := rfl
    have post : postings x = [e] ∧ senior x = 0 ∧
        sent x = (if e.fromReceipt.isSome then e.cash.what.units else 0) ∧
        redeemed x = 0 ∧ extra (legacy v) c pre x = true := by
      rcases e with ⟨cash,(_|i)⟩ <;>
        simp [x,embed,postings,portion,ticket,senior,sent,redeemed,extra,distinct,
              List.isEmpty,legacy,sumBy]
    obtain ⟨p,d,u,y,g⟩ := post
    obtain ⟨a,b,l,s,j,o⟩ := ih (pre ++ [x])
    have all : entries (x::liftRows es) = postings x ++ entries (liftRows es) := rfl
    rw [lift,all,p,b]
    simp only [List.map_cons,a,sumBy,d,l,u,s,y,j,scan,g,o,total]
    simp [x,embed]

theorem embedded_read (v c es) :
    read (legacy v) c (liftRows es) =
      if Local.live c && Trace.ordered (es.map Entry.cash) then
        Series.consume v c Series.zero es else none := by
  obtain ⟨a,b,d,m,_,g⟩ := embedded_facts c v es []
  simp only [read,a,b,d,m,g,show suitable (legacy v) c = true from rfl,
    Bool.and_true,Nat.zero_add,show (legacy v).measure = v from rfl]
  cases x : Local.live c with
  | false => simp
  | true =>
    cases y : Trace.ordered (es.map Entry.cash) with
    | false => simp
    | true =>
      cases z : Series.consume v c Series.zero es with
      | none => simp
      | some out =>
        have h : Local.Recorded v c es out :=
          ⟨(Local.live_iff ..).mp x,(Trace.ordered_iff ..).mp y,(Series.sequence_iff ..).mp z⟩
        have e := (Local.amounts h).2.1
        have lim := (Local.accurate h).2.2.2.1
        rw [e] at lim
        simp [lim]

theorem legacy_read (v c xs t) : read (legacy v) c (actual (xs.map embed) t) =
    Local.read v c (Local.actual xs) t := by
  rw [embedded_actual,embedded_read]; rfl

theorem legacy_result (v c xs t) :
    (result (legacy v) c (xs.map embed) t).map Outcome.allocation =
    Local.result v c (Local.actual xs) t := by
  simp only [result,Local.result,legacy_read,Option.map_map]
  rw [embedded_actual]
  have d := (embedded_facts c v (visible (Local.actual xs) t) []).2.2.1
  simp [Function.comp_def,display,d,legacy,plan,atAmount] <;> rfl

theorem legacy_violation (v c xs t a) :
    violation (legacy v) c (xs.map embed) t a =
    Local.violation v c (Local.actual xs) t a := by
  cases a with
  | none => rfl
  | some a =>
    have d : sumBy senior (actual (xs.map embed) a.time) = 0 := by
      rw [embedded_actual]
      exact (embedded_facts c v _ []).2.2.1
    simp only [violation,Local.violation,(shadows xs).2,legacy_read,Local.blocks,Option.map_map]
    simp only [Function.comp_def,conflict,d,legacy,ceiling,atAmount,Nat.sub_zero] <;> rfl



theorem run_legacy (v c ss xs t a) :
    (run (legacy v) c (mark (.allocation (legacy v)) ss) (xs.map embed) t a).map
      (fun p => (p.1.allocation,p.2)) = Local.run v c ss xs t a := by
  simp only [run,Local.run,Local.review,signatures_mark,(shadows xs).1,
    legacy_violation,← legacy_result]
  split
  · cases result (legacy v) c (xs.map embed) t <;>
      cases Local.violation v c (Local.actual xs) t a <;> rfl
  · rfl

theorem run_series {c : Pact} (sep : c.junior.key ≠ c.senior.key) (v ss es t a) :
    (run (legacy v) c (mark (.allocation (legacy v)) ss) (liftRows es) t a).map
      (fun p => (p.1.allocation,p.2)) =
      if Order.approve c ss then Series.Movement.review v c es t a else none := by
  rw [liftRows,run_legacy,Local.run_legacy sep]

end Legacy




def first (c : Pact) (ms : Marks) (floor : Nat) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (pre : List (Item Delivery)) (e : Quality.Event)
    (post : List (Item Delivery)) :=
  let ss := signatures (.first floor) ms
  if c.debtorAssent && Local.approve c ss && Order.signed ss c.junior.debtor (Order.version c)
  then Local.obeys c floor due rules v pre e post else none

theorem first_iff (c ms floor due rules v pre e post f) :
    first c ms floor due rules v pre e post = some f ↔
    c.debtorAssent = true ∧ Signed c (.first floor) ms ∧
    ((c.junior.debtor,Order.version c),.first floor) ∈ ms ∧
    Local.stage c floor pre e post = true ∧
    (f = true ↔ Quality.Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true ∧
      ∃ n, Received c.senior e.act.time pre n ∧ floor ≤ n) := by
  simp only [first,Local.guarded,Bool.and_eq_true,signed_iff,Order.signed_iff,signature_iff,
    Local.obeys_iff,and_assoc]
  apply and_congr_right
  intro h
  simp [h]

section Next

private theorem scan_append (r c pre xs ys) :
    scan r c pre (xs ++ ys) = (scan r c pre xs && scan r c (pre ++ xs) ys) := by
  induction xs generalizing pre with
  | nil => simp [scan]
  | cons x xs ih => simp [scan,ih,Bool.and_assoc]

private theorem consume_append (v c b xs ys) :
    Series.consume v c b (xs ++ ys) =
      (Series.consume v c b xs).bind (fun w => Series.consume v c w ys) := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,Series.consume,Series.consume]
    split <;> simp [ih]

private theorem next_iff {r c ys b} (h : Checked r c ys b) (x : Row)
    (ord : Trace.Admissible ((ys ++ [x]).map Row.cash)) (out : Book) :
    read r c (ys ++ [x]) = some out ↔ extra r c ys x = true ∧
    sumBy senior (ys ++ [x]) + sumBy sent (ys ++ [x]) ≤ c.senior.units ∧
    Series.consume r.measure c b (postings x) = some out := by
  obtain ⟨cur,rule,_,each,_,seq⟩ := h
  have ok : scan r c [] ys = true := by simpa [scan_iff] using each
  have one : entries [x] = postings x := by
    change postings x ++ [] = _
    simp
  rw [read,Local.guarded]
  simp only [entries_append,one,consume_append,(Series.sequence_iff ..).mpr seq,
    scan_append,ok,List.nil_append,scan,(Trace.ordered_iff ..).mpr ord,Local.guarded,
    Bool.and_eq_true,(Local.live_iff ..).mpr cur,(suitable_iff ..).mpr rule,
    true_and,and_true,decide_eq_true_eq,Option.bind,and_assoc]

def Funded (b : Book) (ps : List Part) :=
  ∀ p ∈ ps, 0 < p.2 ∧ b.drawn p.1 + p.2 ≤ b.limit p.1



theorem postings_iff (v c b) (x : Item Delivery) (ps : List Part)
    (proper : Qualifies (Series.bank c c.serial) x)
    (unique : distinct ps = true)
    (room : b.moved ≤ c.senior.units ∧ b.moved ≤ b.reserved) :
    (∃ out, Series.consume v c b (ps.map (portion x)) = some out) ↔
    Funded b ps ∧ b.moved + sumBy Prod.snd ps ≤ c.senior.units ∧
    b.moved + sumBy Prod.snd ps ≤ b.reserved := by
  induction ps generalizing b with
  | nil =>
    simp [Funded,Series.consume,sumBy,room.1,room.2]
  | cons p ps ih =>
    have apart := (distinct_iff _).mp unique [] p ps rfl
    have tail := (Bool.and_eq_true ..).mp unique |>.2
    let w := Series.enter v c b (portion x p)
    have e : Series.Admissible c b (portion x p) ↔
        0 < p.2 ∧ b.moved + p.2 ≤ c.senior.units ∧ b.drawn p.1 + p.2 ≤ b.limit p.1 ∧
        b.moved + p.2 ≤ b.reserved := by
      have ok : Qualifies (Series.bank c p.1) (portion x p).cash ↔ 0 < p.2 :=
        ⟨fun g => g.2.2.2,fun g => ⟨proper.1,proper.2.1,proper.2.2.1,g⟩⟩
      have scope : Series.Within c (portion x p) ↔ 0 < p.2 := by
        rw [← ok]
        simp [Series.Within,portion]
      rw [Series.Admissible,scope]
      rfl
    have eq : Funded w ps ↔ Funded b ps := by
      unfold Funded
      apply forall_congr'
      intro q
      apply forall_congr'
      intro m
      simp [w,Series.enter,portion,Series.more,apart q m]
    have fund : Funded b (p::ps) ↔ (0 < p.2 ∧ b.drawn p.1+p.2 ≤ b.limit p.1) ∧ Funded b ps := by
      simp [Funded,List.mem_cons]
    rw [List.map_cons]
    simp only [Series.consume,Local.guarded]
    simp only [Series.mayEnter,e,fund,sumBy]
    constructor
    · rintro ⟨out,⟨pos,s,part,q⟩,next⟩
      obtain ⟨g,high,low⟩ := (ih w tail ⟨s,q⟩).mp ⟨out,next⟩
      change b.moved + p.2 + _ ≤ _ at high low
      exact ⟨⟨⟨pos,part⟩,eq.mp g⟩,by rwa [← Nat.add_assoc],by rwa [← Nat.add_assoc]⟩
    · rintro ⟨⟨⟨pos,part⟩,g⟩,s,q⟩
      have high : b.moved + p.2 ≤ c.senior.units := by omega
      have low : b.moved + p.2 ≤ b.reserved := by omega
      rw [← Nat.add_assoc] at s q
      obtain ⟨out,more⟩ := (ih w tail ⟨high,low⟩).mpr ⟨eq.mpr g,s,q⟩
      exact ⟨out,⟨pos,high,part,low⟩,more⟩




theorem forward_iff {r c xs t b z} (prior : read r c (actual xs t) = some b)
    (report : result r c xs t = some z) (cash : Item Delivery) (ps : List Part)
    (ord : Trace.Admissible (((actual xs t) ++ [(⟨cash,.forward ps,true⟩ : Row)]).map Row.cash)) :
    (∃ out, read r c ((actual xs t) ++ [(⟨cash,.forward ps,true⟩ : Row)]) = some out) ↔
    Qualifies (Series.bank c c.serial) cash ∧ ps ≠ [] ∧ distinct ps = true ∧
    sumBy Prod.snd ps = cash.what.units ∧ Funded b ps ∧
    cash.what.units ≤ z.allocation.transferable := by
  let ys := actual xs t
  let x : Row := ⟨cash,.forward ps,true⟩
  have h := (read_iff ..).mp prior
  have key := next_iff h x ord
  have a := accurate h
  have room := And.intro a.2.2.2.1 a.2.2.1
  have m := (counted h).2.1
  have q := (counted h).2.2.1
  have bound := (payable report).2.1 cash.what.units
  rw [← m,← q] at bound
  have full : extra r c ys x = true ↔ ps ≠ [] ∧ distinct ps = true ∧
      sumBy Prod.snd ps = cash.what.units ∧
      (r.cap = .priority → sumBy senior ys + b.moved + cash.what.units ≤ ceiling r c) := by
    rw [extra_iff,m]
    simp only [Condition,x,distinct_iff,ys]
  have face : sumBy senior (ys ++ [x]) + sumBy sent (ys ++ [x]) ≤ c.senior.units ↔
      sumBy senior ys + b.moved + cash.what.units ≤ c.senior.units := by
    simp [x,ys,sum_append,sumBy,m,senior,sent,Nat.add_assoc]
  have post : postings x = ps.map (portion cash) := rfl
  constructor
  · rintro ⟨out,e⟩
    obtain ⟨ok,limit,p⟩ := (key out).mp e
    obtain ⟨ne,d,s,lim⟩ := full.mp ok
    obtain ⟨part,inside⟩ : ∃ part, part ∈ ps := by
      cases ps with
      | nil => contradiction
      | cons y l => exact ⟨y,List.mem_cons_self ..⟩
    have hit : x ∈ ys ++ [x] := Joint.append.mpr (.inr (List.mem_cons_self ..))
    have qual : Qualifies (Series.bank c c.serial) cash :=
      (positive ((read_iff ..).mp e) hit (ps:=ps) rfl inside).2
    rw [post] at p
    obtain ⟨fund,_,rsv⟩ := (postings_iff r.measure c b cash ps qual d room).mp ⟨out,p⟩
    rw [s] at rsv
    refine ⟨qual,ne,d,s,fund,bound.mpr (.inr ⟨rsv,?_⟩)⟩
    by_cases k : r.cap = .priority
    · exact lim k
    have eq : ceiling r c = c.senior.units := by
      cases u : r.cap <;> simp [ceiling,u] <;> contradiction
    rw [eq]
    exact face.mp limit
  · rintro ⟨qual,ne,d,s,fund,allowed⟩
    have pos := qual.2.2.2
    obtain ⟨rsv,lim⟩ := (bound.mp allowed).resolve_left (Nat.ne_of_gt pos)
    have cap := Nat.le_trans lim (ceiling_le r c)
    have seniorRoom : b.moved + sumBy Prod.snd ps ≤ c.senior.units := by omega
    obtain ⟨out,p⟩ := (postings_iff r.measure c b cash ps qual d room).mpr
      ⟨fund,seniorRoom,by rwa [s]⟩
    exact ⟨out,(key out).mpr ⟨full.mpr ⟨ne,d,s,fun _ => lim⟩,face.mpr cap,post.symm ▸ p⟩⟩

theorem senior_iff {r c ys b z} (h : Checked r c ys b) (s : Specifies r c ys z)
    (cash : Item Delivery) (ord : Trace.Admissible
      ((ys ++ [(⟨cash,.senior,true⟩ : Row)]).map Row.cash)) (out : Book) :
    read r c (ys ++ [⟨cash,.senior,true⟩]) = some out ↔
    Qualifies c.senior cash ∧ cash.what.units ≤ z.allocation.ledger.seniorOpen ∧ out = b := by
  rw [next_iff h _ ord]
  obtain ⟨_,_,_,⟨_,_,_,sen,m⟩,_⟩ := s
  have cap := h.2.2.2.2.1
  simp only [extra,direct_iff,sum_append,sumBy,senior,sent,postings,Series.consume,
    Option.some.injEq,if_true,Nat.add_zero]
  rw [eq_comm (a:=b) (b:=out)]
  apply and_congr_right; intro _
  exact and_congr_left (fun _ => by omega)

theorem assignee_iff {r c ys b z} (h : Checked r c ys b) (s : Specifies r c ys z)
    (cash : Item Delivery) (ord : Trace.Admissible
      ((ys ++ [(⟨cash,.assignee,true⟩ : Row)]).map Row.cash)) (out : Book) :
    let n := z.allocation.ledger.titleMoved - z.collected
    read r c (ys ++ [⟨cash,.assignee,true⟩]) = some out ↔
    Qualifies (acquired c n) cash ∧ cash.what.units ≤ n ∧ out = b := by
  dsimp only
  rw [next_iff h _ ord,s.2.1,s.2.2.2.1.2.2.2.2]
  obtain ⟨_,_,_,cap,paid⟩ := amounts h
  simp [extra,direct_iff,sum_append,sumBy,senior,sent,postings,Series.consume,cap,and_assoc]
  rw [eq_comm (a:=b) (b:=out)]
  intro _
  exact and_congr_left (fun _ => by omega)

theorem junior_iff {r c ys b z} (h : Checked r c ys b) (s : Specifies r c ys z)
    (cash : Item Delivery) (ord : Trace.Admissible
      ((ys ++ [(⟨cash,.junior,true⟩ : Row)]).map Row.cash)) (out : Book) :
    read r c (ys ++ [⟨cash,.junior,true⟩]) = some out ↔
    Qualifies c.junior cash ∧ cash.what.units ≤ z.allocation.ledger.juniorOpen ∧
    out = Series.enter r.measure c b ⟨cash,none⟩ := by
  rw [next_iff h _ ord]
  have cap := h.2.2.2.2.1
  have low := s.2.2.2.1.2.1
  have g := (counted h).1
  simp [extra,sum_append,sumBy,senior,sent,postings,ticket,cap]
  rw [Series.consume,Local.guarded,Series.mayEnter]
  simp [Series.Admissible,Series.Within,Series.consume,and_assoc]
  intro _
  exact and_congr (by omega) eq_comm

end Next

section Identification

private theorem sameAddress {a b : Bond} {x : Item Delivery}
    (p : Qualifies a x) (q : Qualifies b x) :
    (a.deal,a.key) = (b.deal,b.key) ∧ a.debtor = b.debtor ∧ a.creditor = b.creditor :=
  ⟨Prod.ext (p.1.symm.trans q.1) (p.2.1.symm.trans q.2.1),
    p.2.2.1.1.trans q.2.2.1.1.symm,p.2.2.1.2.1.trans q.2.2.1.2.1.symm⟩




theorem addresses {r c xs b} (h : Checked r c xs b) {x : Row} (m : x ∈ xs) :
    (Qualifies c.junior x.cash ↔ x.route = .junior) ∧
    (Qualifies c.senior x.cash ↔ x.route = .senior) ∧
    (Qualifies (acquired c b.moved) x.cash ↔ x.route = .assignee) ∧
    (Qualifies (Series.bank c c.serial) x.cash ↔ ∃ ps, x.route = .forward ps) := by
  obtain ⟨d,s,a⟩ := fromDebtor h m
  obtain ⟨pairs,same,ne,notJ,_⟩ := h.1.1
  have js (u : Qualifies c.junior x.cash) (v : Qualifies c.senior x.cash) :=
    ne (sameAddress u v).2.2
  have ja (u : Qualifies c.junior x.cash) (v : Qualifies (acquired c b.moved) x.cash) :=
    pairs (sameAddress u v).1
  have sa (u : Qualifies c.senior x.cash) (v : Qualifies (acquired c b.moved) x.cash) :=
    ne (sameAddress u v).2.2.symm
  have jf (u : Qualifies c.junior x.cash) (v : Qualifies (Series.bank c c.serial) x.cash) :=
    notJ (sameAddress u v).2.1
  have sf (u : Qualifies c.senior x.cash) (v : Qualifies (Series.bank c c.serial) x.cash) :=
    notJ (same.trans (sameAddress u v).2.1)
  have af (u : Qualifies (acquired c b.moved) x.cash)
      (v : Qualifies (Series.bank c c.serial) x.cash) :=
    notJ (same.trans (sameAddress u v).2.1)
  cases k : x.route with
  | junior =>
    have u := s k
    exact ⟨⟨fun _ => rfl,fun _ => u⟩,by simp [k,show ¬ _ from js u],
      by simp [k,show ¬ _ from ja u],by simp [k,show ¬ _ from jf u]⟩
  | senior =>
    have u := d k
    have wrong : ¬ Qualifies c.junior x.cash := fun j => js j u
    exact ⟨by simp [k,wrong],⟨fun _ => rfl,fun _ => u⟩,by simp [k,show ¬ _ from sa u],
      by simp [k,show ¬ _ from sf u]⟩
  | assignee =>
    obtain ⟨_,pr,_⟩ := a k
    have u : Qualifies (acquired c b.moved) x.cash := ⟨pr.1,pr.2.1,
      ⟨pr.2.2.1.1,pr.2.2.1.2.1,pr.2.2.1.2.2.1,pr.2.2.1.2.2.2.1,rfl⟩,pr.2.2.2⟩
    have j : ¬ Qualifies c.junior x.cash := fun v => ja v u
    have s' : ¬ Qualifies c.senior x.cash := fun v => sa v u
    exact ⟨by simp [k,j],by simp [k,s'],⟨fun _ => rfl,fun _ => u⟩,by simp [k,show ¬ _ from af u]⟩
  | forward ps =>
    obtain ⟨pre,post,cut⟩ := cut_of_mem m
    have tr := h.2.2.2.1 _ _ _ cut
    simp only [Condition,k] at tr
    obtain ⟨p,part⟩ : ∃ p, p ∈ ps := by
      cases ps with
      | nil => exact False.elim (tr.1 rfl)
      | cons p ps => exact ⟨p,List.mem_cons_self ..⟩
    have u : Qualifies (Series.bank c c.serial) x.cash := (positive h m k part).2
    have j : ¬ Qualifies c.junior x.cash := fun v => jf v u
    have s' : ¬ Qualifies c.senior x.cash := fun v => sf v u
    have a' : ¬ Qualifies (acquired c b.moved) x.cash := fun v => af v u
    simp [k,j,s',a',u]



theorem volumes {r c xs t z} (h : result r c xs t = some z) :
    let ys := actual xs t
    let cash := ys.map Row.cash
    Received c.senior t cash z.direct ∧ Received c.junior t cash (sumBy junior ys) ∧
    Received (Series.bank c c.serial) t cash z.allocation.ledger.titleMoved ∧
    Received (acquired c z.allocation.ledger.titleMoved) t cash z.collected := by
  obtain ⟨⟨b,ok⟩,d,u,_,bal,_⟩ := (result_iff ..).mp h
  have move := bal.2.2.2.2
  have eq := (counted ok).2.1
  dsimp only
  rw [d,u,move]
  have aux (ys : List Row) (sub : ∀ x ∈ ys, x ∈ actual xs t) :
      volume c.senior t (ys.map Row.cash) = sumBy senior ys ∧
      volume c.junior t (ys.map Row.cash) = sumBy junior ys ∧
      volume (Series.bank c c.serial) t (ys.map Row.cash) = sumBy sent ys ∧
      volume (acquired c b.moved) t (ys.map Row.cash) = sumBy redeemed ys := by
    induction ys with
    | nil => exact ⟨rfl,rfl,rfl,rfl⟩
    | cons x ys ih =>
      have m := sub x (List.mem_cons_self ..)
      obtain ⟨j,s,a,f⟩ := addresses ok m
      have time := ((actual_iff ..).mp m).2.2
      obtain ⟨d',j',m',u'⟩ := ih (fun y p => sub y (List.mem_cons_of_mem _ p))
      have bank : (if x.cash.time.through t = true ∧
          (Series.bank c c.serial).direct x.cash = true then x.cash.what.units else 0) = sent x := by
        split
        · next pos =>
          obtain ⟨ps,k⟩ := f.mp ((direct_iff ..).mp pos.2)
          simp [sent,k]
        · next neg =>
          have no (ps) (k : x.route = .forward ps) :=
            neg ⟨time,(direct_iff ..).mpr (f.mpr ⟨ps,k⟩)⟩
          cases k : x.route <;> simp [sent,k]
          exact False.elim (no _ k)
      simp only [List.map_cons,volume,d',j',m',u',sumBy,bank]
      cases k : x.route <;> simp [time,direct_iff,s,j,a,senior,junior,redeemed,k]
  obtain ⟨d',j',m',u'⟩ := aux (actual xs t) (fun _ => id)
  rw [eq] at u'
  exact ⟨(received_iff ..).mp d',(received_iff ..).mp j',
    (received_iff ..).mp m',(received_iff ..).mp u'⟩

end Identification



theorem prohibited {r c ms xs t a z f} (h : run r c ms xs t a = some (z,f)) :
    f = true ↔ ∃ q, a = some q ∧ q.time.through t = true ∧ Affects r c (actual xs q.time) q := by
  have k := ((run_iff ..).mp h).2.2.2.2.2
  cases a with
  | none => simp [Finding] at k; simp [k]
  | some q =>
    cases e : q.time.through t with
    | false => simp [Finding,e] at k; simp [k,e]
    | true =>
      simp only [Finding,e,if_true] at k
      simpa [e] using k.2.2

end Dogma.Rank.Direct
