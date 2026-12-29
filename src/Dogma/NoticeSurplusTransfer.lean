import Dogma.NoticeSurplusDuty


set_option autoImplicit false
namespace Dogma.Personal.Alert.Arrangement.Source.Surplus
open Transfer Transfer.SuretyOutcome
open Papers.Listing.Bundle (account unpaid fromTitle)


def Gap (v : View) (i : Instruction) (d : Defect) : Prop :=
  match v with
  | .byDefect .each => d ∈ i.notTold ∨ ∃ g ∈ i.notSent, g.reason = d.id
  | _ => (∃ g, g ∈ i.notSent) ∨ (∃ e, e ∈ i.notTold)

private theorem onList (w f d) : d ∈ needs w f ↔ due w f d = true := by
  simp [needs,List.mem_filter,due,and_assoc,and_left_comm,and_comm]

private theorem missed (w f d) : d ∈ pending w f ↔
    due w f d = true ∧ returned f d.available d.id f.told = false := by
  simp only [pending,List.mem_filter,onList,Bool.not_eq_true']

private theorem sheet (w r f g) : g ∈ (report w (.byDefect r) f).notSent ↔
    (g ∈ f.proof ∧ ∃ e, due w f e = true ∧ needed .objection f e g = true) ∧
    returned f g.available g.id f.sent = false := by
  simp only [report,sheets,List.mem_filter,List.any_eq_true,onList,Bool.not_eq_true']

private theorem oneGap (w r f d) (h : due w f d = true) :
    disclosed .objection f d = false ↔
      d ∈ pending w f ∨ ∃ g ∈ (report w (.byDefect r) f).notSent, g.reason = d.id := by
  simp only [missed,h, true_and]
  constructor
  · intro no
    cases t : returned f d.available d.id f.told with
    | false => exact .inl rfl
    | true =>
      right
      have found : (report w (.byDefect r) f).notSent.any (fun g => g.reason == d.id) = true := by
        cases a : (report w (.byDefect r) f).notSent.any (fun g => g.reason == d.id) with
        | true => rfl
        | false =>
          exfalso
          apply Bool.false_ne_true
          rw [← no,complete]
          refine ⟨t,?_⟩
          intro g m n
          cases b : returned f g.available g.id f.sent with
          | true => rfl
          | false =>
            have mem := (sheet w r f g).mpr ⟨⟨m,d,h,n⟩,b⟩
            exact False.elim (Bool.false_ne_true (a.symm.trans (List.any_eq_true.mpr
              ⟨g,mem,((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp n).1).1⟩)))
      simpa only [List.any_eq_true,beq_iff_eq] using found
  · intro no
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨a,b⟩ := (complete ..).mp yes
    rcases no with m | ⟨g,m,k⟩
    · exact Bool.false_ne_true (m.symm.trans a)
    obtain ⟨⟨mem,e,_,u⟩,n⟩ := (sheet ..).mp m
    have need : needed .objection f d g = true := by
      simp [needed] at u
      simp [needed,k,u]
    exact Bool.false_ne_true (n.symm.trans (b g mem need))

private theorem allGap (w f) :
    (∃ d ∈ f.issues, due w f d = true ∧ disclosed .objection f d = false) ↔
    (∃ g, g ∈ (report w (.byDefect .all) f).notSent) ∨ (∃ d, d ∈ pending w f) := by
  constructor
  · rintro ⟨d,_,h,x⟩
    rcases (oneGap w .all f d h).mp x with m | ⟨g,m,_⟩
    · exact .inr ⟨d,m⟩
    · exact .inl ⟨g,m⟩
  · rintro (⟨g,m⟩ | ⟨d,m⟩)
    · obtain ⟨⟨_,d,h,n⟩,_⟩ := (sheet ..).mp m
      have i := (List.mem_filter.mp ((onList ..).mpr h)).1
      refine ⟨d,i,h,(oneGap w .all f d h).mpr (.inr ⟨g,m,?_⟩)⟩
      simp [needed] at n
      exact n.1.1
    · have h := ((missed ..).mp m).1
      exact ⟨d,(List.mem_filter.mp ((onList ..).mpr h)).1,h,(oneGap w .all f d h).mpr (.inl m)⟩

theorem gap_iff (w v f d) (a : f.agreement = false) :
    excludedBy w v f d = true ↔ due w f d = true ∧ Gap v (advice (report w v f)) d := by
  cases v with
  | byDefect r =>
    cases r with
    | each =>
      simp only [excludedBy,excluded,a,Gap,advice,report,true_and,false_and,or_false]
      exact and_congr_right (oneGap w .each f d)
    | all =>
      simp only [excludedBy,excluded,a,Gap,advice,true_and,false_and,false_or]
      exact and_congr_right (fun _ => allGap w f)
  | byRequest =>
    have paper (g) : g ∈ (report w .byRequest f).notSent ↔
        Demand.owes w f g = true ∧ returned f g.available g.id f.sent = false := by
      simp [evidence,and_comm]
    simp only [excludedBy,Demand.excludes,Bool.and_eq_true,a,Bool.not_false,true_and,
      Demand.omission,Gap,advice,paper]
    simp only [report,missed]

structure Review where
  title : Result
  initial : Brief
  lost : List Defect
  kept : List Defect
  deriving DecidableEq, Repr

def attach (f : File) (w : Basis) (v : View) (b : Brief) (z : Result) : Review :=
  ⟨z,b,(report w v (atPayment f)).lostIssues,
    f.issues.filter (fun d => d.available.earlier f.stop && !(excludedBy w v (atPayment f) d))⟩



def review (c : Cover) (a : Joint) (f : File) (w : Basis) (v : View) : Option Review := do
  let b ← ask c a.birth a.previous a.complete f w v
  let z ← joint c a
  if f.stop = z.date ∧ z.successor.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f then
    some (attach f w v b z)
  else none

theorem review_iff (c a f w v y) :
    review c a f w v = some y ↔
    ask c a.birth a.previous a.complete f w v = some y.initial ∧
    joint c a = some y.title ∧ f.stop = y.title.date ∧
    y.title.successor.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f ∧
    y = attach f w v y.initial y.title := by
  cases h : ask c a.birth a.previous a.complete f w v with
  | none => simp [review,h]
  | some b =>
    cases j : joint c a with
    | none => simp [review,h,j]
    | some z =>
      simp only [review,h,j,bind,Option.bind,Option.some.injEq]
      constructor
      · split
        · next k => rw [Option.some.injEq]; rintro rfl; exact ⟨rfl,rfl,k.1,k.2.1,k.2.2,rfl⟩
        exact False.elim
      · rintro ⟨rfl,rfl,s,u,e,k⟩
        rw [if_pos ⟨s,u,e⟩,Option.some.injEq]
        exact k.symm

theorem fromFacts (c a f w v y) :
    review c a f w v = some y ↔
      (Facts c a.birth a.previous a.complete f ∧ y.initial = brief c a.previous f w v) ∧
      (Recorded c a ∧ ∃ n, Received c.original a.actual.time a.previous n ∧
        Effective c a.actual (c.original.units - n) a.cut y.title) ∧
      f.stop = y.title.date ∧ y.title.successor.units ≤ f.p.amount ∧
      a.actual.uid ∉ serials f ∧ y = attach f w v y.initial y.title := by
  rw [review_iff,ask_iff,solidary]



def Linked (c : Cover) (a : Joint) (f : File) (z : Result) :=
  Facts c a.birth a.previous a.complete f ∧ Recorded c a ∧
  (∃ n, Received c.original a.actual.time a.previous n ∧
    Effective c a.actual (c.original.units - n) a.cut z) ∧
  f.stop = a.actual.time ∧ z.successor.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f

theorem title_iff (c a f w v z) :
    (review c a f w v).map Review.title = some z ↔ Linked c a f z := by
  change (Review.title <$> review c a f w v) = some z ↔ _
  rw [Option.map_eq_some]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨u,j,t,m,k,_⟩ := (review_iff ..).mp h
    obtain ⟨r,e⟩ := (solidary ..).mp j
    exact ⟨((ask_iff ..).mp u).1,r,e,t.trans (fromTitle _ _ _ j).2.2.2.2.1,m,k⟩
  · rintro ⟨b,r,e,t,m,k⟩
    have j := (solidary ..).mpr ⟨r,e⟩
    have date := (fromTitle _ _ _ j).2.2.2.2.1
    refine ⟨attach f w v (brief c a.previous f w v) z,?_,rfl⟩
    exact (review_iff ..).mpr ⟨(ask_iff ..).mpr ⟨b,rfl⟩,j,t.trans date.symm,m,k,rfl⟩



theorem payment {c a f w v y} (h : review c a f w v = some y) :
    Collateral.titleOf (account c a (unpaid c a)) = some y.title ∧
    f.stop = a.actual.time ∧ y.title.terms = c.terms ∧
    y.title.successor = {c.original with creditor := c.i.surety, units := min (unpaid c a) a.actual.what.units} ∧
    0 < y.title.successor.units ∧
    y.title.successor.units ≤ y.initial.inclusive.withinLimit ∧
    y.title.held + y.title.successor.units = unpaid c a ∧
    ∃ n, Received c.original a.actual.time a.previous n ∧
      y.title.held + y.title.successor.units + n = c.original.units := by
  obtain ⟨u,j,t,le,_,_⟩ := (review_iff ..).mp h
  obtain ⟨b,q⟩ := (ask_iff ..).mp u
  obtain ⟨id,bond,sum,terms,time,rec,total⟩ := fromTitle _ _ _ j
  have p : post c a.actual (unpaid c a) a.cut = some y.title := by
    simpa only [joint,(journal ..).mpr rec,if_true,unpaid] using j
  have r := (adjudged p).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,limit,_,_,_⟩ := ((title ..).mp r).1
  rw [← (extent _ _ _ r).2.2.2.2.2.2.1] at limit
  have date := t.trans time
  have earlier : f.p.called.through a.actual.time = true := by
    rw [← date,Moment.through,b.called,Bool.or_true]
  have paid := cut_monotone c.original a.previous f.p.called a.actual.time earlier
  refine ⟨id,date,terms,bond,(intact p).2.1,?_,sum,total⟩
  rw [q]
  simp only [brief,measure,ceiling,cap,Nat.le_min]
  unfold unpaid at sum
  simp only [Transfer.remaining,fund] at limit
  cases k : c.i.totalPaymentLimit <;> simp [k] at limit ⊢ <;> omega



theorem sameTitle {c a f w v y} (h : review c a f w v = some y) (n : Nat) (w' v') :
    (review c a (resize f n) w' v').map Review.title = some y.title ↔
      y.title.successor.units ≤ n := by
  obtain ⟨b,r,e,t,_,k⟩ := (title_iff c a f w v y.title).mp (by rw [h]; rfl)
  rw [title_iff]
  constructor
  · exact fun u => u.2.2.2.2.1
  · intro m
    have pos := Nat.lt_of_lt_of_le (payment h).2.2.2.2.1 m
    exact ⟨⟨b.names,b.complete,b.born,b.ordered,b.payments,b.called,b.suit,pos,b.cover,
      b.events,b.issues,b.papers,b.standard⟩,r,e,t,m,k⟩

theorem exclusions {c a f w v y} (h : review c a f w v = some y) (d : Defect) :
    d ∈ y.lost ↔ d ∈ y.initial.instruction.mustTell ∧ Gap v y.initial.instruction d := by
  obtain ⟨u,_,_,_,_,r⟩ := (review_iff ..).mp h
  obtain ⟨b,q⟩ := (ask_iff ..).mp u
  rw [duty u, q, congrArg Review.lost r]
  change d ∈ (atPayment f).issues.filter (excludedBy w v (atPayment f)) ↔ _
  rw [List.mem_filter,gap_iff w v (atPayment f) d b.standard,required]
  exact ⟨And.right,fun p => ⟨p.1.2.1,p⟩⟩

theorem retained {c a f w v y} (h : review c a f w v = some y) (d : Defect) :
    d ∈ y.kept ↔ Available f d ∧ d ∉ y.lost := by
  have r := ((review_iff ..).mp h).2.2.2.2.2
  rw [congrArg Review.kept r,congrArg Review.lost r]
  simp only [attach,report,List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Available]
  change _ ↔ _ ∧ ¬(d ∈ f.issues ∧ excludedBy w v (atPayment f) d = true)
  constructor
  · exact fun ⟨m,p,n⟩ => ⟨⟨m,p⟩,fun k => Bool.false_ne_true (n.symm.trans k.2)⟩
  · exact fun ⟨⟨m,p⟩,n⟩ => ⟨m,p,Bool.eq_false_iff.mpr (fun k => n ⟨m,k⟩)⟩

theorem protection {c a f w v y} (h : review c a f w v = some y) (d : Defect) :
    d ∈ y.kept ↔ Available f d ∧ ¬ (Served w f ∧ Gap v y.initial.instruction d) := by
  rw [retained h,exclusions h,duty ((review_iff ..).mp h).1]
  exact and_congr_right fun k => by simp [k]

theorem silentCase {c a f w v y} (h : review c a f w v = some y) (a0 : Omission.Absent f) :
    y.lost = [] ∧ ∀ d, d ∈ y.kept ↔ Available f d := by
  have s := (Omission.silent f a0 w)
  have n : ¬ Served w f := fun p => Bool.false_ne_true (s.symm.trans ((service ..).mpr p))
  constructor
  · cases l : y.lost with
    | nil => rfl
    | cons d ds =>
      have m : d ∈ y.lost := by simp [l]
      exact (n (((duty ((review_iff ..).mp h).1 d).mp ((exclusions h d).mp m).1).1)).elim
  · intro d
    simp [protection h,n]

theorem onceAfter {c a f w v y} (h : review c a f w v = some y) :
    EventKeys.Unique (a.actual.uid :: (serials f ++ a.previous.map Item.uid)) ∧
    EventKeys.Unique (y.lost.map Defect.id) ∧ EventKeys.Unique (y.kept.map Defect.id) ∧
    ∀ d, ¬(d ∈ y.lost ∧ d ∈ y.kept) := by
  obtain ⟨⟨b,_⟩,⟨rec,_⟩,_,_,uid,r⟩ := (fromFacts ..).mp h
  have payments : a.actual.uid ∉ a.previous.map Item.uid := by
    cases rec.2.2.2.2.2.1 with | cons e _ => exact e
  have keys : a.actual.uid ∉ serials f ++ a.previous.map Item.uid := by
    simpa only [Dogma.Joint.append,not_or] using And.intro uid payments
  refine ⟨.add keys b.events,?_,?_,fun d m => ((retained h d).mp m.2).2 m.1⟩
  · rw [congrArg Review.lost r]
    simp only [attach,report]
    exact filterOnce _ b.issues _
  · rw [congrArg Review.kept r]
    simp only [attach]
    exact filterOnce _ b.issues _



def canRaise (c : Cover) (a : Joint) (f : File) (w : Basis) (v : View)
    (q : Bond) (d : Defect) : Option Bool := do
  let y ← review c a f w v
  if q = y.title.successor ∧ d ∈ f.issues ∧ d.available.earlier f.stop = true then
    some (decide (d ∈ y.kept))
  else none

theorem canRaise_iff (c a f w v q d k) :
    canRaise c a f w v q d = some k ↔
      ∃ y, review c a f w v = some y ∧ q = y.title.successor ∧ Available f d ∧
        (k = true ↔ ¬ (Served w f ∧ Gap v y.initial.instruction d)) := by
  cases h : review c a f w v with
  | none => simp [canRaise,h]
  | some y =>
    simp only [canRaise,h,bind,Option.bind,Option.some.injEq,exists_eq_left']
    split
    · next p =>
      have m : d ∈ y.kept ↔ ¬ (Served w f ∧ Gap v y.initial.instruction d) := by
        rw [protection h,and_iff_right (show Available f d from p.2)]
      rw [← m, and_iff_right p.1, and_iff_right (show Available f d from p.2)]
      cases k <;> simp
    · next p =>
      exact ⟨fun h => by contradiction,fun h => (p ⟨h.1,h.2.1⟩).elim⟩

theorem silentRight (c a f w v q d) (s : Omission.Absent f) :
    canRaise c a f w v q d = some true ↔
      ∃ y, review c a f w v = some y ∧ q = y.title.successor ∧ Available f d := by
  have n : ¬ Served w f := by rw [← service,Omission.silent _ s]; simp
  simp [canRaise_iff,n]

theorem preservation_iff (c a f w v q d) (s : Omission.Absent f) :
    canRaise c a f w v q d = some true ↔
      Available f d ∧ ∃ z, Linked c a f z ∧ q = z.successor := by
  rw [silentRight _ _ _ _ _ _ _ s]
  constructor
  · rintro ⟨y,h,e,m⟩
    exact ⟨m,y.title,(title_iff c a f w v y.title).mp (by rw [h]; rfl),e⟩
  · rintro ⟨m,z,b,e⟩
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some.mp ((title_iff c a f w v z).mpr b)
    exact ⟨y,h,e,m⟩

def statement (y : Review) : Report :=
  let i := y.initial.instruction
  ⟨i.mustTell,i.notTold,i.mustSend,i.notSent,y.lost⟩

theorem oldReview (c a f w v q r) :
    reconsider c a f w v q = some r ↔
      ∃ y, review c a f w v = some y ∧ Apart a.previous f ∧ y.initial.inclusive.extra = 0 ∧
        q = y.title.successor ∧ r = statement y := by
  rw [criterion,← before,oldGate]
  constructor
  · rintro ⟨⟨b,t,e⟩,⟨z,j,s,rfl⟩,le,u,rfl⟩
    refine ⟨attach f w v (brief c a.previous f w v) z,?_,t,e,rfl,rfl⟩
    exact (review_iff ..).mpr ⟨(ask_iff ..).mpr ⟨b,rfl⟩,j,s,le,u,rfl⟩
  · rintro ⟨y,h,t,e,rfl,rfl⟩
    obtain ⟨u,j,s,le,m,r⟩ := (review_iff ..).mp h
    obtain ⟨b,o⟩ := (ask_iff ..).mp u
    rw [o] at e
    refine ⟨⟨b,t,e⟩,⟨_,j,s,rfl⟩,le,m,?_⟩
    rw [r,o]
    rfl

end Dogma.Personal.Alert.Arrangement.Source.Surplus
