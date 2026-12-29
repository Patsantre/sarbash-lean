import Dogma.AbstainChoiceHistory




set_option autoImplicit false
namespace Dogma.Alternative.Abstain

variable (a : Case) (h : History) (t : Moment)



def bans := a.acts.all fun i => i.mode == .abstain

def Bans : Prop := ∀ i ∈ a.acts, i.mode = .abstain

theorem bans_iff : bans a = true ↔ Bans a := by simp [bans,Bans,List.all_eq_true]

def survivors := a.acts.filter (fun i => !hit a h t i)

def Only (i : Act) : Prop :=
  i ∈ a.acts ∧ ¬ Hit a h t i ∧ ∀ j ∈ a.acts, j ≠ i → Hit a h t j

def Ambiguous : Prop :=
  ∃ i ∈ a.acts, ∃ j ∈ a.acts, i ≠ j ∧ ¬ Hit a h t i ∧ ¬ Hit a h t j

theorem survives (i) : i ∈ survivors a h t ↔ i ∈ a.acts ∧ ¬ Hit a h t i := by
  simp [survivors,List.mem_filter,← hit_iff]

def alone (i : Act) := !hit a h t i && a.acts.all (fun j => j == i || hit a h t j)

theorem alone_iff (i) : i ∈ a.acts ∧ alone a h t i = true ↔ Only a h t i := by
  simp only [alone,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    Bool.or_eq_true,beq_iff_eq,hit_iff,Only,← Bool.not_eq_true]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun f j m n => (f j m).resolve_left n,fun f j m => if e : j = i then Or.inl e else Or.inr (f j m e)⟩

def several := (survivors a h t).any fun i => (survivors a h t).any fun j => i != j

theorem several_iff : several a h t = true ↔ Ambiguous a h t := by
  simp only [several,List.any_eq_true,survives,bne_iff_ne,Ambiguous]
  exact ⟨fun ⟨i,⟨m,n⟩,j,⟨k,l⟩,d⟩ => ⟨i,m,j,k,d,n,l⟩,
    fun ⟨i,m,j,k,d,n,l⟩ => ⟨i,⟨m,n⟩,j,⟨k,l⟩,d⟩⟩

theorem unique {i j} (x : Only a h t i) (y : Only a h t j) : i = j := by
  exact Decidable.byContradiction fun d => x.2.1 (y.2.2 _ x.1 d)

theorem ambiguous_excludes (k : Ambiguous a h t) (i) : ¬ Only a h t i := by
  obtain ⟨j,m,z,n,d,b,c⟩ := k
  intro u
  by_cases e : j = i
  · exact c (u.2.2 z n (e ▸ Ne.symm d))
  · exact b (u.2.2 j m e)



def marks (g : Parts.Trigger) : List Moment :=
  match g with
  | .first => (h.deeds.filter (fun x => x.what.actor == a.d &&
      a.acts.any (fun j => j.object == x.what.object))).map Item.time
  | .completion => [h.stop]

def Mark (g : Parts.Trigger) (u : Moment) : Prop :=
  match g with
  | .first => ∃ d ∈ h.deeds, d.what.actor = a.d ∧
      (∃ j ∈ a.acts, j.object = d.what.object) ∧ d.time = u
  | .completion => u = h.stop

theorem mark_iff (g u) : u ∈ marks a h g ↔ Mark a h g u := by
  cases g <;> simp [marks,Mark,List.mem_map,List.mem_filter,List.any_eq_true,and_assoc]

inductive Pick where
  | regular (event : Event)
  | silent (time : Moment) (act : Act)
  deriving Repr, DecidableEq

def Pick.time : Pick → Moment
  | .regular x => x.time
  | .silent u _ => u

def Pick.act : Pick → Act
  | .regular x => x.what.act
  | .silent _ i => i

variable (r : Parts.Rules) (g : Parts.Trigger) (xs : List Event)

def DAt (u : Moment) := beforeChoice r.view.reading r.a u = r.a.d



theorem throughout (u v w) (first : DAt r u) (last : DAt r w)
    (uv : u.through v = true) (vw : v.through w = true) : DAt r v := by
  unfold DAt beforeChoice at *
  by_cases b : v.through r.a.deadline = true
  · simpa [b,Moment.inclusive uv b] using first
  · have c : ¬ w.through r.a.deadline = true := fun e => b (Moment.inclusive vw e)
    simpa [b,c] using last

def Indicates (u : Moment) (i : Act) : Prop :=
  Bans r.a ∧ Mark r.a h g u ∧ h.start.through u = true ∧ u.through h.stop = true ∧
  u.through t = true ∧ DAt r h.start ∧ DAt r u ∧ Only r.a h u i

def Candidate : Pick → Prop
  | .regular x => x ∈ Parts.line r t xs ∧ Parts.Eligible r (Parts.line r t xs) x
  | .silent u i => Indicates h t r g u i

def candidates : List Pick :=
  let ys := Parts.line r t xs
  (ys.filter (Parts.candidate r ys)).map Pick.regular ++
  (marks r.a h g).bind fun u =>
    if bans r.a && u.inside h.start h.stop && u.through t &&
        beforeChoice r.view.reading r.a h.start == r.a.d &&
        beforeChoice r.view.reading r.a u == r.a.d
    then (r.a.acts.filter (alone r.a h u)).map (Pick.silent u)
    else []

theorem candidates_iff (p) : p ∈ candidates h t r g xs ↔ Candidate h t r g xs p := by
  have branch (u : Moment) (y : Pick) :
      y ∈ (if bans r.a && u.inside h.start h.stop && u.through t &&
        beforeChoice r.view.reading r.a h.start == r.a.d &&
        beforeChoice r.view.reading r.a u == r.a.d
        then (r.a.acts.filter (alone r.a h u)).map (Pick.silent u) else []) ↔
      (Bans r.a ∧ h.start.through u = true ∧ u.through h.stop = true ∧
        u.through t = true ∧ DAt r h.start ∧ DAt r u) ∧
      ∃ i, Only r.a h u i ∧ Pick.silent u i = y := by
    split
    · next ok =>
      simp only [Moment.inside,Bool.and_eq_true,beq_iff_eq,bans_iff,and_assoc] at ok
      simp only [DAt,ok,true_and,List.mem_map,List.mem_filter,alone_iff]
    · next no =>
      simp only [Moment.inside,Bool.and_eq_true,beq_iff_eq,bans_iff,and_assoc] at no
      simp only [DAt,no,false_and,List.not_mem_nil,iff_self]
  simp only [candidates,Joint.append,List.mem_map,List.mem_filter,Parts.candidate_iff,
    Joint.collect,mark_iff,branch]
  cases p with
  | regular x => simp [Candidate]
  | silent u i =>
    simp [Candidate,Indicates,and_left_comm,and_assoc,and_comm]



def First (p : Pick) : Prop :=
  Candidate h t r g xs p ∧
    ∀ q, Candidate h t r g xs q → q = p ∨ p.time.earlier q.time = true

def Unused : Prop := ∀ q, ¬ Candidate h t r g xs q

def earlierThanRest (ps : List Pick) (p : Pick) :=
  ps.all fun q => q == p || p.time.earlier q.time

private theorem uniqueFind {α : Type} (ys : List α) (f : α → Bool)
    (one : ∀ x ∈ ys, f x = true → ∀ y ∈ ys, f y = true → x = y) (z : α) :
    ys.find? f = some z ↔ z ∈ ys ∧ f z = true := by
  induction ys with
  | nil => simp [List.isEmpty]
  | cons y ys ih =>
    rw [List.find?_cons,List.mem_cons]
    by_cases e : f y = true
    · simp only [e,Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨Or.inl rfl,e⟩
      · rintro ⟨m,b⟩; exact one _ (by simp) e _ (List.mem_cons.mpr m) b
    · simp only [Bool.eq_false_iff.mpr e]
      rw [ih (fun _ m a _ j b =>
        one _ (List.mem_cons_of_mem _ m) a _ (List.mem_cons_of_mem _ j) b)]
      constructor
      · exact fun ⟨m,b⟩ => ⟨.inr m,b⟩
      · rintro ⟨(rfl|m),b⟩
        · contradiction
        · exact ⟨m,b⟩

theorem first_unique {p q} (m : First h t r g xs p) (n : First h t r g xs q) : p = q := by
  rcases n.2 _ m.1 with e|e
  · exact e
  rcases m.2 _ n.1 with f|f
  · exact f.symm
  have bad := Moment.trans e f
  simp [Moment.earlier] at bad

theorem find_iff (p : Pick) :
    let ps := candidates h t r g xs
    ps.find? (earlierThanRest ps) = some p ↔ First h t r g xs p := by
  intro ps
  have spec (x) : x ∈ ps ∧ earlierThanRest ps x = true ↔ First h t r g xs x := by
    simp [ps,earlierThanRest,List.all_eq_true,candidates_iff,First]
  rw [uniqueFind, spec]
  exact fun x i a y j b => first_unique _ _ _ _ _ ((spec x).mp ⟨i,a⟩) ((spec y).mp ⟨j,b⟩)

inductive Stage where
  | power (p : Person)
  | fixed (pick : Pick)
  | tie
  deriving DecidableEq, Repr

def tentative : Stage :=
  let ps := candidates h t r g xs
  if ps.isEmpty then .power (beforeChoice r.view.reading r.a t)
  else match ps.find? (earlierThanRest ps) with
    | some p => .fixed p
    | none => .tie

def Election : Stage → Prop
  | .power p => Unused h t r g xs ∧ beforeChoice r.view.reading r.a t = p
  | .fixed p => First h t r g xs p
  | .tie => ¬Unused h t r g xs ∧ ¬∃ p, First h t r g xs p

theorem tentative_iff (s) : tentative h t r g xs = s ↔ Election h t r g xs s := by
  have emp : (candidates h t r g xs).isEmpty = true ↔ Unused h t r g xs := by
    unfold Unused
    simp only [← candidates_iff]
    cases candidates h t r g xs with
    | nil => simp [List.isEmpty]
    | cons a as => simp [List.isEmpty]; exact ⟨a,by simp⟩
  simp only [tentative,Election,← emp,← find_iff]
  let ys := candidates h t r g xs
  change (if ys.isEmpty then _ else _) = s ↔ _
  cases s <;> simp only [Election,← emp,← find_iff] <;>
    cases e : candidates h t r g xs with
    | nil => simp [ys,e,List.isEmpty]
    | cons p ps =>
      cases f : (p::ps).find? (earlierThanRest (p::ps)) <;> simp [ys,e,f,List.isEmpty]




def baseOK :=
  (Parts.inspect r t xs).isSome && r.a.fromTime.through h.start && h.start.earlier h.stop &&
  r.a.acts.all (fun i => i.mode != .abstain || i.units == 1) &&
  Trace.ordered h.deeds && EventKeys.disjoint xs h.deeds &&
  h.spans.all (fun s => s.lo.through s.hi) &&
  covers h.spans (.register r.a.deal r.a.debt) r.a.fromTime t

def Base : Prop :=
  Parts.Frame r t xs ∧ r.a.fromTime.through h.start = true ∧ h.start.earlier h.stop = true ∧
  (∀ i ∈ r.a.acts, i.mode = .abstain → i.units = 1) ∧ Trace.Admissible h.deeds ∧
  (∀ x ∈ xs, ∀ y ∈ h.deeds, x.uid ≠ y.uid) ∧
  (∀ s ∈ h.spans, s.lo.through s.hi = true) ∧
  Covered h.spans (.register r.a.deal r.a.debt) r.a.fromTime t

theorem base_iff : baseOK h t r xs = true ↔ Base h t r xs := by
  have fr : (Parts.inspect r t xs).isSome = true ↔ Parts.Frame r t xs := by
    rw [← Parts.admittedHistory]
    unfold Parts.inspect
    cases Clock.decideAt r.view r.a t xs <;> simp
  have it (i : Act) : (i.mode != .abstain || i.units == 1) = true ↔
      (i.mode = .abstain → i.units = 1) := by cases i.mode <;> simp
  simp only [baseOK,Base,Bool.and_eq_true,fr,List.all_eq_true,it,
    Trace.ordered_iff,EventKeys.disjoint_iff,covers_iff,and_assoc]

def limit (s : Stage) : Moment :=
  match s with
  | .fixed p => p.time
  | _ => t

def endOfRace (u : Moment) : Moment :=
  if holder r.view.reading r.a = r.a.d then earlierOf u r.a.deadline else u



def checked (u : Moment) :=
  if bans r.a && beforeChoice r.view.reading r.a h.start == r.a.d &&
    (g == .first || (h.stop.through u && beforeChoice r.view.reading r.a h.stop == r.a.d))
  then r.a.acts.all (watched r.a h (endOfRace r u))
  else true

def Checked (u : Moment) : Prop :=
  Bans r.a → DAt r h.start → (g = .first ∨ (h.stop.through u = true ∧ DAt r h.stop)) →
    ∀ i ∈ r.a.acts, Watched r.a h (endOfRace r u) i

theorem checked_iff (u) : checked h r g u = true ↔ Checked h r g u := by
  unfold checked Checked
  split
  · next yes =>
    simp only [Bool.and_eq_true,bans_iff,beq_iff_eq,Bool.or_eq_true] at yes
    simp only [DAt,yes.1.1,yes.1.2,yes.2,true_implies,List.all_eq_true,watched_iff]
  · next no =>
    simp only [Bool.and_eq_true,bans_iff,beq_iff_eq,Bool.or_eq_true] at no
    exact ⟨fun _ m d b => (no ⟨⟨m,d⟩,b⟩).elim,fun _ => rfl⟩

def inspect : Option Stage :=
  let s := tentative h t r g xs
  if baseOK h t r xs && checked h r g (limit t s) then some s else none

def Determines (s : Stage) : Prop :=
  Base h t r xs ∧ Checked h r g (limit t s) ∧ Election h t r g xs s

theorem inspect_iff (s) : inspect h t r g xs = some s ↔ Determines h t r g xs s := by
  simp only [inspect,Determines,Bool.and_eq_true,base_iff,checked_iff,← tentative_iff]
  split
  · next yes =>
    simp only [Bool.and_eq_true,base_iff,checked_iff] at yes
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨yes.1,e ▸ yes.2,e⟩,And.right ∘ And.right⟩
  · next no =>
    simp only [Bool.and_eq_true,base_iff,checked_iff] at no
    constructor

    · intro f; cases f
    · rintro ⟨b,c,rfl⟩
      exact (no ⟨b,c⟩).elim

theorem unresolved :
    inspect h t r g xs = none ↔
      ¬Base h t r xs ∨ ∃ s, Election h t r g xs s ∧ ¬Checked h r g (limit t s) := by
  simp only [inspect,← tentative_iff,exists_eq_left,← base_iff,← checked_iff]
  cases b : baseOK h t r xs <;> cases c : checked h r g (limit t (tentative h t r g xs)) <;> simp [b,c]

theorem exercised (p) :
    inspect h t r g xs = some (.fixed p) ↔ Base h t r xs ∧ Checked h r g p.time ∧
      Candidate h t r g xs p ∧ ∀ q, Candidate h t r g xs q → q = p ∨ p.time.earlier q.time = true :=
  inspect_iff ..

theorem power (p) :
    inspect h t r g xs = some (.power p) ↔
      Base h t r xs ∧ Checked h r g t ∧ Unused h t r g xs ∧
      ((t.through r.a.deadline = true ∧ Holder r.view.reading r.a p) ∨
       (r.a.deadline.earlier t = true ∧
        ((Holder r.view.reading r.a r.a.d ∧ r.a.k = p) ∨
         (¬Holder r.view.reading r.a r.a.d ∧ r.a.d = p)))) := by
  rw [inspect_iff,← transfer]
  rfl

theorem returned (p) (late : r.a.deadline.earlier t = true)
    (away : holder r.view.reading r.a ≠ r.a.d) :
    inspect h t r g xs = some (.power p) ↔
      Base h t r xs ∧ Checked h r g t ∧ Unused h t r g xs ∧ p = r.a.d := by
  have no : t.through r.a.deadline = false := by
    rw [← Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at late
    omega
  rw [power,← transfer]; simp [beforeChoice,no,passes,away,eq_comm (a:=r.a.d)]

theorem atStake (p) (hit : Candidate h t r g xs p) :
    p.act ∈ r.a.acts ∧ p.time.through t = true := by
  cases p with
  | regular x => exact ⟨(Parts.authorized _ _ _ hit.2).2, Parts.visible _ _ hit.1⟩
  | silent u i =>
    obtain ⟨_,_,_,_,v,_,_,m,_⟩ := hit
    exact ⟨m,v⟩

theorem provenPrefix (u i) (answer : inspect h t r g xs = some (.fixed (.silent u i))) :
    Indicates h t r g u i ∧ ∀ j ∈ r.a.acts, Watched r.a h u j := by
  obtain ⟨ok,check,c,_⟩ := (exercised ..).mp answer
  change Indicates h t r g u i at c
  refine ⟨c,?_⟩
  obtain ⟨all,m,_,_,_,fromD,toD,_⟩ := c
  have e : endOfRace r u = u := by
    unfold endOfRace
    split
    · next eq =>
      unfold DAt beforeChoice at toD
      by_cases k : u.through r.a.deadline = true
      · simp [earlierOf,k]
      · simp [eq,k,passes,Ne.symm ok.1.2.2.1.1] at toD
    · rfl
  change Checked h r g u at check
  have a : g = .first ∨ (h.stop.through u = true ∧ DAt r h.stop) := by
    cases g with
    | first => exact .inl rfl
    | completion =>
      change u = h.stop at m
      subst u
      exact .inr ⟨by simp [Moment.through],toD⟩
  have k := check all fromD a
  rw [e] at k
  exact k



theorem prefix_iff (u p) (ok : Parts.Frame r t xs) (le : t.through u = true)
    (later : Parts.Frame r u xs) :
    Candidate h t r g xs p ↔ Candidate h u r g xs p ∧ p.time.through t = true := by
  cases p with
  | silent v i =>
    simp only [Candidate,Indicates,Pick.time]
    exact ⟨fun ⟨a,b,c,d,e,f,k,j⟩ => ⟨⟨a,b,c,d,Moment.inclusive e le,f,k,j⟩,e⟩,
      fun ⟨⟨a,b,c,d,_,f,k,j⟩,e⟩ => ⟨a,b,c,d,e,f,k,j⟩⟩
  | regular x =>
    obtain ⟨ys,eq,late⟩ := Parts.longer r t xs u ok le later
    have stable (v : x.time.through t = true) :
        Parts.Eligible r (Parts.line r u xs) x ↔ Parts.Eligible r (Parts.line r t xs) x := by
      rw [eq,← Parts.candidate_iff,← Parts.candidate_iff,Parts.candidate_stable]
      intro y m
      have b := late y m
      simp only [Moment.before_iff,Moment.through_iff] at v b ⊢
      omega
    constructor
    · rintro ⟨m,e⟩
      have v := Parts.visible r t m
      exact ⟨⟨by rw [eq]; exact Joint.append.mpr (.inl m),(stable v).mpr e⟩,v⟩
    · rintro ⟨⟨m,e⟩,v⟩
      refine ⟨?_,(stable v).mp e⟩
      rw [eq] at m
      rcases Joint.append.mp m with k|k
      · exact k
      have b := late x k
      simp only [Pick.time,Moment.before_iff,Moment.through_iff] at v b
      omega

theorem persists (p u) (was : inspect h t r g xs = some (.fixed p))
    (le : t.through u = true) (later : Base h u r xs) :
    inspect h u r g xs = some (.fixed p) := by
  obtain ⟨ok,check,yes,best⟩ := (exercised ..).mp was
  have eq := fun q => prefix_iff h t r g xs u q ok.1 le later.1
  obtain ⟨m,v⟩ := (eq p).mp yes
  apply (exercised ..).mpr
  refine ⟨later,check,m,?_⟩
  intro q y
  by_cases e : q.time.through t = true
  · exact best q ((eq q).mpr ⟨y,e⟩)
  · right
    simp only [Moment.through_iff,Moment.before_iff] at v e ⊢
    omega

theorem regularWinner (x) (win : First h t r g xs (.regular x)) :
    Parts.Wins r (Parts.line r t xs) x := by
  refine ⟨win.1.1,win.1.2,?_⟩
  intro y m k
  rcases win.2 (.regular y) ⟨m,k⟩ with e|e
  · have same := Pick.regular.inj e
    simp [same,Moment.through]
  · change x.time.earlier y.time = true at e
    simp [Moment.through,e]

private theorem strictIn {ys : List Event} (ok : Trace.Admissible ys)
    {x y : Event} (m : x ∈ ys) (n : y ∈ ys) (le : x.time.through y.time = true) :
    y = x ∨ x.time.earlier y.time = true := by
  induction ok with
  | nil => cases m
  | cons z zs _ sep ih =>
    rcases List.mem_cons.mp m with rfl|mx <;> rcases List.mem_cons.mp n with rfl|ny
    · exact .inl rfl
    · exact .inr ((Moment.before_iff ..).mpr (sep y ny).2)
    · have b := (sep x mx).2
      rw [Moment.through_iff] at le
      omega
    · exact ih mx ny

theorem byEvent (x) :
    inspect h t r g xs = some (.fixed (.regular x)) ↔
      Base h t r xs ∧ Checked h r g x.time ∧ Parts.Wins r (Parts.line r t xs) x ∧
      ∀ u i, Indicates h t r g u i → x.time.earlier u = true := by
  rw [inspect_iff]
  constructor
  · rintro ⟨b,c,f⟩
    refine ⟨b,c,regularWinner _ _ _ _ _ _ f,?_⟩
    intro u i w
    exact (f.2 (.silent u i) w).resolve_left (by intro e; cases e)
  · rintro ⟨b,c,f,k⟩
    refine ⟨b,c,⟨f.1,f.2.1⟩,?_⟩
    rintro (y|⟨u,i⟩) m
    · rcases strictIn b.1.2.2.2.2 f.1 m.1 (f.2.2 y m.1 m.2) with e|e
      · exact .inl (congrArg Pick.regular e)
      · exact .inr e
    · exact .inr (k u i m)



theorem mixed (pos : ∃ i ∈ r.a.acts, i.mode = .doAct) (x) :
    inspect h t r g xs = some (.fixed (.regular x)) ↔
      Base h t r xs ∧ Parts.Wins r (Parts.line r t xs) x := by
  obtain ⟨i,k,v⟩ := pos
  have no : ¬Bans r.a := fun b => by have f := b i k; rw [v] at f; contradiction
  rw [byEvent]
  exact ⟨fun m => ⟨m.1,m.2.2.1⟩,
    fun ⟨b,w⟩ => ⟨b,fun a => (no a).elim,w,fun _ _ e => (no e.1).elim⟩⟩


theorem mixedFree (pos : ∃ i ∈ r.a.acts, i.mode = .doAct) (p) :
    inspect h t r g xs = some (.power p) ↔
      Base h t r xs ∧ Parts.decideAt r t xs = .decided (.selectOne p) := by
  obtain ⟨i,k,v⟩ := pos
  have no : ¬Bans r.a := fun b => by have f := b i k; rw [v] at f; contradiction
  rw [inspect_iff,Parts.select_iff]
  constructor
  · rintro ⟨b,_,m,e⟩
    exact ⟨b,b.1,fun x j y => m (.regular x) ⟨j,y⟩,e⟩
  · rintro ⟨b,_,m,e⟩
    refine ⟨b,fun w => (no w).elim,?_,e⟩
    rintro (x|⟨u,j⟩) ck
    · exact m x ck.1 ck.2
    · exact no ck.1



theorem atEnd (u i) :
    inspect h t r .completion xs = some (.fixed (.silent u i)) ↔
    Base h t r xs ∧ u = h.stop ∧ h.stop.through t = true ∧ Bans r.a ∧
    DAt r h.start ∧ DAt r h.stop ∧
    (∀ j ∈ r.a.acts, Covered h.spans (.conduct r.a.d j.object) h.start h.stop) ∧
    Only r.a h h.stop i ∧
    ∀ x ∈ Parts.line r t xs, Parts.Eligible r (Parts.line r t xs) x → h.stop.earlier x.time = true := by
  constructor
  · intro ans
    obtain ⟨⟨a,m,_,_,le,b,d,o⟩,w⟩ := provenPrefix _ _ _ _ _ _ _ ans
    change u = h.stop at m
    subst u
    obtain ⟨k,_,_,f⟩ := (exercised ..).mp ans
    refine ⟨k,rfl,le,a,b,d,fun j n z l v => w j n z l v v,o,?_⟩
    intro x j e
    exact (f (.regular x) ⟨j,e⟩).resolve_left (by intro q; cases q)
  · rintro ⟨base,rfl,le,all,b,d,w,o,old⟩
    apply (exercised ..).mpr
    have ord : h.start.through h.stop = true := by simp [Moment.through,base.2.2.1]
    refine ⟨base,fun _ _ _ j n z l v _ => w j n z l v,
      ⟨all,rfl,ord,by simp [Moment.through],le,b,d,o⟩,?_⟩
    rintro (x|⟨v,j⟩) m
    · exact .inr (old x m.1 m.2)
    · obtain ⟨_,e,_,_,_,_,_,p⟩ := m
      change v = h.stop at e
      subst v
      exact .inl (congrArg (Pick.silent h.stop) (unique _ _ _ p o))

end Dogma.Alternative.Abstain
