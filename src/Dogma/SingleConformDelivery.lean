import Dogma.SingleConform
import Dogma.PersonChecks
import Dogma.TimeRule




set_option autoImplicit false
namespace Dogma.SingleConform
open Standard Standard.Conform Quality

def AtKind (xs : List Rule) (s : Source) (n : Nat) :=
  (∃ r ∈ xs, r.source = s) ∧ ∀ r ∈ xs, r.source = s → r.n = n

def Site (v : Fallback) (xs : List Rule) (n : Nat) : Prop :=
  ((∃ r ∈ xs, Primary r) ∧ ∀ r ∈ xs, Primary r → r.n = n) ∨
  ((¬ ∃ r ∈ xs, Primary r) ∧ match v with
    | .jointly => xs ≠ [] ∧ ∀ r ∈ xs, r.n = n
    | .bySource => AtKind xs .custom n ∨ AtKind xs .ordinary n
    | .anyRule => ∃ r ∈ xs, r.n = n)

def address {α : Type} (get : α → Nat) (r : Rule) : Conform.Demand α :=
  ⟨r.source, fun x => r.n == get x⟩

theorem map_nil {α β : Type} (xs : List α) (f : α → β) :
    xs.map f = [] ↔ xs = [] := by cases xs <;> simp

theorem site_iff {α : Type} (v) (xs : List Rule) (get : α → Nat) (a) :
    Fits v (xs.map (address get)) a ↔ Site v xs (get a) := by
  have someRule (p : Conform.Demand α → Prop) :
      (∃ d ∈ xs.map (address get), p d) ↔ ∃ r ∈ xs, p (address get r) := by
    constructor
    · rintro ⟨d,m,h⟩
      obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
      exact ⟨r,k,h⟩
    · rintro ⟨r,k,h⟩
      exact ⟨_,List.mem_map.mpr ⟨r,k,rfl⟩,h⟩
  cases v <;> simp only [Fits,Site,AnyMain,ForKind,AtKind,All,someRule,Ne,map_nil] <;>
    simp [List.mem_map,address,primary_iff]

theorem listed (v xs n) (p : Site v xs n) : ∃ r ∈ xs, r.n = n := by
  have kind (s) (h : AtKind xs s n) : ∃ r ∈ xs, r.n = n := by
    obtain ⟨⟨r,m,w⟩,f⟩ := h
    exact ⟨r,m,f r m w⟩
  rcases p with ⟨⟨r,m,w⟩,f⟩ | ⟨_,h⟩
  · exact ⟨r,m,f r m w⟩
  cases v with
  | jointly =>
    cases xs with
    | nil => exact (h.1 rfl).elim
    | cons r rs => exact ⟨r,List.mem_cons_self ..,h.2 r (List.mem_cons_self ..)⟩
  | bySource => exact Or.elim h (kind _) (kind _)
  | anyRule => exact h

def reading : Reading → Fallback
  | .together => .jointly
  | .alternative => .anyRule


theorem allowed_iff (w xs n) : Site (reading w) xs n ↔ Allowed w xs n := by
  by_cases hp : ∃ r ∈ xs, Primary r
  · obtain ⟨r,m,p⟩ := hp
    have hp : ∃ r ∈ xs, Primary r := ⟨r,m,p⟩
    have no : ¬∀ a ∈ xs, ¬Primary a := fun h => h r m p
    simp only [Allowed,Governs,Cumulative,Site,hp,no,false_and,or_false,true_and,
      or_true,not_true_eq_false,true_implies]
    constructor
    · exact fun f => ⟨⟨r,⟨m,p⟩,f r m p⟩,fun s h => f s h.1 h.2⟩
    · exact fun h s k l => h.2 s ⟨k,l⟩
  · have all : ∀ a ∈ xs, ¬ Primary a := fun a m p => hp ⟨a,m,p⟩
    have gov (r) : Governs xs r ↔ r ∈ xs := ⟨And.left,fun m => ⟨m,Or.inr all⟩⟩
    cases w <;> simp [Site,Allowed,reading,Cumulative,gov,hp]
    intro h
    constructor
    · intro ne
      cases xs with
      | nil => exact (ne rfl).elim
      | cons r rs => exact ⟨r,List.mem_cons_self ..,h r (List.mem_cons_self ..)⟩
    · rintro ⟨r,m,_⟩ e
      subst xs
      exact List.not_mem_nil r m



def fixed (ds : List (Conform.Demand Event)) : Question Event :=
  ⟨.named, fun
    | .obligation => .resolved ⟨309,0⟩
    | _ => .missing, false, fun _ _ => ds⟩

theorem fixed_met (v ds a) : Met v (fixed ds) a ↔ Fits v ds a := by
  exact ⟨fun ⟨_,_,_,p⟩ => p,fun p => ⟨.obligation,⟨309,0⟩,rfl,p⟩⟩

theorem fixed_miss (v ds a) : Miss v (fixed ds) a ↔ ds ≠ [] ∧ ¬ Fits v ds a := by
  exact ⟨fun ⟨_,_,_,p⟩ => p,fun p => ⟨.obligation,⟨309,0⟩,rfl,p⟩⟩

def term (f : Event → Bool) : Question Event := fixed [⟨.term,f⟩]

theorem term_met (v f e) : Met v (term f) e ↔ f e = true := by
  simp [term,fixed_met,← Conform.exact,accepts,main,Source.primary,List.isEmpty,
    List.filter,allMatch,List.all]

theorem term_miss (v f e) : Miss v (term f) e ↔ ¬ f e = true := by
  rw [← term_met v f e,term,fixed_miss,fixed_met]
  simp

def questions (o : Order) (first : Moment) : List (Question Event) :=
  [term (fun e => o.claim.direct e.act),
   term (fun e => e.act.what.units == o.claim.units),
   term (fun e => first.through e.act.time),
   term (fun e => e.act.time.through o.due),
   fixed (o.atPlace.map (address Event.place))]

def check (v : Fallback) (o : Order) (first : Moment) (e : Event) :=
  judge v (questions o first) e

def Deviation (v : Fallback) (o : Order) (first : Moment) (e : Event) :=
  ¬Qualifies o.claim e.act ∨ e.act.what.units ≠ o.claim.units ∨
  e.act.time.earlier first = true ∨ o.due.earlier e.act.time = true ∨
  (o.atPlace ≠ [] ∧ ¬ Site v o.atPlace e.place)

theorem before (x y : Moment) : x.through y = false ↔ y.earlier x = true := by
  rw [Bool.eq_false_iff,Ne,Moment.through_iff,Moment.before_iff]
  omega

theorem check_no (v o first e) : check v o first e = .no ↔ Deviation v o first e := by
  simp [check,no_iff,questions,term_miss,fixed_miss,site_iff,Deviation,← direct_iff,before,map_nil]

theorem check_yes (v o first e) :
    check v o first e = .yes ↔ Qualifies o.claim e.act ∧
    e.act.what.units = o.claim.units ∧ first.through e.act.time = true ∧
    e.act.time.through o.due = true ∧ Site v o.atPlace e.place := by
  have m : ∃ q, q ∈ questions o first := ⟨_,List.mem_cons_self ..⟩
  rw [check,yes_iff,Meets,and_iff_right m]
  simp [questions,term_met,fixed_met,site_iff,direct_iff]

theorem period_iff (w o first e) :
    Quality.period w o e first = true ↔
    check (reading w) o first e = .yes ∧ e.received = true := by
  simp only [Quality.inside,check_yes,allowed_iff,Exact,Moment.through_iff]
  simp [and_assoc,and_left_comm,and_comm]

theorem quality_iff (w o first e) :
    check (reading w) o first e = .yes ↔
      first.through e.act.time = true ∧ (inspect w o e).conforms = true := by
  simp only [check_yes,allowed_iff,conformity_iff,Exact,Moment.through_iff]
  simp [and_assoc,and_left_comm,and_comm]

theorem only_due (v o e) :
    check v o o.due e = .yes ↔ Qualifies o.claim e.act ∧
      e.act.what.units = o.claim.units ∧ e.act.time = o.due ∧ Site v o.atPlace e.place := by
  have same (x y : Moment) : x.through y = true ∧ y.through x = true ↔ y = x := by
    cases x; cases y
    simp [Moment.through_iff]
    omega
  rw [check_yes,← and_assoc (a := o.due.through e.act.time = true),same]

theorem resolved (v o first e) : check v o first e ≠ .conflict := by
  have ok (ds : List (Conform.Demand Event)) : grade v (fixed ds) [] e ≠ .conflict := by
    change verify v ds [] e ≠ .conflict
    unfold verify
    split
    · decide
    split <;> decide
  have clear : ¬ (questions o first).any (fun q => grade v q [] e == .conflict) = true := by
    simp [List.any_eq_true,questions,term,ok]
  unfold check judge assess
  rw [if_neg clear]
  repeat' first | split | decide

theorem check_unknown (v o first e) :
    check v o first e = .unknown ↔ ¬Deviation v o first e ∧ o.atPlace = [] := by
  have h := resolved v o first e
  have k : check v o first e = .unknown ↔
      check v o first e ≠ .no ∧ check v o first e ≠ .yes := by
    cases hk : check v o first e <;> simp_all
  rw [k,Ne,Ne,check_no,check_yes]
  apply and_congr_right
  intro p
  simp [Deviation,← direct_iff,← before] at p
  obtain ⟨d,u,l,r,n⟩ := p
  simp only [← direct_iff,d,u,l,r,true_and]
  constructor
  · intro f
    by_cases z : o.atPlace = []
    · exact z
    exact (f (n z)).elim
  · intro m f
    obtain ⟨a,b,_⟩ := listed _ _ _ f
    rw [m] at b
    exact List.not_mem_nil a b

theorem receipt (v o first e received) :
    check v o first {e with received := received} = check v o first e := by
  have no : check v o first {e with received := received} = .no ↔ check v o first e = .no := by
    rw [check_no,check_no]
    rfl
  have yes : check v o first {e with received := received} = .yes ↔ check v o first e = .yes := by
    rw [check_yes,check_yes]
  have l := resolved v o first {e with received := received}
  have r := resolved v o first e
  cases x : check v o first {e with received := received} <;> cases y : check v o first e <;> simp_all



def someSite (v : Fallback) (xs : List Rule) :=
  xs.any fun r => accepts v (xs.map (address id)) r.n

theorem someSite_iff (v xs) : someSite v xs = true ↔ ∃ n, Site v xs n := by
  simp only [someSite,List.any_eq_true,Conform.exact,site_iff,id]
  constructor
  · rintro ⟨r,_,h⟩
    exact ⟨r.n,h⟩
  · rintro ⟨n,h⟩
    obtain ⟨r,m,rfl⟩ := listed v xs n h
    exact ⟨r,m,h⟩

def basic (o : Order) (first : Moment) :=
  o.claim.conduct == .doAct && decide (0 < o.claim.units) && first.through o.due



def compatible (v : Fallback) (o : Order) (first : Moment) : Evidence :=
  if basic o first then
    if o.atPlace.isEmpty then .unknown
    else Evidence.ofOption (some (someSite v o.atPlace))
  else .no

theorem possible_iff (v o first) :
    (∃ e, check v o first e = .yes) ↔ basic o first = true ∧ ∃ n, Site v o.atPlace n := by
  simp only [check_yes,basic,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨e,h,k,l,u,s⟩
    have m := h.2.2.1.2.2.1
    have pos := h.2.2.2
    rw [k] at pos
    refine ⟨⟨⟨m,pos⟩,?_⟩,e.place,s⟩
    rw [Moment.through_iff] at l u ⊢
    omega
  · rintro ⟨⟨⟨mode,pos⟩,time⟩,n,s⟩
    let b := o.claim
    let e : Event := ⟨⟨0,b.deal,first,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩,n,false⟩
    exact ⟨e,⟨rfl,rfl,⟨rfl,rfl,mode,rfl,rfl⟩,pos⟩,rfl,
      (Moment.through_iff ..).mpr (.inr ⟨rfl,Nat.le_refl _⟩),time,s⟩

theorem compatible_iff (v o first) :
    compatible v o first = .yes ↔ ∃ e, check v o first e = .yes := by
  rw [possible_iff,← someSite_iff]
  unfold compatible
  cases o.atPlace with
  | nil => cases basic o first <;> simp [List.isEmpty,someSite,List.any]
  | cons r rs =>
    cases basic o first <;> cases someSite v (r::rs) <;> simp [List.isEmpty,Evidence.ofOption]

theorem missing_iff (v o first) :
    compatible v o first = .unknown ↔ basic o first = true ∧ o.atPlace = [] := by
  unfold compatible
  cases o.atPlace with
  | nil => cases basic o first <;> simp [List.isEmpty]
  | cons r rs =>
    cases basic o first <;> cases someSite v (r::rs) <;> simp [List.isEmpty,Evidence.ofOption]

theorem impossible_iff (v o first) :
    compatible v o first = .no ↔
      basic o first = false ∨ (o.atPlace ≠ [] ∧ ¬ ∃ n, Site v o.atPlace n) := by
  rw [← someSite_iff]
  unfold compatible
  cases o.atPlace with
  | nil => cases basic o first <;> simp [List.isEmpty]
  | cons r rs =>
    cases basic o first <;> cases someSite v (r::rs) <;> simp [List.isEmpty,Evidence.ofOption]



def qualified (v : Fallback) (o : Order) (first : Moment) (e : Event) :=
  match compatible v o first with
  | .yes => check v o first e
  | .no | .conflict => Evidence.conflict
  | .unknown => Evidence.unknown

theorem qualified_no (v o first e) : qualified v o first e = .no ↔
    Deviation v o first e ∧ ∃ b, check v o first b = .yes := by
  rw [← check_no,← compatible_iff]
  unfold qualified
  cases compatible v o first <;> simp

theorem recover_strong (v o first e) : qualified v o first e = .no ↔
    ∃ acts, Conform.Joint.strong v (questions o first) acts e = .no := by
  simp only [qualified_no,obtainable,← check_no,check,yes_iff]

theorem qualified_yes (v o first e) :
    qualified v o first e = .yes ↔ check v o first e = .yes := by
  unfold qualified
  constructor
  · cases compatible v o first <;> simp
  · intro h
    rw [(compatible_iff ..).mpr ⟨e,h⟩]
    exact h

theorem incompatible (v o first) (h : compatible v o first = .no) :
    (∀ e, qualified v o first e = .conflict) ∧
    (¬ ∃ e, check v o first e = .yes) ∧
    ∀ acts e, Conform.Joint.strong v (questions o first) acts e ≠ .no := by
  have bad (e) : qualified v o first e = .conflict := by simp [qualified,h]
  refine ⟨bad,?_,?_⟩
  · rw [← compatible_iff,h]
    decide
  · intro acts e g
    have no := (recover_strong ..).mpr ⟨acts,g⟩
    rw [bad] at no
    cases no

theorem time_alone (v o first e) (direct : Qualifies o.claim e.act)
    (full : e.act.what.units = o.claim.units) (site : Site v o.atPlace e.place) :
    check v o first e = .no ↔
      e.act.time.earlier first = true ∨ o.due.earlier e.act.time = true := by
  simp [check_no,Deviation,direct,full,site]



theorem days (w b places window e) :
    check (reading w) (Timing.order b places window e) ⟨window.start,0⟩ e = .yes ↔
      Timing.timelyTender w b places window e = true := by
  simp only [check_yes,allowed_iff,Timing.order,Moment.through_iff,Timing.tender_iff]
  have lo : window.start < e.act.time.day ∨
      window.start = e.act.time.day ∧ 0 ≤ e.act.time.pos ↔ window.start ≤ e.act.time.day := by
    omega
  have hi : e.act.time.day < window.last ∨
      e.act.time.day = window.last ∧ e.act.time.pos ≤ e.act.time.pos ↔ e.act.time.day ≤ window.last := by
    omega
  rw [lo,hi]
  simp [and_assoc,and_left_comm,and_comm]

end Dogma.SingleConform
