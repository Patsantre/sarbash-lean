import Dogma.TermsAcquired

set_option autoImplicit false
namespace Dogma.Cession.TermsAcquired
open TermsAt

variable {α : Type}




structure Edit (α : Type) where
  route : Route
  subject : Address
  transfer : Move
  title : Title
  was : α
  now : α
  deriving Repr, DecidableEq

abbrev Sheet (α : Type) := List (Clause α)
abbrev Roll (α : Type) := List (Stop.Term α)
abbrev Result (α : Type) := Report (Roll α)

def Live (f : Case) (x : Clause α) :=
  Applies f.move.old (identify f.initial) f.move.date x

def AppliesEdit (f : Case) (xs : Sheet α) (v : Route) (e : Edit α) :=
  v ≠ .ordinary ∧ e.route = v ∧ e.subject = identify f.initial ∧
  e.transfer = f.move ∧ e.title = f.title ∧ e.was ≠ e.now ∧
  ∃ x ∈ xs, Live f x ∧ x.value = e.was

variable [DecidableEq α]



def resolve (f : Case) (xs : Sheet α) (info : Option (Edit α)) (v : Route) :
    Option (Option (Edit α)) :=
  if v = .ordinary then some none
  else info.bind fun e =>
    if e.route == v && e.subject == identify f.initial && e.transfer == f.move &&
        e.title == f.title && e.was != e.now &&
        xs.any (fun x => active f.move.old (identify f.initial) f.move.date x && x.value == e.was)
    then some (some e) else none

def Instruction (f : Case) (xs : Sheet α) (info : Option (Edit α)) (v : Route) :
    Option (Edit α) → Prop
  | none => v = .ordinary
  | some e => info = some e ∧ AppliesEdit f xs v e

theorem resolve_iff (f : Case) (xs : Sheet α) (info : Option (Edit α))
    (v : Route) (op : Option (Edit α)) :
    resolve f xs info v = some op ↔ Instruction f xs info v op := by
  by_cases o : v = .ordinary
  · cases op <;> simp [Instruction,resolve,AppliesEdit,o]
  cases op with
  | none => cases info <;> simp [resolve,Instruction,o] <;> split <;> simp
  | some e =>
    cases info with
    | none => simp [resolve,Instruction,o]
    | some d =>
      by_cases eq : d = e
      · subst d
        simp [resolve,Instruction,AppliesEdit,Live,o,List.any_eq_true,active_iff,and_assoc]
      · simp [resolve,Instruction,o,eq]

def value (op : Option (Edit α)) (x : Clause α) :=
  match op with
  | none => x.value
  | some e => if x.value = e.was then e.now else x.value

def deliver (f : Case) (xs : Sheet α) (op : Option (Edit α)) : Sheet α :=
  (xs.filter (active f.move.old (identify f.initial) f.move.date)).map fun x =>
    {x with holder := f.move.next, value := value op x}

def roll (f : Case) (xs : Sheet α) (op : Option (Edit α)) : Roll α :=
  (deliver f xs op).map (fun y => (Stop.save y).value)

theorem deliver_iff (f : Case) (xs : Sheet α) (op : Option (Edit α)) (y : Clause α) :
    y ∈ deliver f xs op ↔ ∃ x ∈ xs, Live f x ∧
      {x with holder := f.move.next, value := value op x} = y := by
  simp [deliver,List.mem_map,List.mem_filter,Live,active_iff,and_assoc]

theorem term_iff (f : Case) (xs : Sheet α) (op : Option (Edit α)) (y : Stop.Term α) :
    y ∈ roll f xs op ↔ ∃ x ∈ xs, Live f x ∧ y = ⟨value op x,x.stops⟩ := by
  rw [roll,List.mem_map]
  constructor
  · rintro ⟨w,m,rfl⟩
    obtain ⟨x,k,g,rfl⟩ := (deliver_iff ..).mp m
    exact ⟨x,k,g,rfl⟩
  · rintro ⟨x,k,g,rfl⟩
    exact ⟨_,(deliver_iff ..).mpr ⟨x,k,g,rfl⟩,rfl⟩



inductive Written (f : Case) (op : Option (Edit α)) : Sheet α → Roll α → Prop
  | empty : Written f op [] []
  | keep {x xs ys} : Live f x → Written f op xs ys →
      Written f op (x :: xs) (⟨value op x,x.stops⟩ :: ys)
  | skip {x xs ys} : ¬ Live f x → Written f op xs ys → Written f op (x :: xs) ys

theorem roll_iff (f : Case) (xs : Sheet α) (op : Option (Edit α)) (ys : Roll α) :
    roll f xs op = ys ↔ Written f op xs ys := by
  have cons (x : Clause α) (zs : Sheet α) :
      roll f (x::zs) op =
      if active f.move.old (identify f.initial) f.move.date x then
        ⟨value op x,x.stops⟩ :: roll f zs op else roll f zs op := by
    simp only [roll,deliver,List.filter_cons]
    split <;> rfl
  constructor
  · rintro rfl
    induction xs with
    | nil => exact .empty
    | cons x xs ih =>
      rw [cons]
      split
      · rename_i h
        exact .keep ((active_iff ..).mp h) ih
      · rename_i h
        exact .skip (fun l => h ((active_iff ..).mpr l)) ih
  · intro h
    induction h with
    | empty => rfl
    | keep l _ ih => rw [cons,if_pos ((active_iff ..).mpr l),ih]
    | skip l _ ih => rw [cons,if_neg (fun m => l ((active_iff ..).mp m)),ih]



def onRoute (f : Case) (xs : Sheet α) (info : Option (Edit α)) (v : Route) :
    Option (Result α) :=
  (ledger f).bind fun pair =>
    (resolve f xs info v).map fun op =>
      ⟨pair.1,pair.2,f.move.date,⟨pair.2.current.terms.due,roll f xs op⟩⟩

structure Text (f : Case) (xs : Sheet α) (info : Option (Edit α))
    (v : Route) (a : Result α) : Prop where
  facts : Facts f a.prior
  shift : a.acquired = successor a.prior f.move
  point : a.date = f.move.date
  due : a.terms.due = f.initial.terms.due
  rows : ∃ op, Instruction f xs info v op ∧ Written f op xs a.terms.other

theorem onRoute_iff (f : Case) (xs : Sheet α) (info : Option (Edit α))
    (v : Route) (a : Result α) :
    onRoute f xs info v = some a ↔ Text f xs info v a := by
  rw [onRoute,Option.bind_eq_some]
  constructor
  · rintro ⟨⟨s,z⟩,h,k⟩
    obtain ⟨op,w,rfl⟩ := Option.map_eq_some.mp k
    obtain ⟨g,e⟩ := (ledger_iff ..).mp h
    have due := congrArg (fun r : Right => r.terms.due) (preserved h).2.2.1
    exact ⟨g,e,rfl,due,op,(resolve_iff ..).mp w,(roll_iff ..).mp rfl⟩
  · intro t
    obtain ⟨op,w,k⟩ := t.rows
    have h := (ledger_iff ..).mpr ⟨t.facts,t.shift⟩
    refine ⟨_,h,Option.map_eq_some.mpr ⟨op,(resolve_iff ..).mpr w,?_⟩⟩
    have due : a.acquired.current.terms.due = f.initial.terms.due := by
      rw [(preserved h).2.2.1]
    dsimp only
    rw [due,← t.due,← t.point,(roll_iff ..).mpr k]

def answers (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α)) :=
  r.options.map fun v => (v,onRoute f xs info v)

theorem pair_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (y : Option (Result α)) :
    (v,y) ∈ answers f xs r info ↔ Compatible r v ∧ onRoute f xs info v = y := by
  rw [answers,List.mem_map]
  constructor
  · rintro ⟨u,k,e⟩
    obtain ⟨rfl,q⟩ := Prod.mk.inj e
    exact ⟨(options_iff ..).mp k,q⟩
  · rintro ⟨h,rfl⟩
    exact ⟨v,(options_iff ..).mpr h,rfl⟩

theorem answers_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (a : Result α) :
    (v,some a) ∈ answers f xs r info ↔ Compatible r v ∧ Text f xs info v a := by
  rw [pair_iff,onRoute_iff]

theorem unresolved_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) :
    (v,none) ∈ answers f xs r info ↔ Compatible r v ∧ ¬∃ a, Text f xs info v a := by
  simp only [pair_iff,← onRoute_iff]
  cases onRoute f xs info v <;> simp


theorem exists_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (s : Mail.State) (ys : Roll α) :
    (∃ a, (v,some a) ∈ answers f xs r info ∧ a.prior = s ∧ a.terms.other = ys) ↔
    Compatible r v ∧ Facts f s ∧ ∃ op, Instruction f xs info v op ∧ Written f op xs ys := by
  constructor
  · rintro ⟨a,k,rfl,rfl⟩
    obtain ⟨c,t⟩ := (answers_iff ..).mp k
    exact ⟨c,t.facts,t.rows⟩
  · rintro ⟨c,g,w⟩
    exact ⟨⟨s,successor s f.move,f.move.date,⟨f.initial.terms.due,ys⟩⟩,
      (answers_iff ..).mpr ⟨c,⟨g,rfl,rfl,rfl,w⟩⟩,rfl,rfl⟩


def former (f : Case) (xs : Sheet α) : Roll α :=
  contents f.move.old (xs.map Stop.save) (identify f.initial) f.move.date

theorem original (f : Case) (xs : Sheet α) : roll f xs none = former f xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have k : active f.move.old (identify f.initial) f.move.date (Stop.save x) =
        active f.move.old (identify f.initial) f.move.date x := rfl
    simp only [roll,deliver,former,contents,List.map_cons,List.filter_cons,k] at ih ⊢
    split
    · simp only [List.map_cons,ih]; rfl
    · exact ih

theorem ordinary_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (a : Result α) :
    (.ordinary,some a) ∈ answers f xs r info ↔
    Compatible r .ordinary ∧ Facts f a.prior ∧ a.acquired = successor a.prior f.move ∧
    a.date = f.move.date ∧ a.terms.due = f.initial.terms.due ∧ a.terms.other = former f xs := by
  rw [answers_iff]
  constructor
  · rintro ⟨c,t⟩
    obtain ⟨op,w,k⟩ := t.rows
    cases op with
    | none => exact ⟨c,t.facts,t.shift,t.point,t.due,((roll_iff ..).mpr k).symm.trans (original ..)⟩
    | some e => exact False.elim (w.2.1 rfl)
  · rintro ⟨c,g,m,d,u,k⟩
    exact ⟨c,⟨g,m,d,u,none,rfl,(roll_iff ..).mp ((original ..).trans k.symm)⟩⟩




theorem alternative_iff {f : Case} {xs : Sheet α} {r : Rules} {info : Option (Edit α)}
    {a : Result α} (h : (.ordinary,some a) ∈ answers f xs r info) (k : Title) :
    (.ordinary,some a) ∈ answers {f with title := k} xs r info ↔ k.Valid f.move := by
  obtain ⟨c,g,m,d,u,w⟩ := (ordinary_iff ..).mp h
  rw [ordinary_iff,retitle_iff g]
  exact ⟨fun y => y.2.1,fun v => ⟨c,v,m,d,u,w⟩⟩

theorem different {f : Case} {xs : Sheet α} {v : Route} {e : Edit α}
    (h : AppliesEdit f xs v e) : roll f xs (some e) ≠ former f xs := by
  obtain ⟨_,_,_,_,_,ne,x,m,l,old⟩ := h
  intro eq
  have mem : Stop.Term.mk e.was x.stops ∈ roll f xs none :=
    (term_iff ..).mpr ⟨x,m,l,by simp [value,old]⟩
  rw [original,← eq] at mem
  obtain ⟨y,_,_,w⟩ := (term_iff ..).mp mem
  have impossible : e.was = value (some e) y := congrArg Stop.Term.value w
  unfold value at impossible
  split at impossible <;> simp_all



theorem changed_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) :
    (∃ a, (v,some a) ∈ answers f xs r info ∧ a.terms.other ≠ former f xs) ↔
    Compatible r v ∧ (∃ s, Facts f s) ∧ ∃ e, info = some e ∧ AppliesEdit f xs v e := by
  constructor
  · rintro ⟨a,h,ne⟩
    obtain ⟨c,t⟩ := (answers_iff ..).mp h
    obtain ⟨op,w,k⟩ := t.rows
    cases op with
    | none => exact False.elim (ne (((roll_iff ..).mpr k).symm.trans (original ..)))
    | some e => exact ⟨c,⟨_,t.facts⟩,e,w⟩
  · rintro ⟨c,⟨s,g⟩,e,i,l⟩
    obtain ⟨a,h,_,eq⟩ := (exists_iff f xs r info v s (roll f xs (some e))).mpr
      ⟨c,g,some e,⟨i,l⟩,(roll_iff ..).mp rfl⟩
    exact ⟨a,h,eq.symm ▸ different l⟩



def Established (r : Rules) : Route → Prop
  | .ordinary => r.law = .no ∧ r.contract = .no
  | .statute => r.law = .yes ∧ (r.contract = .no ∨ r.contract = .unknown ∧ r.clash = true)
  | .pact => (r.law = .no ∨ r.law = .unknown ∧ r.clash = true) ∧ r.contract = .yes
  | .both => r.law = .yes ∧ r.contract = .yes ∧ r.clash = false

theorem established_iff (r : Rules) (v : Route) : r.options = [v] ↔ Established r v := by
  obtain ⟨l,c,k⟩ := r
  cases l <;> cases c <;> cases k <;> cases v <;> simp [Established] <;> decide

def choose (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α)) :=
  match r.options with
  | [v] => (onRoute f xs info v).map (v,·)
  | _ => none

theorem choose_iff (f : Case) (xs : Sheet α) (r : Rules) (info : Option (Edit α))
    (v : Route) (a : Result α) :
    choose f xs r info = some (v,a) ↔ Established r v ∧ Text f xs info v a := by
  rw [choose,← established_iff,← onRoute_iff]
  rcases r.options with _|⟨u,_|⟨w,ws⟩⟩ <;> simp [Option.map_eq_some]
  constructor
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨h,rfl⟩

end Dogma.Cession.TermsAcquired
