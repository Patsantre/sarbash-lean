import Dogma.PartialDestination
import Dogma.DebtorChoice



set_option autoImplicit false
namespace Dogma.Personal.Cash.PartialDestination
open Destination







inductive Reading where
  | article | words | context | fullPriority
  deriving Repr, DecidableEq

def policy (v : Reading) (i : Input) : Rule :=
  match v with
  | .article => Designation.rule
  | .words => {Designation.rule with view := quotation}
  | .context => {extended with futureTie := false}
  | .fullPriority => {extended with futureTie := false, path := if covered i < i.balance.due then .timeOnly else .context}

theorem linked (v i) : (policy v i).isolatedTie = false := by cases v <;> rfl

def choose (i : Input) (v : Reading) (s : Signal) : Option Selection :=
  if check i then some (select (policy v i) i.cash i.debts s usual) else none

theorem choose_iff (i v s z) : choose i v s = some z ↔
    Facts i ∧ select (policy v i) i.cash i.debts s usual = z := by
  rw [← check_iff]
  unfold choose
  split <;> simp_all

theorem decline_iff (i v s) : choose i v s = none ↔ ¬ Facts i := by
  simp [choose,check_iff]



def Directed (i : Input) (v : Reading) (m : Message) (e : Entry) :=
  e ∈ i.debts ∧ e.bond.key = m.forKey ∧ (∃ k, Possible m k) ∧
    ∀ k, Possible m k → Manifest (policy v i).view i.cash i.debts m k

theorem named_iff (i v m e) :
    choose i v (.only m) = some (.target .appointed [e]) ↔ Facts i ∧ Directed i v m e := by
  rw [choose_iff,appoint_iff _ _ _ _ _ _ (linked ..)]
  apply and_congr_right
  intro h
  constructor
  · rintro ⟨_,_,_,_,k,all,l⟩
    have g := (Destination.named_iff i.debts m.forKey e).mp (by rw [← l]; simp)
    exact ⟨g.1,g.2,k,all⟩
  · rintro ⟨u,j,k,all⟩
    have yes : Terms plain := ⟨false,false,rfl,rfl⟩
    exact ⟨⟨k,yes,yes⟩,h.pool,h.paid,h.insufficient,k,all,by rw [← j,namesOne _ _ h.pool.2.2.1 u]⟩

theorem can_direct (i v e) :
    (∃ m, choose i v (.only m) = some (.target .appointed [e])) ↔
      Facts i ∧ e ∈ i.debts := by
  constructor
  · rintro ⟨m,g⟩
    exact ⟨((named_iff ..).mp g).1,((named_iff ..).mp g).2.1⟩
  · rintro ⟨h,mem⟩
    exact ⟨document i.cash e,(choose_iff ..).mpr ⟨h,canName _ _ _ _ (linked ..) h.short mem⟩⟩

theorem silent_iff (i v a ys) :
    choose i v .absent = some (.target a ys) ↔
      Facts i ∧ DefaultChoice (policy v i) i.cash i.debts usual a ys := by
  rw [choose_iff]
  apply and_congr_right
  intro h
  simp only [select,show consistent .absent usual = true from rfl,Destination.priority,h.short,
    linked,Bool.false_and,Bool.false_eq_true,↓reduceIte,assignment,default_iff]

variable {i : Input}

theorem article_default (h : Facts i) :
    fallback Designation.rule i.cash i.debts usual =
      if (front i.debts).length = 1 then .target .unsecured (front i.debts)
      else .stop .partialTie := by
  obtain ⟨e,m,n⟩ := h.another
  have yes : i.debts.any Entry.secured = true := List.any_eq_true.mpr ⟨i.anchor,h.member⟩
  have no : i.debts.all Entry.secured = false := Bool.eq_false_iff.mpr fun q =>
    Bool.noConfusion (n.symm.trans ((List.all_eq_true ..).mp q e m))
  simp [fallback,Designation.rule,yes,no,stage,usual,plain,barrier]

theorem article_iff (i a ys) :
    choose i .article .absent = some (.target a ys) ↔
      Facts i ∧ (front i.debts).length = 1 ∧ a = .unsecured ∧ ys = front i.debts := by
  rw [silent_iff,← default_iff]
  apply and_congr_right
  intro h
  rw [show policy .article i = Designation.rule from rfl,article_default h]
  split <;> simp_all [eq_comm]

theorem tie_iff (i) : choose i .article .absent = some (.stop .partialTie) ↔
    Facts i ∧ 1 < (front i.debts).length := by
  rw [choose_iff]
  apply and_congr_right
  intro h
  obtain ⟨e,mem,neg⟩ := h.another
  have m := (separation i.debts e i.anchor mem neg h.member.2).1
  have pos : 0 < (front i.debts).length := by
    cases k : front i.debts <;> simp [k] at m ⊢
  change select Designation.rule i.cash i.debts .absent usual = _ ↔ _
  simp only [select,show consistent .absent usual = true from rfl,Destination.priority,h.short,
    show Designation.rule.isolatedTie = false from rfl,Bool.false_and,
    Bool.false_eq_true,↓reduceIte,assignment,article_default h]
  split <;> simp <;> omega



def Lone (i : Input) (e : Entry) :=
  e ∈ i.debts ∧ e.bond.key ≠ i.anchor.bond.key ∧
  ∀ u ∈ i.debts, u.bond.key ≠ i.anchor.bond.key → u = e

theorem lone_iff (h : Facts i) (e : Entry) : front i.debts = [e] ↔ Lone i e := by
  constructor
  · intro eq
    obtain ⟨m,k⟩ := (free_iff h e).mp (by rw [eq]; simp)
    refine ⟨m,k,fun u g j => ?_⟩
    have mem := (free_iff h u).mpr ⟨g,j⟩
    simpa [eq] using mem
  · rintro ⟨m,k,unique⟩
    have one := (free_iff h e).mpr ⟨m,k⟩
    have all : ∀ u ∈ front i.debts, u=e := by
      intro u hu
      obtain ⟨g,j⟩ := (free_iff h u).mp hu
      exact unique u g j
    have hu := (From.self h.pool.2.2.1).sec.unique
    cases eq : front i.debts with
    | nil => rw [eq] at one; cases one
    | cons a xs =>
      rw [eq] at all hu
      have head := all a (by simp)
      cases xs with
      | nil => rw [head]
      | cons b tail =>
        have other := all b (by simp)
        cases hu with
        | add neq _ => exact (neq b (by simp) (by rw [head,other])).elim

theorem unique_iff (i e) :
    choose i .article .absent = some (.target .unsecured [e]) ↔ Facts i ∧ Lone i e := by
  rw [article_iff]
  apply and_congr_right
  intro h
  rw [← lone_iff h]
  exact ⟨fun g => g.2.2.symm,fun g => ⟨by rw [g]; rfl,rfl,g.symm⟩⟩

theorem context_iff (i a ys) :
    choose i .context .absent = some (.target a ys) ↔
    Facts i ∧ (((front i.debts).length = 1 ∧ a = .unsecured ∧ ys = front i.debts) ∨
      ((front i.debts).length ≠ 1 ∧
        DateResult (policy .context i) i.cash i.debts.length (front i.debts) a ys)) := by
  rw [silent_iff]
  simp [DefaultChoice,policy,extended,usual,plain,NoException]

theorem old_agrees_iff (h : Facts i) (s : Signal) :
    Designation.pick i.cover i.balance i.cash i.debts i.anchor s = choose i .article s ↔
    covered i = i.balance.due := by
  have ok := (check_iff ..).mpr h
  simp [choose,ok,old_full_iff h,policy]



def Binding (i : Input) (v : Reading) (m : Message) :=
  (∃ k, Possible m k) ∧ ∀ k, Possible m k → Manifest (policy v i).view i.cash i.debts m k

def Doubt (i : Input) (v : Reading) (m : Message) :=
  (∃ k, Possible m k ∧ Manifest (policy v i).view i.cash i.debts m k) ∧
  (∃ k, Possible m k ∧ ¬Manifest (policy v i).view i.cash i.debts m k)

theorem doubt_iff (i v m) :
    implied (policy v i).view i.cash i.debts m = .unknown ↔ Doubt i v m := by
  have mixed (e : Evidence) : e = .unknown ↔ e.allows true = true ∧ e.allows false = true := by
    cases e <;> decide
  rw [mixed]
  simp only [Doubt,implied,Evidence.conclude_iff,completions_iff,← chosen_iff,Bool.not_eq_true]

theorem inconsistent_iff (i v m) :
    implied (policy v i).view i.cash i.debts m = .conflict ↔ ¬ ∃ k, Possible m k := by
  have none (e : Evidence) : e = .conflict ↔ ¬ ∃ b, e.allows b = true := by
    cases e <;> decide
  rw [none]
  simp only [implied,Evidence.conclude_iff,completions_iff]
  apply not_congr
  exact ⟨fun ⟨_,k,h,_⟩ => ⟨k,h⟩,fun ⟨k,h⟩ => ⟨_,k,h,rfl⟩⟩

def Fallback (i : Input) (v : Reading) : Selection → Prop
  | .target a ys => DefaultChoice (policy v i) i.cash i.debts usual a ys
  | .stop w => fallback (policy v i) i.cash i.debts usual = .stop w




def Decision (i : Input) (v : Reading) (s : Signal) (z : Selection) : Prop :=
  match s with
  | .absent => Fallback i v z
  | .unknown => z = .stop .missingDirection
  | .contradictory => z = .stop .contradiction
  | .only m =>
    (Binding i v m ∧ z = .target .appointed (directGroup i.debts m.forKey)) ∨
    (Inoperative (policy v i).view i.cash i.debts m ∧ Fallback i v z) ∨
    (Doubt i v m ∧ z = .stop .missingDirection) ∨
    (¬(∃ k, Possible m k) ∧ z = .stop .contradiction)

theorem fallback_spec (i v z) :
    fallback (policy v i) i.cash i.debts usual = z ↔ Fallback i v z := by
  cases z with
  | target => exact default_iff ..
  | stop => rfl

theorem message (h : Facts i) (v m) :
    select (policy v i) i.cash i.debts (.only m) usual =
      nominate i.debts m (implied (policy v i).view i.cash i.debts m)
        (fallback (policy v i) i.cash i.debts usual) := by
  have ok : consistent (.only m) usual = true ↔ ∃ k, Possible m k := by
    rw [consistent_iff]
    have yes : Terms plain := ⟨false,false,rfl,rfl⟩
    exact ⟨fun w => w.1,fun w => ⟨w,yes,yes⟩⟩
  unfold select
  split
  · simp [Destination.priority,h.short,linked,assignment]
  · rename_i no
    rw [(inconsistent_iff i v m).mpr (mt ok.mpr no)]
    rfl

theorem decision_iff (i v s z) :
    choose i v s = some z ↔ Facts i ∧ Decision i v s z := by
  rw [choose_iff]
  apply and_congr_right
  intro h
  cases s with
  | absent =>
    simp only [select,show consistent .absent usual = true from rfl,Destination.priority,
      h.short,linked,Bool.false_and,Bool.false_eq_true,↓reduceIte,assignment,Decision,fallback_spec]
  | contradictory => exact eq_comm
  | unknown =>
    simp only [select,show consistent .unknown usual = true from rfl,Destination.priority,
      h.short,linked,Bool.false_and,Bool.false_eq_true,↓reduceIte,assignment,Decision]
    exact eq_comm
  | only m =>
    simp only [message h,Decision,Binding,← binding_iff,← no_iff,← doubt_iff,← inconsistent_iff i v m,
      ← fallback_spec]
    cases implied (policy v i).view i.cash i.debts m <;> simp [nominate,eq_comm]

private theorem default_safe (r : Rule) (p es) (w : Problem)
    (k : w = .contradiction ∨ w = .missingDirection) :
    fallback r p es usual ≠ .stop w := by
  have safe (xs : List Entry) : byDate r p (List.length es) xs ≠ .stop w := by
    unfold byDate
    dsimp only
    repeat' split
    all_goals rcases k with rfl|rfl <;> simp
  have pass (u : Selection) : stage plain u = u := rfl
  simp only [fallback,usual,pass]
  cases r.path <;> dsimp only
  · split
    · simp
    · exact safe _
  · repeat' split
    all_goals rcases k with rfl|rfl <;> simp
  · exact safe _

theorem conflict_iff (i v s) :
    choose i v s = some (.stop .contradiction) ↔ Facts i ∧ ¬ Reception s := by
  rw [decision_iff]
  have g := default_safe (policy v i) i.cash i.debts .contradiction (.inl rfl)
  cases s <;> simp [Decision,Fallback,g,Reception]

theorem missing_iff (i v s) :
    choose i v s = some (.stop .missingDirection) ↔
      Facts i ∧ (s = .unknown ∨ ∃ m, s = .only m ∧ Doubt i v m) := by
  rw [decision_iff]
  have g := default_safe (policy v i) i.cash i.debts .missingDirection (.inr rfl)
  cases s <;> simp [Decision,Fallback,g]



theorem same_direction (i m e) :
    choose i .article (.only m) = some (.target .appointed [e]) ↔
    choose i .fullPriority (.only m) = some (.target .appointed [e]) := by
  rw [named_iff,named_iff]
  rfl

theorem fullPriority_iff (h : Facts i) (gap : covered i < i.balance.due) (a ys) :
    choose i .fullPriority .absent = some (.target a ys) ↔
      DateResult (policy .fullPriority i) i.cash i.debts.length i.debts a ys := by
  rw [silent_iff]
  simp [h,DefaultChoice,policy,gap,extended,NoException,usual,plain]

theorem incompatible (h : Facts i) (gap : covered i < i.balance.due)
    (a ys) (dates : DateResult (policy .fullPriority i) i.cash i.debts.length i.debts a ys)
    (includes : i.anchor ∈ ys) :
    choose i .article .absent ≠ choose i .fullPriority .absent := by
  rw [(fullPriority_iff h gap a ys).mpr dates]
  intro eq
  obtain ⟨_,_,_,rfl⟩ := (article_iff ..).mp eq
  exact ((free_iff h i.anchor).mp includes).2 rfl

end Dogma.Personal.Cash.PartialDestination
