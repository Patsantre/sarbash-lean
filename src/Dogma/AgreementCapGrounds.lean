import Dogma.CeilingStipulation
import Dogma.EventKeys





set_option autoImplicit false
namespace Dogma.Redress.Cap.Agreement

def Earlier (e : Entry) (c : Clause) : Prop :=
  let d := e.incident.debt
  c.deal=d.deal ∧ c.debt=d.key ∧ c.beneficiary=d.debtor ∧ c.byParty=d.creditor ∧
  e.incident.kind≠.none ∧ c.signed.earlier e.incident.event=true

def Personal (r : Reach) (c : Clause) : Prop :=
  c.consumer=true ∨ (r=.author ∧ c.adhesion=true)

def Specific (e : Entry) (s : Scope) : Prop :=
  s=.kind e.kind ∨ (s=.breach e.kind e.incident.kind ∧ e.incident.kind≠.none)




def Lower (e : Entry) (s : Option Law) (c : Clause) : Prop :=
  ∃ u, s=some u ∧ u.item=.losses ∧ Specific e u.area ∧
    ((∃ n, u.upper=some n ∧ c.cap<n) ∨ (u.upper=none ∧ u.actualOnly=true))

def Ban (r : Reach) (e : Entry) (s : Option Law) (c : Clause) :=
  Earlier e c ∧ Lower e s c ∧ Personal r c

theorem earlier_iff (e c) : before e c=true ↔ Earlier e c := by
  simp [before,addresses,parties,Earlier,and_assoc]

theorem lower_iff (e s c) :
    (protectedAmount e s=true ∧ evades (selected e s) c=true) ↔ Lower e s c := by
  rw [protected_iff]
  constructor
  · rintro ⟨⟨u,h,k,a⟩,v⟩
    obtain ⟨p,m,j⟩ := (match_iff ..).mp h
    refine ⟨u,p,m,?_,?_⟩
    · rcases k with k|k
      · exact Or.inl k
      · right
        exact ⟨k,by simpa [k] using j⟩
    · rw [h] at v
      cases t : u.upper with
      | none => exact Or.inr ⟨rfl,by simpa [t] using a⟩
      | some n => exact Or.inl ⟨n,rfl,by simpa [evades,t] using v⟩
  · rintro ⟨u,p,m,j,d⟩
    have h : selected e s=some u := (match_iff ..).mpr
      ⟨p,m,j.elim Or.inl (fun w => Or.inr (Or.inr w))⟩
    have k := j.elim (Or.inl (b:=u.area=.breach e.kind e.incident.kind))
      (fun w => Or.inr w.1)
    rw [h]
    rcases d with ⟨n,t,l⟩|⟨t,a⟩
    · exact ⟨⟨u,rfl,k,Or.inl (by simp [t])⟩,by simp [evades,t,l]⟩
    · exact ⟨⟨u,rfl,k,Or.inr a⟩,by simp [evades,t]⟩

theorem ban_iff (r e s c) : void400 r e s c=true ↔ Ban r e s c := by
  rw [status,Ban,← earlier_iff,← lower_iff]
  simp only [Personal,and_assoc]

theorem consumer (r e s c) (h : c.consumer=true) :
    void400 r e s c=true ↔ Earlier e c ∧ Lower e s c := by
  simp [ban_iff,Ban,Personal,h]

theorem readings (e s c) :
    (void400 .author e s c=true ∧ void400 .common e s c=false) ↔
    Earlier e c ∧ Lower e s c ∧ c.consumer=false ∧ c.adhesion=true := by
  rw [dispute,← earlier_iff,← lower_iff]
  simp only [and_assoc]

theorem industry (e c r u k) (h : u.area=Scope.activity k) :
    void400 r e (some u) c=false := by
  simp [← Bool.not_eq_true,ban_iff,Ban,Lower,Specific,h]



inductive Effect where | outside | void | voidable deriving DecidableEq, Repr
def response (hit : Bool) := if hit then Effect.void else Effect.outside

theorem effect (r e s c) :
    (response (void400 r e s c)=.void ↔ Ban r e s c) ∧
    (response (void400 r e s c)=.outside ↔ ¬Ban r e s c) ∧
    response (void400 r e s c)≠.voidable := by
  rw [← ban_iff]
  cases void400 r e s c <;> decide




inductive Other where | penalty | interest | named (id : Key) deriving DecidableEq, Repr
inductive Head where | damages | separate (what : Other) deriving DecidableEq, Repr
structure Minimum where
  id : Key
  episode : Incident
  head : Head
  consumersOnly : Bool
  advanceOnly : Bool
  threshold : Nat
  deriving DecidableEq, Repr

structure Register where
  index : Option (List Key)
  rows : List Minimum
  deriving DecidableEq, Repr

def closed (f : Register) :=
  let ks := f.rows.map Minimum.id
  f.index.any fun ns => EventKeys.distinct ns && EventKeys.distinct ks &&
    ns.all (fun k => decide (k ∈ ks)) && ks.all (fun k => decide (k ∈ ns))

def Complete (f : Register) :=
  ∃ ns, f.index=some ns ∧ EventKeys.Unique ns ∧ EventKeys.Unique (f.rows.map Minimum.id) ∧
    ∀ k, k∈ns ↔ ∃ a ∈ f.rows, a.id=k

theorem closed_iff (f) : closed f=true ↔ Complete f := by
  cases h : f.index with
  | none => simp [closed,Complete,h,Option.any]
  | some ns =>
    simp only [closed,Complete,h,Option.any,Option.some.injEq,Bool.and_eq_true,
      EventKeys.distinct_iff,List.all_eq_true,decide_eq_true_eq,List.mem_map,and_assoc]
    constructor
    · rintro ⟨a,b,u,v⟩
      exact ⟨ns,rfl,a,b,fun k => ⟨u k,v k⟩⟩
    · rintro ⟨_,rfl,a,b,j⟩
      exact ⟨a,b,fun k => (j k).mp,fun k => (j k).mpr⟩

def applies (e : Entry) (c : Clause) (w : Head) (a : Minimum) :=
  a.episode==e.incident && a.head==w && (!a.consumersOnly || c.consumer) &&
    (!a.advanceOnly || c.signed.earlier e.incident.event) && decide (c.cap<a.threshold)

def Blocks (e : Entry) (c : Clause) (w : Head) (a : Minimum) :=
  a.episode=e.incident ∧ a.head=w ∧ (a.consumersOnly=true → c.consumer=true) ∧
    (a.advanceOnly=true → c.signed.earlier e.incident.event=true) ∧ c.cap<a.threshold

theorem applies_iff (e c w a) : applies e c w a=true ↔ Blocks e c w a := by
  cases h : a.consumersOnly <;> cases k : a.advanceOnly <;>
    simp [applies,Blocks,h,k,and_assoc]

def reasons (f : Register) (e c w) :=
  (f.rows.filter (applies e c w)).map Minimum.id

theorem reason_iff (f e c w k) : k ∈ reasons f e c w ↔
    ∃ a ∈ f.rows, Blocks e c w a ∧ a.id=k := by
  simp only [reasons,List.mem_map,List.mem_filter,applies_iff,and_assoc]


def clear (f : Register) (e c w) := f.rows.all (fun a => !applies e c w a)
def veto (f : Register) (e c w) := f.rows.any (applies e c w)

theorem veto_iff (f e c w) : veto f e c w=true ↔ ∃ a ∈ f.rows, Blocks e c w a := by
  simp only [veto,List.any_eq_true,applies_iff]

theorem checks (f e c w) :
    (clear f e c w=true ↔ veto f e c w=false) ∧
    (clear f e c w=true ↔ reasons f e c w=[]) := by
  have k : clear f e c w=true ↔ veto f e c w=false := by
    rw [← Bool.not_eq_true]
    simp [clear,veto,List.all_eq_true,List.any_eq_true]
  refine ⟨k,k.trans ?_⟩
  rw [← Bool.not_eq_true,veto_iff]
  constructor
  · intro h
    cases p : reasons f e c w with
    | nil => rfl
    | cons n ns =>
      have m : n ∈ reasons f e c w := by rw [p]; exact List.mem_cons_self ..
      obtain ⟨a,j,b,_⟩ := (reason_iff ..).mp m
      exact False.elim (h ⟨a,j,b⟩)
  · rintro h ⟨a,j,b⟩
    have m := (reason_iff f e c w a.id).mpr ⟨a,j,b,rfl⟩
    simp [h] at m
end Dogma.Redress.Cap.Agreement
