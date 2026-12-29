import Dogma.GrantDualTitleLedger



set_option autoImplicit false
namespace Dogma.GrantDualTitle
open SoloGrant

private def state (f : File) (t : Moment) (side : Text → Record) : Answer :=
  let b := (side f.text).task
  let n := volume b t (taken f t)
  ⟨b,n,decide (n = 0),holder (view f t side) n⟩

def inspect (f : File) (t : Moment) (k l : Key) : Option (Answer × Answer) :=
  if formed f t k l && valid f t then
    some (state f t Text.first, state f t Text.second)
  else none

def Result (f : File) (t : Moment) (side : Text → Record) (a : Answer) : Prop :=
  let b := (side f.text).task
  a.undertaking = b ∧ Received b t (taken f t) a.received ∧
  (a.stillOwed = true ↔ Outstanding.Current b t (taken f t) (request b)) ∧
  Title (view f t side) a.received a.owner

theorem current {f t r k} (g : Term f r k) (h : Ledger f t) :
    Outstanding.Current r.task t (taken f t) (request r.task) ↔
    volume r.task t (taken f t) = 0 := by
  obtain ⟨_,p,_,_,act,_,num⟩ := g
  simp [Outstanding.Current,request,p.1,act,num,h.receipts,← received_iff]

private theorem state_iff {f t side k} (a : Answer) (g : Term f (side f.text) k)
    (h : Ledger f t) (bound : (entries f t (side f.text).task).length ≤ 1) :
    state f t side = a ↔ Result f t side a := by
  have le : volume (side f.text).task t (taken f t) ≤ 1 := by rwa [count h]
  cases a with
  | mk b n v y =>
    simp only [state,Result,Answer.mk.injEq,← received_iff,current g h]
    constructor
    · rintro ⟨rfl,rfl,rfl,rfl⟩
      exact ⟨rfl,rfl,by simp,(rightful _ _ _ le).mp rfl⟩
    · rintro ⟨rfl,rfl,q,u⟩
      have eq : decide (volume (side f.text).task t (taken f t) = 0) = v := by
        cases v <;> simp at q ⊢ <;> exact q
      exact ⟨rfl,rfl,eq,(rightful _ _ _ le).mpr u⟩

private theorem joint (f t k l x y) :
    inspect f t k l = some (x,y) ↔ Signed f t k l ∧ Ledger f t ∧
    state f t Text.first = x ∧ state f t Text.second = y := by
  simp only [inspect,Bool.and_eq_true,← formed_iff,← valid_iff]
  split <;> simp_all

theorem inspect_iff (f t k l x y) :
    inspect f t k l = some (x,y) ↔ Signed f t k l ∧ Ledger f t ∧
    Result f t Text.first x ∧ Result f t Text.second y := by
  rw [joint]
  apply and_congr_right
  intro g
  apply and_congr_right
  intro h
  exact and_congr (state_iff x g.first h h.first) (state_iff y g.second h h.second)

theorem exists_iff (f t k l) :
    (∃ x y, inspect f t k l = some (x,y)) ↔ Signed f t k l ∧ Ledger f t := by
  constructor
  · rintro ⟨x,y,p⟩
    obtain ⟨g,h,_⟩ := (inspect_iff ..).mp p
    exact ⟨g,h⟩
  · rintro ⟨g,h⟩
    exact ⟨_,_,(joint ..).mpr ⟨g,h,rfl,rfl⟩⟩



def Phase (f : File) (t : Moment) (b : Bond) (start : Person) (a : Answer) : Prop :=
  (¬ Handed f t b ∧ a = ⟨b,0,true,start⟩) ∨
  (Handed f t b ∧ a = ⟨b,1,false,b.creditor⟩)

private theorem phase_iff {f t} (s : Text → Record) (a : Answer)
    (h : Ledger f t) (bound : (entries f t (s f.text).task).length ≤ 1)
    (cl : (s f.text).clause = .ownership ∨ (s f.text).clause = .atAgreement) :
    state f t s = a ↔ Phase f t (s f.text).task (holder (view f t s) 0) a := by
  let b := (s f.text).task
  have le : volume b t (taken f t) ≤ 1 := by rwa [count h]
  have z := zero_iff h b
  have one : holder (view f t s) 1 = b.creditor := by
    rcases cl with c|c <;> simp [holder,view,obligation,c,b]
  change (⟨b,_,_,_⟩ : Answer) = a ↔ Phase f t b _ a
  have cases01 : volume b t (taken f t) = 0 ∨ volume b t (taken f t) = 1 := by omega
  rcases cases01 with e|e
  · simp [e,Phase,z.mp e,eq_comm]
  · have got : Handed f t b := by
      rw [handed_iff]
      have n := e.symm.trans (count h b)
      cases es : entries f t b with
      | nil => simp [es] at n
      | cons x xs => exact ⟨x,List.mem_cons_self ..⟩
    simp [e,Phase,got,one,eq_comm]

theorem mixed_iff (f : File) (t k l x y)
    (usual : f.text.first.clause = .ownership)
    (early : f.text.second.clause = .atAgreement) :
    inspect f t k l = some (x,y) ↔ Signed f t k l ∧ Ledger f t ∧
      Phase f t f.text.first.task f.owner x ∧
      Phase f t f.text.second.task f.text.second.task.creditor y := by
  rw [joint]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro h
  rw [phase_iff Text.first x h h.first (.inl usual),
      phase_iff Text.second y h h.second (.inr early)]
  simp [holder,view,obligation,usual,early]

theorem before {f : File} {t : Moment} (k l : Key) (lt : t.earlier f.signed = true) :
    inspect f t k l = none := by
  cases eq : inspect f t k l with
  | none => rfl
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have bad := ((inspect_iff ..).mp eq).1.reached
    simp only [Moment.through_iff,Moment.before_iff] at lt bad
    omega

theorem atSigning {f : File} {k l} (g : Signed f f.signed k l) (h : Ledger f f.signed)
    (usual : f.text.first.clause = .ownership)
    (early : f.text.second.clause = .atAgreement) :
    inspect f f.signed k l =
      some (⟨f.text.first.task,0,true,f.owner⟩,
        ⟨f.text.second.task,0,true,f.text.second.task.creditor⟩) := by
  have empty (b : Bond) : ¬ Handed f f.signed b := by
    intro u
    obtain ⟨e,m⟩ := (handed_iff ..).mp u
    obtain ⟨p,cut⟩ := included (List.mem_filter.mp m).1
    have after := (h.related e p).elim (fun x => x.1) (fun x => x.1)
    simp only [Moment.through_iff,Moment.before_iff] at cut after
    omega
  exact (mixed_iff _ _ _ _ _ _ usual early).mpr
    ⟨g,h,.inl ⟨empty _,rfl⟩,.inl ⟨empty _,rfl⟩⟩

theorem afterBoth {f : File} {t k l} (g : Signed f t k l) (h : Ledger f t)
    (usual : f.text.first.clause = .ownership)
    (early : f.text.second.clause = .atAgreement)
    (x : Handed f t f.text.first.task) (y : Handed f t f.text.second.task) :
    inspect f t k l =
      some (⟨f.text.first.task,1,false,f.text.first.task.creditor⟩,
        ⟨f.text.second.task,1,false,f.text.second.task.creditor⟩) := by
  exact (mixed_iff _ _ _ _ _ _ usual early).mpr
    ⟨g,h,.inr ⟨x,rfl⟩,.inr ⟨y,rfl⟩⟩


theorem everyCut {f : File} {t k l} (g : Signed f t k l) (h : Ledger f t)
    (usual : f.text.first.clause = .ownership)
    (early : f.text.second.clause = .atAgreement)
    (s : Moment) (start : f.signed.through s = true) (stop : s.through t = true) (x y) :
    inspect f s k l = some (x,y) ↔
      Phase f s f.text.first.task f.owner x ∧
      Phase f s f.text.second.task f.text.second.task.creditor y := by
  have a : Signed f s k l := {g with reached := start}
  rw [mixed_iff _ _ _ _ _ _ usual early]
  exact ⟨fun p => p.2.2,fun p => ⟨a,earlierLedger h stop,p⟩⟩

theorem bothEnds {f : File} {t k l} (g : Signed f t k l) (h : Ledger f t)
    (usual : f.text.first.clause = .ownership)
    (early : f.text.second.clause = .atAgreement)
    (x : Handed f t f.text.first.task) (y : Handed f t f.text.second.task) :
    inspect f f.signed k l =
      some (⟨f.text.first.task,0,true,f.owner⟩,
        ⟨f.text.second.task,0,true,f.text.second.task.creditor⟩) ∧
    inspect f t k l =
      some (⟨f.text.first.task,1,false,f.text.first.task.creditor⟩,
        ⟨f.text.second.task,1,false,f.text.second.task.creditor⟩) := by
  have a : Signed f f.signed k l := {g with reached := by simp [Moment.through]}
  exact ⟨atSigning a (earlierLedger h g.reached) usual early,
    afterBoth g h usual early x y⟩

end Dogma.GrantDualTitle
