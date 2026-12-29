import Dogma.BankStandstill



set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Standstill
open Docket.Advice (Notice Told posted declared delivered tells_iff)



structure Mail where
  letters : List Notice
  limit : Option Moment
  complete : Bool

def hit (x : Input) (m : Mail) (p : Person) (bound : Moment) :=
  (posted x.decision x.cut m.letters).any (served x.people x.span bound p)

theorem hit_iff (x m p bound) : hit x m p bound = true ↔
    Told x.decision x.cut bound m.letters p := by
  simp only [hit,List.any_eq_true,served,sent,Bool.and_eq_true,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨l,inLog,b,j,k,a,f,_,w,t,u⟩
    obtain ⟨n,e,z,s,y,rfl⟩ := (delivered ..).mp inLog
    obtain ⟨q,v,i⟩ := (tells_iff ..).mp f
    exact ⟨n,e,z,s,y,b,j,k,a,q,v,i,Option.some.inj w,t,u⟩
  · rintro ⟨n,e,z,s,y,b,j,k,a,q,v,i,w,t,u⟩
    exact ⟨_,(delivered ..).mpr ⟨n,e,z,s,y,rfl⟩,b,j,k,a,
      (tells_iff ..).mpr ⟨q,v,i⟩,rfl,congrArg some w,t,u⟩

def identified (x : Input) := declared x.decision && !x.invoked.isEmpty


def received (x : Input) (m : Mail) (o : Order) :=
  decide (o ∈ orders x) && identified x && hit x m o.recipient x.cut

theorem received_iff (x m o) : received x m o = true ↔
    o ∈ orders x ∧ declared x.decision = true ∧
    Told x.decision x.cut x.cut m.letters o.recipient := by
  simp only [received,identified,Bool.and_eq_true,decide_eq_true_eq,hit_iff,and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨And.right, fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_⟩ := h
  change x.invoked ≠ [] at ne
  cases e : x.invoked <;> simp_all [List.isEmpty]

def comparable (x : Input) (m : Mail) :=
  identified x && m.limit.all (x.file.start.through ·)




def candidateLetter (x : Input) (m : Mail) (o : Order) :=
  (posted x.decision x.cut m.letters).any fun l =>
    served x.people x.span (m.limit.getD x.file.start) o.recipient {l with stated := true}

def checkable (x : Input) (m : Mail) (o : Order) :=
  (identified x || !candidateLetter x m o) && m.limit.all (x.file.start.through ·)

theorem candidate_of_hit {x m o}
    (h : hit x m o.recipient (m.limit.getD x.file.start) = true) :
    candidateLetter x m o = true := by
  obtain ⟨l,k,a⟩ := List.any_eq_true.mp h
  apply List.any_eq_true.mpr
  have said := a
  simp only [served,sent,Bool.and_eq_true,and_assoc] at said
  obtain ⟨_,_,_,_,flag,_⟩ := said
  exact ⟨l,k,by simpa [served,sent,flag] using a⟩




def performance (x : Input) (m : Mail) (o : Order) : Option Review.Timing :=
  if o ∈ orders x then
    if !checkable x m o then some .unclear
    else if hit x m o.recipient (m.limit.getD x.file.start) then some .prompt
    else match m.limit with
      | none => some .unclear
      | some t => if t.earlier x.cut then
                    if m.complete then some .late else some .unclear
                  else some .waiting
  else none

private theorem checked_prompt (x m o) : performance x m o = some .prompt ↔
    o ∈ orders x ∧ checkable x m o = true ∧
    Told x.decision x.cut (m.limit.getD x.file.start) m.letters o.recipient := by
  rw [← hit_iff]
  by_cases i : o ∈ orders x
  · cases c : checkable x m o <;> cases l : m.limit <;>
      simp [performance,i,c,l] <;> repeat' first | split | simp_all
  · simp [performance,i]

theorem late_iff (x m o) : performance x m o = some .late ↔
    o ∈ orders x ∧ checkable x m o = true ∧ m.complete = true ∧
    ∃ t, m.limit = some t ∧ t.earlier x.cut = true ∧
      ¬ Told x.decision x.cut t m.letters o.recipient := by
  simp only [← hit_iff]
  by_cases i : o ∈ orders x
  · cases l : m.limit <;> cases c : checkable x m o <;>
      simp [performance,i,c,l] <;> split <;> simp_all <;> split <;> simp_all <;>
        split <;> simp_all
  · simp [performance,i]

theorem waiting_iff (x m o) : performance x m o = some .waiting ↔
    o ∈ orders x ∧ checkable x m o = true ∧
    ∃ t, m.limit = some t ∧ t.earlier x.cut = false ∧
      ¬ Told x.decision x.cut t m.letters o.recipient := by
  simp only [← hit_iff]
  by_cases i : o ∈ orders x
  · cases l : m.limit <;> cases c : checkable x m o <;>
      simp [performance,i,c,l] <;> split <;> simp_all <;> split <;> simp_all <;>
        split <;> simp_all
  · simp [performance,i]

theorem prompt_iff (x m o) : performance x m o = some .prompt ↔
    o ∈ orders x ∧ comparable x m = true ∧
    Told x.decision x.cut (m.limit.getD x.file.start) m.letters o.recipient := by
  rw [checked_prompt,← hit_iff]
  cases h : hit x m o.recipient (m.limit.getD x.file.start)
  · simp
  · simp [checkable,comparable,candidate_of_hit (o := o) h]

theorem prompt_received {x m o} (h : performance x m o = some .prompt) :
    received x m o = true := by
  obtain ⟨i,c,n,k,t,a,b,d,e,g,p,s,v,r,u,j,_⟩ := (prompt_iff ..).mp h
  have known := (Bool.and_eq_true ..).mp c
  exact (received_iff ..).mpr ⟨i,((Bool.and_eq_true ..).mp known.1).1,
    n,k,t,a,b,d,e,g,p,s,v,r,u,j,b⟩

theorem silence (x o t) (issued : o ∈ orders x) (valid : x.file.start.through t = true) :
    performance x ⟨[],some t,true⟩ o =
      (if t.earlier x.cut then some .late else some .waiting) := by
  simp [performance,issued,checkable,candidateLetter,posted,Option.all,valid,hit]


theorem review_iff (x m) (h : happened x = true) :
    Docket.Advice.review x.decision x.cut m.limit m.letters = some .prompt ↔
      ∀ o ∈ orders x, performance x m o = some .prompt := by
  obtain ⟨_,_,_,_,_,_,_,gn,gp,np,_,_,time⟩ := (happened_iff x).mp h
  rw [Docket.Advice.prompt_iff]
  constructor
  · rintro ⟨d,_,_,_,_,l,all⟩ o issued
    obtain ⟨_,p,addr,rfl⟩ := (issued_iff ..).mp issued
    have yes := all p addr
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ne,_⟩ := all p addr
    change x.invoked ≠ [] at ne
    have known : (!x.invoked.isEmpty) = true := by
      cases k : x.invoked <;> simp_all [List.isEmpty]
    have v : declared x.decision = true := by
      simpa only [declared,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
        and_assoc] using d
    have valid : m.limit.all (x.file.start.through ·) = true := by
      cases k : m.limit with
      | none => rfl
      | some t => exact l t k
    exact (prompt_iff ..).mpr ⟨issued,by simp [comparable,identified,v,known,valid],yes⟩
  · intro all
    have a := (prompt_iff ..).mp (all (order x x.people.named)
      ((issued_iff ..).mpr ⟨h,_,.inl rfl,rfl⟩))
    have c := a.2.1
    simp only [comparable,identified,Bool.and_eq_true,declared,List.all_eq_true,
      decide_eq_true_eq,beq_iff_eq,and_assoc] at c
    refine ⟨c.1,time,np,Ne.symm gn,Ne.symm gp,?_,?_⟩
    · intro t k
      have v := c.2.2
      rw [k] at v
      exact v
    · intro p addr
      exact ((prompt_iff ..).mp (all (order x p) ((issued_iff ..).mpr ⟨h,p,addr,rfl⟩))).2.2

end Dogma.Guarantee.Pause.Standstill
