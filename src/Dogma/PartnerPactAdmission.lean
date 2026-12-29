import Dogma.PartnerPactBallot
set_option autoImplicit false

namespace Dogma.Cession.Votes.PartnerPact




inductive Policy where
  | original
  | partnership (v : Reading)
  | oneOf (a : Alternative)
  deriving Repr, DecidableEq

def original (m : Move) (sig : List Approval) (g : Group) :=
  (voters m g).map fun xs => xs.all (fun p => yes m p m.date sig)

def poll (m : Move) (sig : List Approval) : Policy → Group → Option Bool
  | .original, g => original m sig g
  | .partnership v, .partnership xs => partners m xs v sig
  | .oneOf a, .joint xs none => alternative m xs a sig
  | _, _ => none


def evaluate (mode : Policy) (r : Right) (m : Move) (t : Moment) (c : Bargain)
    (f : Facts) (b : Ban.Situation) : Option Bool :=
  (poll m f.approvals mode f.group).map fun votes =>
    allowed r m t c {f with group := .ordinary} b && votes



def Other (r : Right) (m : Move) (t : Moment) (c : Bargain) (f : Facts) (b : Ban.Situation) :=
  m.date.through t = true ∧ Matches r m ∧ 0 < r.b.units ∧ r.char = .ordinary ∧
  c.fromParty = m.old ∧ c.toParty = m.next ∧ c.willGive = true ∧ c.willTake = true ∧
  f.ban = false ∧ permission r m f = true ∧
  0 < c.quantity ∧ c.quantity ≤ r.b.units ∧ (c.quantity = r.b.units ∨ Shareable r f) ∧
  (b.ban = false ∨ Assent m f.approvals m.debtor) ∧ b.prepaidShort = 0

theorem other_iff (r m t c f b) :
    allowed r m t c {f with group := .ordinary} b = true ↔ Other r m t c f b := by
  rw [approval_iff]
  simp [Other,Permitted,voters,permission,Shareable,← vote_iff,and_assoc]

theorem Exact.combine {test : Option Bool} {valid pass rest : Prop} {ok : Bool}
    (h : Exact test valid pass) (e : ok = true ↔ rest) :
    Exact (test.map (fun v => ok && v)) valid (rest ∧ pass) := by
  obtain ⟨v,p⟩ := h
  cases test <;> simp_all [Exact,← e]

theorem partnership_iff (r m t c f b xs v out) :
    evaluate (.partnership v) r m t c {f with group := .partnership xs} b = out ↔
    Result (Partners m xs) (Other r m t c f b ∧ Agreement m xs v f.approvals) out :=
  ((partners_exact m xs v f.approvals).combine (other_iff r m t c f b)).result out

theorem oneOf_iff (r m t c f b xs a out) :
    evaluate (.oneOf a) r m t c {f with group := .joint xs none} b = out ↔
    Result (Valid m xs a) (Other r m t c f b ∧ Support m xs a f.approvals) out :=
  ((alternative_exact m xs a f.approvals).combine (other_iff r m t c f b)).result out

theorem separate_iff (r m t c) (f : Facts) (b xs) (inside : m.next ∈ xs) :
    evaluate (.partnership .separate) r m t c {f with group := .partnership xs} b = some true ↔
    evaluate (.partnership .byContract) r m t c {f with group := .partnership xs} b = some true ∧
      Assent m f.approvals m.next := by
  have e := readings m xs f.approvals inside
  rw [(partners_exact ..).2,(partners_exact ..).2] at e
  simp only [partnership_iff,Result,true_iff]
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨⟨_,q⟩,s⟩ := e.mp ⟨x,k⟩
    exact ⟨⟨x,h,q⟩,s⟩
  · rintro ⟨⟨x,h,q⟩,s⟩
    exact ⟨x,h,(e.mpr ⟨⟨x,q⟩,s⟩).2⟩


theorem original_pass (m sig g) :
    original m sig g = some true ↔ signedByAll m m.date sig g = true := by
  unfold original signedByAll
  cases voters m g <;> simp [Option.any]

theorem original_iff (r m t c f b) :
    evaluate .original r m t c f b = some true ↔ allowed r m t c f b = true := by
  have expand (x : Option Bool) (y : Bool) :
      x.map (fun z => y && z) = some true ↔ y = true ∧ x = some true := by
    cases x <;> simp
  rw [evaluate,expand,poll,original_pass,other_iff,approval_iff]
  have eq : signedByAll m m.date f.approvals f.group = true ↔
      ∃ ps, voters m f.group = some ps ∧ ∀ p ∈ ps, yes m p m.date f.approvals = true := by
    simp [all_iff,yes_iff]
  simp only [eq,Permitted,Other,← vote_iff,and_assoc,and_left_comm,and_comm]

theorem original_eq (r m t c f b) :
    (evaluate .original r m t c f b).getD false = allowed r m t c f b := by
  have h := original_iff r m t c f b
  cases e : evaluate .original r m t c f b <;>
    cases a : allowed r m t c f b <;> simp_all

theorem outside (m xs v sig) (h : m.next ∉ xs) :
    partners m xs v sig = original m sig (.partnership xs) := by
  have guard : (Many.distinct xs && decide (m.old ∈ xs ∧ 2 ≤ xs.length ∧ m.old ≠ m.next)) =
      complete m xs := by
    by_cases i : m.old ∈ xs
    · have d : m.old ≠ m.next := fun e => h (e ▸ i)
      simp [complete,h,i,d]
    · simp [complete,i]
  unfold partners original
  rw [guard]
  simp only [voters]
  cases complete m xs <;> simp
  cases v
  · apply Bool.eq_iff_iff.mpr
    simp [List.all_eq_true,others,List.mem_filter]
    exact ⟨fun f p i d => (f p i d).resolve_left (fun e => h (e ▸ i)),
           fun f p i d => .inr (f p i d)⟩
  · rfl

theorem external_eq (r m t c) (f : Facts) (b xs v) (h : m.next ∉ xs) :
    (evaluate (.partnership v) r m t c {f with group := .partnership xs} b).getD false =
    allowed r m t c {f with group := .partnership xs} b := by
  rw [← original_eq]
  simp only [evaluate,poll,outside m xs v f.approvals h]

theorem inactive (m xs a sig) (h : ¬ Active m a) :
    alternative m xs a sig = original m sig (.joint xs (some a.fixed)) := by
  have e : controls m a.fixed = false := by
    cases u : controls m a.fixed
    · rfl
    exact False.elim (h ((active_iff ..).mp u))
  simp only [alternative,original,voters,binding,e]
  cases complete m xs <;> by_cases i : m.debtor ∈ xs <;> simp [i,members]

theorem singleton (m xs a sig p) (h : a.people = [p]) :
    alternative m xs a sig = original m sig (.joint xs (some a.fixed)) := by
  by_cases live : Active m a
  · have e := (active_iff m a).mpr live
    simp only [alternative,original,voters,binding,e]
    simp [candidates,Alternative.fixed,h,members,Many.distinct]
    split <;> simp_all
    split <;> simp
  exact inactive m xs a sig live

theorem fixed_eq (r m t c) (f : Facts) (b xs a)
    (h : ¬ Active m a ∨ ∃ p, a.people = [p]) :
    (evaluate (.oneOf a) r m t c {f with group := .joint xs none} b).getD false =
    allowed r m t c {f with group := .joint xs (some a.fixed)} b := by
  have e : alternative m xs a f.approvals = original m f.approvals (.joint xs (some a.fixed)) := by
    rcases h with no | ⟨p,hp⟩
    · exact inactive m xs a _ no
    exact singleton m xs a _ p hp
  rw [← original_eq]
  simp only [evaluate,poll,e]

end Dogma.Cession.Votes.PartnerPact
