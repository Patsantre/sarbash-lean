import Dogma.TheftReason
set_option autoImplicit false

namespace Dogma.Impediment.Delay.Theft.Reason
open Redress.Delay




def substantiated (x : Case) : Papers :=
  let yes : Redress.Fault.Finding := ⟨x.price.shown,.yes⟩
  let cause := fun b => Redress.Fault.Finding.mk x.price.shown (Evidence.ofOption (some b))
  ⟨x.failure.breach,x.theft,x.price.damage,yes,yes,cause x.price.damage.linked,
    cause x.theftCaused,⟨x.price.shown,.no⟩⟩

def fixed (x : Case) (a : Bool) : Choice :=
  ⟨a,true,x.price.damage.linked,x.theftCaused,false⟩
def row (r u x a) := decideOne r u .without x (fixed x a)

theorem rows (r u v m x) (f : frame x = true) :
    answers r u v m x (substantiated x) = (initialAnswer x).options.map (row r u x) := by
  obtain ⟨e,s,t,_⟩ := timeOrder x f
  have k : x.theft.when.through x.price.shown = true := by
    simp only [Moment.through_iff] at e s ⊢
    omega
  simp only [answers,choices,accepts,substantiated,seen,Redress.Fault.visible,
    f,k,t,s,support,beq_self_eq_true,Bool.and_true,if_true]
  unfold row
  simp only [fixed]
  cases x.price.damage.linked <;> cases x.theftCaused <;> cases initialAnswer x <;>
    cases m <;> cases v <;> rfl

theorem riskAtCut (x u) : shifts x u (initialAnswer x == .yes) = exposed x u := by
  cases h : span x.calendar x.theft with
  | false => simp [shifts,exposed,shiftsHere,h]
  | true =>
    have a : start x = true := initial _ _ h
    simp [shifts,exposed,shiftsHere,h,initialAnswer,a]

def project (z : Result) : Decision :=
  ⟨z.delay.isSome,z.delay.any (fun i => Redress.Fault.liable i == .yes),z.storage,
    z.risk,z.fate,z.forDelay.isSome,z.forTheft.isSome,z.forDelay <|> z.forTheft,z.total⟩

theorem projection (r u x z) (h : hear r u x = some z) :
    project z = row r u x (initialAnswer x == .yes) := by
  obtain ⟨ok,f,d,s,k,b,c,t⟩ := (invoice ..).mp h
  have fr := ((admission ..).mp ok).1
  have yes : z.delay.any (fun i => Redress.Fault.liable i == .yes) =
      (initialAnswer x == .yes) := by
    rw [d]
    cases a : start x <;> simp [initialAnswer,a,statusAt,Option.any]
  have started : z.delay.isSome = start x := by rw [d]; cases start x <;> rfl
  simp only [project,started,yes,s,k,f,t,b,c,delay _ fr,accident _ _ fr,row,decideOne,
    fixed,riskAtCut,diligent _ fr,Bool.and_assoc,Bool.and_self,Bool.and_true,Bool.and_false,Bool.not_false]
  cases (initialAnswer x == .yes && x.price.damage.linked) <;>
    cases (exposed x u && x.theftCaused) <;> rfl

theorem singleton (r u v m x z) (h : hear r u x = some z) :
    answers r u v m x (substantiated x) = [project z] := by
  obtain ⟨f,k⟩ := (admission ..).mp ((invoice ..).mp h).1
  rw [rows _ _ _ _ _ f,projection _ _ _ _ h]
  cases a : initialAnswer x <;> simp [a,known] at k <;> rfl


theorem hear_iff (r u v m x z) :
    (hear r u x).map project = some z ↔
    known (initialAnswer x) = true ∧ z ∈ answers r u v m x (substantiated x) := by
  cases h : hear r u x with
  | some y =>
    have k := ((admission ..).mp ((invoice ..).mp h).1).2
    simp [singleton _ _ v m _ _ h,k,eq_comm]
  | none =>
    simp
    intro k g
    obtain ⟨_,w,_⟩ := (answers_iff ..).mp g
    have ok := (heard r u x).mpr ⟨((accepts_iff ..).mp w.1).1,k⟩
    simp [h] at ok

theorem certainAccident (r u v m x) (f : frame x = true)
    (ok : initialAnswer x ≠ .conflict) :
    question r u v m x (substantiated x) Decision.byTheft = .yes ↔
      accidentClaim x u = some (bill x) := by
  rw [question,rows _ _ _ _ _ f,accident _ _ f,← riskAtCut]
  cases a : initialAnswer x <;> simp [a] at ok <;>
    cases u <;> cases k : exposed x .late <;> cases b : x.theftCaused <;>
    simp [Evidence.conclude,Evidence.options,Evidence.allows,List.filter,
      row,decideOne,fixed,shifts,k,b,awardIf] <;> decide

structure Summary where
  responsible : Evidence
  risk : Evidence
  byDelay : Evidence
  byTheft : Evidence
  payable : Evidence
  deriving DecidableEq, Repr

def summary (zs : List Decision) : Summary :=
  ⟨Evidence.conclude zs Decision.responsible, Evidence.conclude zs Decision.risk,
   Evidence.conclude zs Decision.byDelay, Evidence.conclude zs Decision.byTheft,
   Evidence.conclude zs (fun z => z.duty.isSome)⟩

def contingent (b : Bool) : Evidence := if b then .unknown else .no



theorem pendingSplit (r v m x) (f : frame x = true) (o : During x)
    (h : initialAnswer x = .unknown) :
    let d := x.price.damage.linked
    let t := x.theftCaused
    summary (answers r .late v m x (substantiated x)) =
      ⟨.unknown,.yes,contingent d,if t then .yes else .no,if t then .yes else contingent d⟩ ∧
    summary (answers r .liable v m x (substantiated x)) =
      ⟨.unknown,.unknown,contingent d,contingent t,contingent (d || t)⟩ := by
  have k : exposed x .late = true := by
    simpa [shifts] using (shifts_iff x .late true).mpr ⟨o,Or.inl rfl⟩
  intro d t
  dsimp only [d,t]
  rw [rows _ _ _ _ _ f,rows _ _ _ _ _ f,h]
  have opts : Evidence.unknown.options = [false,true] := rfl
  simp only [opts,List.map_cons,List.map_nil,row,decideOne,fixed,shifts,k]
  cases x.price.damage.linked <;> cases x.theftCaused <;> exact ⟨rfl,rfl⟩

theorem sameEvent (r u x a) (g : File) (b : g.breach = x.failure.breach) :
    row r u {x with failure := g} a = row r u x a := by
  simp [row,decideOne,shifts,exposed,shiftsHere,awardIf,bill,start,b,fixed]




theorem completions (r u v m x z) (f : frame x = true)
    (a : start x = true) (h : statusAt x.failure x.atCut = .unknown)
    (both : ∀ i : Bool, ∃ g : File, g.breach = x.failure.breach ∧
      statusAt g x.atCut = (if i then Evidence.yes else .no)) :
    z ∈ answers r u v m x (substantiated x) ↔
      ∃ g : File, g.breach = x.failure.breach ∧
        (hear r u {x with failure := g}).map project = some z := by
  have init : ∀ g, initialAnswer {x with failure := g} = statusAt g x.atCut := by
    intro g
    have s : start {x with failure := g} = true := a
    simp [initialAnswer,s]
  rw [rows _ _ _ _ _ f,List.mem_map]
  constructor
  · rintro ⟨i,_,rfl⟩
    obtain ⟨g,b,p⟩ := both i
    have fr : frame {x with failure := g} = true := by
      simpa [frame,recordOK,addressed,b] using f
    refine ⟨g,b,(hear_iff _ _ v m _ _).mpr ?_⟩
    rw [rows _ _ _ _ _ fr,List.mem_map,init,p]
    exact ⟨by cases i <;> rfl,i,by cases i <;> decide,sameEvent _ _ _ _ _ b⟩
  · rintro ⟨g,b,e⟩
    cases l : hear r u {x with failure := g} with
    | none => simp [l] at e
    | some y =>
      rw [l] at e
      change some (project y) = some z at e
      have j := Option.some.inj e
      rw [projection _ _ _ _ l,sameEvent _ _ _ _ _ b] at j
      exact ⟨_,by rw [Evidence.option_iff,initialAnswer,if_pos a,h]; rfl,j⟩




def Payable (u : Onset) (v : Defence) (x : Case) (p : Papers) (a : Bool) : Prop :=
  ((a = true ∧ x.price.damage.linked = true ∧ Proven x p.fromDelay) ∨
   (shifts x u a = true ∧ x.theftCaused = true ∧ Proven x p.fromTheft)) ∧
  Proven x p.presence ∧ (v = .without ∨ ¬Proven x p.sameIfTimely)

theorem fullAmount (r u v x p z) (h : z ∈ answers r u v .established x p) :
    z.total = x.price.damage.units ↔ Payable u v x p z.responsible := by
  obtain ⟨w,_,_,s,_,k,_⟩ := (answers_iff ..).mp h
  obtain ⟨a,b⟩ := proofOfCauses _ _ _ _ _ _ h
  rw [(oneLoss _ _ _ _ _ _ _ h).2.1,a,b,k,Payable,s,shifts_iff]
  simp only [or_and_right,and_assoc]



theorem refineAnswer (r u v m x p) (live : ∃ z, z ∈ answers r u v m x p) (a : Bool) :
    (initialAnswer x).allows a = true ↔
      ∃ z ∈ answers r u v m x p, z.responsible = a := by
  constructor
  · intro h
    obtain ⟨z,g⟩ := live
    obtain ⟨w,c,_⟩ := (answers_iff ..).mp g
    have e : Compatible m x p {w with responsible := a} := ⟨c.1,h,c.2.2⟩
    exact ⟨_,List.mem_map.mpr ⟨_,(choices_iff ..).mpr e,rfl⟩,rfl⟩
  · rintro ⟨z,g,rfl⟩
    obtain ⟨_,c,_,s,_⟩ := (answers_iff ..).mp g
    rw [s]
    exact c.2.1

def full (r u v x p) :=
  question r u v .established x p (fun z => z.total == x.price.damage.units)

theorem possiblePayment (r u v x p) :
    (full r u v x p).allows true = true ↔
    (∃ z, z ∈ answers r u v .established x p) ∧
    ∃ a, (initialAnswer x).allows a = true ∧ Payable u v x p a := by
  rw [full,question,Evidence.conclude_iff]
  constructor
  · rintro ⟨z,h,e⟩
    exact ⟨⟨z,h⟩,z.responsible,(refineAnswer _ _ _ _ _ _ ⟨z,h⟩ _).mpr ⟨z,h,rfl⟩,
      (fullAmount _ _ _ _ _ _ h).mp (eq_of_beq e)⟩
  · rintro ⟨live,a,h,e⟩
    obtain ⟨z,b,rfl⟩ := (refineAnswer _ _ _ _ _ _ live a).mp h
    exact ⟨z,b,(beq_iff_eq ..).mpr ((fullAmount _ _ _ _ _ _ b).mpr e)⟩



theorem certainPayment (r u v x p) :
    full r u v x p = .yes ↔
    (∃ z, z ∈ answers r u v .established x p) ∧
    ((lateClaim x = some (bill x) ∧ Proven x p.fromDelay) ∨
     (accidentClaim x u = some (bill x) ∧ Proven x p.fromTheft)) ∧
    Proven x p.presence ∧ (v = .without ∨ ¬Proven x p.sameIfTimely) := by
  rw [full,question,Evidence.certain_iff]
  apply and_congr_right
  intro live
  obtain ⟨z,k⟩ := live
  obtain ⟨_,c,_,s,_⟩ := (answers_iff ..).mp k
  have f := ((accepts_iff ..).mp c.1).1
  have allowed : (initialAnswer x).allows z.responsible = true := by rw [s]; exact c.2.1
  have eq : ∀ b, awardIf x b = some (bill x) ↔ b = true := by intro b; cases b <;> simp [awardIf]
  rw [delay _ f,accident _ _ f,eq,eq,Bool.and_eq_true,Bool.and_eq_true,← riskAtCut]
  simp only [and_assoc]
  change _ ↔ Payable u v x p (initialAnswer x == .yes)
  constructor
  · intro all
    have low : (initialAnswer x).allows (initialAnswer x == .yes) = true := by
      cases a : initialAnswer x <;> simp [a,Evidence.allows] at allowed <;> rfl
    obtain ⟨y,g,e⟩ := (refineAnswer _ _ _ _ _ _ ⟨z,k⟩ _).mp low
    rw [← e]
    exact (fullAmount _ _ _ _ _ _ g).mp (eq_of_beq (all y g))
  · rintro ⟨path,net⟩ y g
    have up : (initialAnswer x == .yes) = true → y.responsible = true := by
      intro h
      have l := (refineAnswer _ _ _ _ _ _ ⟨z,k⟩ _).mpr ⟨y,g,rfl⟩
      rw [eq_of_beq h] at l
      exact l
    apply (beq_iff_eq ..).mpr
    apply (fullAmount _ _ _ _ _ _ g).mpr
    refine ⟨?_,net⟩
    rcases path with ⟨a,t⟩ | ⟨a,t⟩
    · exact Or.inl ⟨up a,t⟩
    · obtain ⟨d,b⟩ := (shifts_iff ..).mp a
      exact Or.inr ⟨(shifts_iff ..).mpr ⟨d,b.imp_right up⟩,t⟩

end Dogma.Impediment.Delay.Theft.Reason
