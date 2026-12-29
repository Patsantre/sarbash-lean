import Dogma.HelperBasisEarly


set_option autoImplicit false
namespace Dogma.Foreign.HelperBasis.Ahead
open Actor PersonalOffer

def purchase (f : File) : Option Purchase :=
  match f.exhibit with
  | some ⟨_,_,.fertilizer p⟩ => some p
  | _ => none

def record (v : Reading) (f : File) (s : Early.Scope) (q : Option Early.Setting)
    (p : Purchase) (c : Option Choice) : Timing × Report :=
  let t := clock f s q
  (t,⟨.excludesInStrictSense .forBuyer,mode v f t,c,received (asOffered f p) c⟩)

def prior (v : Reading) (f : File) (j : Journal) (s : Early.Scope) (q : Option Early.Setting) :=
  (purchase f).bind fun p =>
    if neighbourFile f p && available (plain f) j.cut j.replies
    then (single (visible f j)).map (record v f s q p) else none

def ProperTrial (v : Reading) (f : File) (j : Journal) (s : Early.Scope)
    (q : Option Early.Setting) (t : Timing) (z : Report) :=
  (∃ p, Neighbour f p) ∧ available (plain f) j.cut j.replies=true ∧
  t=clock f s q ∧ z.assessment=.excludesInStrictSense .forBuyer ∧
  z.mode=mode v f t ∧ Seen f j z.reply ∧ z.received=z.reply.map (fun a => a==.accept)

theorem seen (f p c) (h : Neighbour f p) :
    received (asOffered f p) c=c.map (fun a => a==.accept) := by
  have o := (remote_iff ..).mpr h.2.2.1
  have a := (same_iff ..).mpr h.2.2.2.1
  cases c <;> simp [asOffered,plain,received,taken,o,a]

theorem prior_iff (v f j s q t z) : prior v f j s q=some (t,z) ↔
    ProperTrial v f j s q t z := by
  simp only [prior,Option.bind_eq_some,ProperTrial,←seen_iff]
  constructor
  · rintro ⟨p,_,a⟩
    split at a
    · rename_i h
      obtain ⟨g,k⟩ := Bool.and_eq_true _ _ |>.mp h
      have n := (neighbour_iff ..).mp g
      obtain ⟨c,u,b⟩ := Option.map_eq_some'.mp a
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj b
      exact ⟨⟨p,n⟩,k,rfl,rfl,rfl,u,seen f p c n⟩
    · contradiction
  · rintro ⟨⟨p,a⟩,k,rfl,e,m,g,b⟩
    have doc := a.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨p,by simp [purchase,doc],?_⟩
    simp [neighbour_iff,a,k,g,record,seen f p _ a,←e,←m,←b]

def run (v : Reading) (f : File) (l : EndPoint) (j : Journal)
    (s : Early.Scope) (q : Option Early.Setting) :=
  if f.due.through f.frame.proposal.time then (evaluate v f l j).map (Prod.mk Timing.due)
  else prior v f j s q

theorem mature (v f l j s q) (d : (File.due f).through f.frame.proposal.time=true) :
    run v f l j s q=(evaluate v f l j).map (Prod.mk Timing.due) := by simp [run,d]

theorem run_iff (v f l j s q t z) :
    run v f l j s q=some (t,z) ↔
    (t=.due ∧ Account v f l j z) ∨ ProperTrial v f j s q t z := by
  by_cases h : f.due.through f.frame.proposal.time=true
  · have no : ¬ProperTrial v f j s q t z := by
      rintro ⟨⟨p,k⟩,_⟩
      have a := k.2.2.2.2.2.2.2.2.1
      simp only [Moment.before_iff,Moment.through_iff] at a h
      omega
    cases e : evaluate v f l j <;> simp [run,h,no,←evaluate_iff,e,eq_comm]
  · have no : ¬Account v f l j z := fun a => h a.1.2.2.2.2.2.2.2.2.1
    simp [run,h,no,prior_iff]

theorem required (v f l j s q t z) (h : run v f l j s q=some (t,z)) (a : t≠.due) :
    z.mode=.required ↔ f.personal=[] ∧ v=.examples ∧ Permitted f s q := by
  obtain h|h := (run_iff ..).mp h
  · exact (a h.1).elim
  obtain ⟨_,_,rfl,_,m,_⟩ := h
  rw [m,duty]

end Dogma.Foreign.HelperBasis.Ahead
