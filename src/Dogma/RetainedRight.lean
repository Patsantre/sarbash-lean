import Dogma.RetainedRightHistory




set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight
open Obligations.Security

abbrev Cover := Obligations.Security.Backing
abbrev Input := AssetReturn.Request

structure Report where
  subject : Object
  taken : Nat
  back : Nat
  debt : Debt
  applies : Bool
  cover : Cover


def Report.rights (x : Report) : Rights := paths (x.debt.basis == .contract) x.debt.balance

def row (r : Input) (z : Bool × Debt × Cover) : Report :=
  ⟨r.lane.terms.object,received r.lane r.cut,paid r.lane r.cut,z.2.1,z.1,z.2.2⟩

def line (v : Reading) (r : Input) :=
  ((AssetReturn.read v r).getD []).map (row r)



def evaluate (v : Reading) (f : File) : List (Report × Report) :=
  if aligned f then
    (line v (request f f.first)).bind fun a =>
      (line v (request f f.second)).map fun b => (a,b)
  else []

def Counted (r : Input) (x : Report) :=
  x.subject = r.lane.terms.object ∧
  Received (issue r.lane.terms) r.cut r.lane.deliveries x.taken ∧
  Received r.lane.terms r.cut r.lane.deliveries x.back

theorem counted_iff (r x) : Counted r x ↔
    x.subject = r.lane.terms.object ∧ received r.lane r.cut = x.taken ∧
    paid r.lane r.cut = x.back := by
  simp only [Counted,received,paid,received_iff]

theorem line_seen (v r x) : x ∈ line v r ↔
    Counted r x ∧ AssetReturn.Observed v r x.applies x.debt x.cover := by
  rw [counted_iff]
  cases x with
  | mk o t n p b z =>
    unfold line AssetReturn.Observed
    cases AssetReturn.read v r with
    | none => simp
    | some xs =>
      simp only [Option.getD,List.mem_map,Option.some.injEq,row,Report.mk.injEq]
      constructor
      · rintro ⟨⟨b,p,z⟩,h,rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨⟨rfl,rfl,rfl⟩,_,rfl,h⟩
      · rintro ⟨⟨rfl,rfl,rfl⟩,_,rfl,h⟩
        exact ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl⟩



def Protection (v : Reading) (r : Input) (x : Report) :=
  let i := adjust v x.debt r.note.conditions
  (∀ k n, x.cover = .accessory k n ↔
    x.applies = true ∧ Current i x.debt ∧ i.method ≠ .independentGuarantee ∧
    k = x.debt.basis ∧ 0 < n ∧ Amount i x.debt n) ∧
  (x.cover = .independentTerms ↔
    x.applies = true ∧ Current i x.debt ∧ i.method = .independentGuarantee)

theorem protection_iff (v r x) :
    AssetReturn.held v r x.debt x.applies = x.cover ↔ Protection v r x := by
  let z := AssetReturn.held v r x.debt x.applies
  have h : Protection v r x ↔
      (∀ k n, x.cover = .accessory k n ↔ z = .accessory k n) ∧
      (x.cover = .independentTerms ↔ z = .independentTerms) := by
    unfold Protection
    dsimp only [z,AssetReturn.held]
    cases x.applies <;> simp [accessory,Dogma.Backing.independent]
  rw [h]
  change z = x.cover ↔ _
  constructor
  · intro g
    rw [g]
    simp
  · rintro ⟨a,i⟩
    cases e : x.cover with
    | accessory k n => exact (a k n).mp e
    | independentTerms => exact i.mp e
    | absent =>
      cases j : z with
      | absent => rfl
      | accessory k n => have h := (a k n).mpr j; rw [e] at h; contradiction
      | independentTerms => have h := i.mpr j; rw [e] at h; contradiction

def Law (v : Reading) (r : Input) (x : Report) :=
  Counted r x ∧ r.note.named = r.lane.terms ∧ AssetReturn.Claim r x.debt ∧
    AssetReturn.Fits r x.applies ∧ Protection v r x

theorem line_iff (v r x) : x ∈ line v r ↔ Law v r x := by
  rw [line_seen,AssetReturn.read_iff,protection_iff]
  rfl


theorem evaluate_iff (v f a b) :
    (a,b) ∈ evaluate v f ↔ Frame f ∧
      Law v (request f f.first) a ∧ Law v (request f f.second) b := by
  unfold evaluate
  rw [←aligned_iff,←line_iff,←line_iff]
  cases aligned f <;> simp [Joint.collect,List.mem_map]

def Ready (r : Input) :=
  r.note.named = r.lane.terms ∧ AssetReturn.Valid r.lane r.cut ∧ r.inKind = some true

theorem hasLine_iff (v r) : (∃ x, x ∈ line v r) ↔ Ready r := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨_,name,cl,_⟩ := (line_iff ..).mp h
    exact ⟨name,cl.1,cl.2.1⟩
  · rintro ⟨name,ok,kind⟩
    let p := AssetReturn.origin r (received r.lane r.cut - paid r.lane r.cut)
    have cl : AssetReturn.Claim r p := (AssetReturn.duty_iff ..).mp (by
      simp [AssetReturn.duty,(AssetReturn.ledger_iff ..).mpr ok,kind,p])
    have opt : ∃ b, AssetReturn.Fits r b := by
      simp only [←AssetReturn.variants_iff]
      rcases AssetReturn.distinct r with h|h|h <;> simp [h]
    obtain ⟨b,fit⟩ := opt
    refine ⟨row r (b,p,AssetReturn.held v r p b),(line_iff ..).mpr
      ⟨(counted_iff ..).mpr ⟨rfl,rfl,rfl⟩,name,cl,fit,(protection_iff ..).mp rfl⟩⟩



theorem usable_iff (v f) : (∃ a b, (a,b) ∈ evaluate v f) ↔
    Frame f ∧ Ready (request f f.first) ∧ Ready (request f f.second) := by
  rw [←hasLine_iff v,←hasLine_iff v]
  simp only [evaluate_iff,line_iff]
  exact ⟨fun ⟨a,b,g,h,j⟩ => ⟨g,⟨a,h⟩,b,j⟩,fun ⟨g,⟨a,h⟩,b,j⟩ => ⟨a,b,g,h,j⟩⟩


theorem accounts {v r x} (h : Law v r x) :
    x.rights = ⟨0,x.taken - x.back⟩ ∧ x.debt.basis = .restitution ∧
    x.debt.balance + x.back = x.taken ∧ x.back ≤ x.taken ∧
    (∀ n, x.cover ≠ .accessory .contract n) := by
  obtain ⟨_,t,d⟩ := (counted_iff ..).mp h.1
  obtain ⟨_,_,_,_,_,basis,eq,_⟩ := h.2.2.1
  rw [t,d] at eq
  refine ⟨?_,basis,eq,by omega,?_⟩
  · have bal : x.debt.balance = x.taken - x.back := by omega
    simp [Report.rights,paths,basis,bal]
  · intro n g
    have k := ((h.2.2.2.2.1 .contract n).mp g).2.2.2.1
    rw [basis] at k
    contradiction



def Secured (v : Reading) (r : Input) (x : Report) (k : Basis) (n : Nat) :=
    Counted r x ∧ r.note.named = r.lane.terms ∧ AssetReturn.Claim r x.debt ∧
    x.cover = .accessory k n ∧ k = .restitution ∧
    x.rights = ⟨0,x.taken - x.back⟩ ∧ x.applies = true ∧
    (r.property = none ∨ r.property = some true) ∧
    (r.related = none ∨ r.related = some true) ∧
    Current (adjust v x.debt r.note.conditions) x.debt ∧
    (adjust v x.debt r.note.conditions).method ≠ .independentGuarantee ∧
    0 < n ∧ Amount (adjust v x.debt r.note.conditions) x.debt n

theorem secured_iff (v r x k n) :
    x ∈ line v r ∧ x.cover = .accessory k n ↔ Secured v r x k n := by
  constructor
  · rintro ⟨h,c⟩
    have u := (line_iff ..).mp h
    have a := accounts u
    obtain ⟨yes,cur,dep,basis,pos,limit⟩ := (u.2.2.2.2.1 k n).mp c
    have fits := u.2.2.2.1
    rw [yes,AssetReturn.yes] at fits
    exact ⟨u.1,u.2.1,u.2.2.1,c,basis.trans a.2.1,a.1,yes,fits.1,fits.2,cur,dep,pos,limit⟩
  · rintro ⟨ct,name,cl,c,rfl,_,yes,p,q,cur,dep,pos,amt⟩
    refine ⟨(line_seen ..).mpr ⟨ct,?_⟩,c⟩
    rw [c,AssetReturn.covered]
    exact ⟨name,cl,yes,p,q,cur,dep,pos,amt⟩

theorem securedPair_iff (v f a b k n) :
    (a,b) ∈ evaluate v f ∧ a.cover = .accessory k n ↔
    Frame f ∧ Secured v (request f f.first) a k n ∧ Law v (request f f.second) b := by
  rw [evaluate_iff,←secured_iff,line_iff]
  exact ⟨fun ⟨⟨g,u,w⟩,c⟩ => ⟨g,⟨u,c⟩,w⟩, fun ⟨g,⟨u,c⟩,w⟩ => ⟨⟨g,u,w⟩,c⟩⟩

theorem onlyReturn {v r x} (h : Law v r x) {k n} (c : x.cover = .accessory k n) :
    k = .restitution ∧ x.rights.contractual = 0 ∧
    x.rights.restitute = x.debt.balance ∧ 0 < n ∧ n + x.back ≤ x.taken ∧
    (∀ cap, r.note.conditions.principalLimit = some cap → n ≤ cap) ∧
    v ≠ .strict := by
  have a := accounts h
  obtain ⟨_,cur,dep,basis,pos,le,cap,_⟩ := (h.2.2.2.2.1 k n).mp c
  have rest := a.2.1
  refine ⟨basis.trans rest,?_,?_,pos,by omega,?_,?_⟩
  · rw [a.1]
  · rw [a.1]
    simp only
    omega
  · cases v <;> simpa [adjust,rest] using cap
  · intro g
    have eff := cur.1
    simp [adjust,g,rest] at eff dep
    exact dep eff.2



theorem actualReceipt {v f s x k n} (g : Frame f) (h : Law v (request f s) x)
    (c : x.cover = .accessory k n) :
    ∃ e, Signed f.rows e ∧ e.time.through f.cut = true ∧
      Qualifies (issue s.link.main) e ∧ e.what.object = x.subject := by
  obtain ⟨obj,eq,_⟩ := (counted_iff ..).mp h.1
  obtain ⟨_,_,_,pos,lim,_⟩ := onlyReturn h c
  have ht : 0 < received (request f s).lane f.cut := by
    change 0 < received (request f s).lane (request f s).cut
    rw [eq]
    omega
  obtain ⟨e,m,t,u⟩ := (occurs ..).mp ht
  exact ⟨e,(posted_iff g.2.2.1 _).mp m,t,u,u.2.2.1.2.2.2.1.symm.trans obj.symm⟩



theorem priorBinding {r x k n} (h : Law .relative r x) (c : x.cover = .accessory k n) :
    r.note.named = r.lane.terms ∧
    r.note.conditions.recognizes r.lane.terms.key .contract = true := by
  obtain ⟨_,cur,_,_,_⟩ := (h.2.2.2.2.1 k n).mp c
  have id := h.2.2.1.2.2.1
  have basis := (accounts h).2.1
  obtain ⟨eff,key,flag⟩ := cur
  simp [adjust,basis] at eff key
  simp only [adjust,basis] at flag
  have pen (hp : r.note.conditions.method = .penalty) : r.note.conditions.penaltyAgreedForContract = true := by
    simpa [hp] using (flag (by simp [hp])).2 trivial
  refine ⟨h.2.1,?_⟩
  by_cases p : r.note.conditions.method = .penalty
  · simp [Instrument.recognizes,eff,key,id,p,pen p]
  · simp [Instrument.recognizes,eff,key,id,p]

theorem noContract {v f a b} (h : (a,b) ∈ evaluate v f) :
    a.rights.contractual = 0 ∧ b.rights.contractual = 0 ∧
    (∀ n, a.cover ≠ .accessory .contract n) ∧ (∀ n, b.cover ≠ .accessory .contract n) := by
  obtain ⟨_,ha,hb⟩ := (evaluate_iff ..).mp h
  have u := accounts ha
  have w := accounts hb
  rw [u.1,w.1]
  exact ⟨rfl,rfl,u.2.2.2.2,w.2.2.2.2⟩

theorem priorTotals {v r x} (h : Law v r x) (asset : Asset r.lane.terms.object) :
    result r.lane r.cut false = some x.rights := by
  have cl := h.2.2.1
  have good := ((reclaimed r.lane r.cut 0 r.deadline x.debt).mp
    ((AssetReturn.prior r cl.2.1 asset 0) ▸ (AssetReturn.duty_iff ..).mpr cl)).1
  obtain ⟨_,a,b⟩ := (counted_iff ..).mp h.1
  simp [result,paths,(good_iff ..).mpr good,a,b,(accounts h).1]



theorem priorCover (v : Reading) (r : Input) (m : Nat) (z : Cover)
    (kind : r.inKind = some true) (asset : Asset r.lane.terms.object)
    (prop : r.property = some true) (rel : r.related = some true) :
    (∃ x ∈ line v r, x.applies = true ∧ x.cover = z) ↔
    collateral v r.lane r.note r.cut false m r.deadline r.lane.terms = some z := by
  rw [←AssetReturn.keepsOld r v m z kind asset prop rel]
  constructor
  · rintro ⟨x,h,a,b⟩
    rw [←a,←b]
    exact ⟨_,((line_seen ..).mp h).2⟩
  · rintro ⟨p,h⟩
    refine ⟨row r (true,p,z),(line_seen ..).mpr ⟨(counted_iff ..).mpr ?_,h⟩,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl⟩

end Dogma.Backing.Return.RetainedRight
