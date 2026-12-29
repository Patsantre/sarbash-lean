import Dogma.InsuranceBatch
set_option autoImplicit false

namespace Dogma.Cession.Policy.Insurance.Batch
open Liability



structure Source where
  file : Insurance.File
  coverage : Evidence

def supports (d : Insurance.File) (f : Claim) (r : Result) (s : Source) :=
  s.file.subject == d.subject && tied s.file f && s.file.cert.insurance == .yes &&
  s.coverage.allows r.covered && s.file.proof.responsible.allows r.responsible

def Common (d : Insurance.File) (f : Claim) (r : Result) (s : Source) :=
  s.file.subject=d.subject ∧ Tied s.file f ∧ s.file.cert.insurance=.yes ∧
  s.coverage.allows r.covered=true ∧ s.file.proof.responsible.allows r.responsible=true

def joint (d : Insurance.File) (f : Claim) (feed : List Tranche) (ss : List Source)
    (u t : Moment) :=
  (answers d f feed u t).filter fun r => ss.all (supports d f r)

theorem joint_iff (d f feed ss u t r) :
    r∈joint d f feed ss u t ↔ Allowed d f feed u t r ∧ ∀ s∈ss, Common d f r s := by
  simp only [joint,List.mem_filter,answers_iff,List.all_eq_true,supports,Common,
    Bool.and_eq_true,beq_iff_eq,tied_iff,and_assoc]

theorem sameSources (d f feed u t ss ws) (h : ∀ s, s∈ss ↔ s∈ws) (r) :
    r∈joint d f feed ss u t ↔ r∈joint d f feed ws u t := by
  simp only [joint_iff,h]

theorem common_iff (d f feed ss u t) :
    (∃ r, r∈joint d f feed ss u t) ↔
      u.through t=true ∧ Fit d f (seen feed u) u ∧
      ∃ a b, f.applicable.allows a=true ∧ d.proof.responsible.allows b=true ∧
        ∀ s∈ss, s.file.subject=d.subject ∧ Tied s.file f ∧ s.file.cert.insurance=.yes ∧
          s.coverage.allows a=true ∧ s.file.proof.responsible.allows b=true := by
  constructor
  · rintro ⟨r,h⟩
    obtain ⟨k,w⟩ := (joint_iff ..).mp h
    obtain ⟨i,j,a,b,_⟩ := (member ..).mp ((answers_iff ..).mpr k)
    exact ⟨i,j,r.covered,r.responsible,a,b,w⟩
  · rintro ⟨i,j,a,b,x,y,w⟩
    exact ⟨assess f _ _ a b,(joint_iff ..).mpr
      ⟨(answers_iff ..).mp ((member ..).mpr ⟨i,j,x,y,rfl⟩),w⟩⟩



structure History where
  file : Insurance.File
  claim : Claim
  feed : List Tranche
  sources : List Source

def casesOf (hs : List History) (u t : Moment) :=
  hs.bind fun h => joint h.file h.claim h.feed h.sources u t

def SupportsCase (h : History) (u t : Moment) (r : Result) :=
  Allowed h.file h.claim h.feed u t r ∧ ∀ s∈h.sources, Common h.file h.claim r s

theorem cases_iff (hs u t r) :
    r∈casesOf hs u t ↔ ∃ h∈hs, SupportsCase h u t r := by
  simp only [casesOf,Dogma.Joint.collect,joint_iff,SupportsCase]

theorem unanimous_iff (hs u t ask) :
    Evidence.conclude (casesOf hs u t) ask=.yes ↔
      (∃ h∈hs, ∃ r, SupportsCase h u t r) ∧
      ∀ h∈hs, ∀ r, SupportsCase h u t r → ask r=true := by
  rw [Evidence.certain_iff]
  constructor
  · rintro ⟨⟨r,m⟩,all⟩
    obtain ⟨h,w,k⟩ := (cases_iff ..).mp m
    exact ⟨⟨h,w,r,k⟩,fun a i b j => all b ((cases_iff ..).mpr ⟨a,i,j⟩)⟩
  · rintro ⟨⟨h,w,r,k⟩,all⟩
    refine ⟨⟨r,(cases_iff ..).mpr ⟨h,w,k⟩⟩,?_⟩
    intro b m
    obtain ⟨a,i,j⟩ := (cases_iff ..).mp m
    exact all a i b j



theorem singleAnswer_iff (hs u t r) :
    Evidence.conclude (casesOf hs u t) (fun q => q == r)=.yes ↔
    (∃ h∈hs, SupportsCase h u t r) ∧
    ∀ h∈hs, ∀ q, SupportsCase h u t q → q=r := by
  rw [unanimous_iff]
  simp only [beq_iff_eq]
  constructor
  · rintro ⟨⟨h,m,q,v⟩,k⟩
    exact ⟨⟨h,m,(k h m q v) ▸ v⟩,k⟩
  · rintro ⟨⟨h,m,v⟩,k⟩
    exact ⟨⟨h,m,r,v⟩,k⟩

open Dogma.One.Injury.Title



def fromDamage (i : Dossier) (s : Certificate) (u t : Moment) :=
  match (Damage.report i s u).answer with
  | .allocation b _ => answers (Damage.documents i s) (exposure i b) i.disbursements u t
  | _ => []

theorem fromDamage_iff (i s u t r) :
    r∈fromDamage i s u t ↔ ∃ b, Priced i u b ∧ i.interest.legal=.ordinary ∧
      Allowed (Damage.documents i s) (exposure i b) i.disbursements u t r := by
  constructor
  · unfold fromDamage
    split
    · next b _ h =>
      obtain ⟨v,a,_⟩ := (Damage.joined ..).mp h
      exact fun k => ⟨b,v,a,(answers_iff ..).mp k⟩
    · simp
  · rintro ⟨b,v,a,w⟩
    have h := (Damage.joined i s u b _).mpr ⟨v,a,rfl⟩
    unfold fromDamage
    rw [h]
    exact (answers_iff ..).mpr w






def compatible (f : Claim) (xs : List Tranche) (e : Item Delivery) (u : Moment) :=
  f.right.b.direct e && f.incident.through e.time && e.time.through u &&
  decide (e.uid ∉ codes xs) &&
  decide (e.what.units + given (seen xs e.time) ≤ f.right.b.units)

def Direct (f : Claim) (xs : List Tranche) (e : Item Delivery) (u : Moment) :=
  Qualifies f.right.b e ∧ f.incident.through e.time=true ∧ e.time.through u=true ∧
  e.uid ∉ codes xs ∧ e.what.units + given (seen xs e.time) ≤ f.right.b.units

theorem compatible_iff (f xs e u) : compatible f xs e u=true ↔ Direct f xs e u := by
  simp [compatible,Direct,direct_iff,List.all_eq_true,and_assoc]

def adjust (f : Claim) (e : Item Delivery) (r : Result) :=
  assess {f with right:=reduced f (f.right.b.units-e.what.units)}
    r.received r.proved r.covered r.responsible

def withDirect (d : Insurance.File) (f : Claim) (feed : List Tranche) (e : Item Delivery)
    (u t : Moment) :=
  if compatible f (seen feed u) e u then (answers d f feed u t).map (adjust f e) else []



def Net (f : Claim) (e : Item Delivery) (r s : Result) :=
  let n := f.right.b.units-e.what.units
  let ok := r.covered && r.responsible
  s.covered=r.covered ∧ s.responsible=r.responsible ∧
  s.received=r.received ∧ s.proved=r.proved ∧
  Balances n (if ok then r.received else 0) s.actual ∧
  Balances n (if ok then r.proved else 0) s.supported ∧
  s.original=reduced f s.actual.openAmount ∧ s.insurer=acquire f s.actual.credited

theorem adjust_iff (f e r s) : adjust f e r=s ↔ Net f e r s := by
  unfold Net
  dsimp only
  rw [←settle_iff,←settle_iff]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · cases s
    dsimp only
    rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    rfl

theorem direct_iff (d f feed e u t s) :
    s∈withDirect d f feed e u t ↔ Direct f (seen feed u) e u ∧
      ∃ r, Allowed d f feed u t r ∧ Net f e r s := by
  simp only [withDirect,←compatible_iff,←answers_iff,←adjust_iff]
  split <;> simp_all

theorem directBalance {d f feed e u t s} (h : s∈withDirect d f feed e u t) :
    Dogma.Received f.right.b u [e] e.what.units ∧ ¬Qualifies f.duty e ∧
    e.what.units + s.insurer.b.units + s.original.b.units = f.right.b.units ∧
    (s.covered=true → s.responsible=true →
      s.insurer.b.units=min (f.right.b.units-e.what.units) (given (seen feed u))) := by
  obtain ⟨⟨a,_,c,_,b⟩,r,w,q⟩ := (direct_iff ..).mp h
  obtain ⟨_,v,_,_,z⟩ := (member ..).mp ((answers_iff ..).mpr w)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ne,_⟩ := v.1.1.2.1
  have pay : Dogma.Received f.right.b u [e] e.what.units := by
    simpa using Dogma.Received.includeEvent .start c a
  refine ⟨pay,fun j => ne (j.2.1.symm.trans a.2.1),?_⟩
  rw [←(adjust_iff ..).mpr q,←z]
  cases r.covered <;> cases r.responsible <;>
    simp [adjust,assess,reduced,acquire,settle] <;> omega



theorem simultaneous_iff {f xs e u}
    (same : ∀ x∈xs, e.time=x.receipt.time)
    (pay : Qualifies f.right.b e) (start : f.incident.through e.time=true)
    (atCut : e.time.through u=true) (fresh : e.uid ∉ codes xs) :
    compatible f xs e u=true ↔ e.what.units + given xs ≤ f.right.b.units := by
  rw [compatible_iff]
  have eq := atOnce (xs:=xs) (date:=e.time) (fun x m => (same x m).symm) e.time
  rw [if_pos (by simp [Moment.through_iff])] at eq
  unfold Direct
  rw [eq]
  exact ⟨fun h => h.2.2.2.2,fun h => ⟨pay,start,atCut,fresh,h⟩⟩




theorem preservedBefore {d f feed e u t s} (h : s∈withDirect d f feed e u t)
    (a : s.covered=true) (b : s.responsible=true) :
    let xs := seen feed u
    let paid := given (seen xs e.time)
    let after := given xs - paid
    s.insurer.b.units = paid + min (f.right.b.units-paid-e.what.units) after := by
  have v := ((direct_iff ..).mp h).1.2.2.2.2
  have le (xs : List Tranche) : given (seen xs e.time) ≤ given xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      unfold seen at *
      rw [List.filter,given]
      split
      · rw [given]; omega
      · omega
  have k := le (seen feed u)
  rw [(directBalance h).2.2.2 a b]
  omega

theorem directInvariant {xs ys} (h : Together xs ys) (d f e u t) :
    withDirect d f xs e u t=withDirect d f ys e u t := by
  have p := onCut h u
  have k : Perm (codes (seen xs u)) (codes (seen ys u)) := (p.1.map _).append (p.1.map _)
  have j : Direct f (seen xs u) e u ↔ Direct f (seen ys u) e u := by
    simp only [Direct,k.mem,(onCut p e.time).1.cash]
  unfold withDirect
  rw [(invariant h d f u t).1]
  split
  · next z => rw [if_pos ((compatible_iff ..).mpr (j.mp ((compatible_iff ..).mp z)))]
  · next z =>
    rw [if_neg (fun l => z ((compatible_iff ..).mpr (j.mpr ((compatible_iff ..).mp l))))]

end Dogma.Cession.Policy.Insurance.Batch
