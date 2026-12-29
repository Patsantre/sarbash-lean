import Dogma.UnderlyingGroundLimits




set_option autoImplicit false
namespace Dogma.Backing.UnderlyingGround
open Dogma.Backing.Main

structure Dossier where
  file : File
  cause : Cause
  scope : Scope := .full
  restrictions : Restrictions := {}
  deriving DecidableEq, Repr

structure Primary where
  record : File
  source : Cause
  scope : Scope
  complete : Bool
  sound : Bool
  assessed : Nat
  limits : Limits

  preliminary : Option Content
  deriving DecidableEq, Repr

def assess (d : Dossier) (v : Bool) (n : Nat) : Primary :=
  let ok := found d.file d.cause
  ⟨d.file,d.cause,d.scope,ok,v,n,limits d.file d.restrictions,
    if v && ok then some (view (sized d.file n)) else none⟩

def versions (d : Dossier) : List Primary :=
  if regular d.file && admissibleBan d.file d.restrictions.ban then
    d.file.binding.options.bind (fun v => (amounts d.file.bond d.scope).map (assess d v))
  else []

abbrev Row := Primary × Option Bool

def inspect (d : Dossier) (y : Protection) : List Row :=
  (versions d).map fun p => (p,entry d.file y)

def Independent (d : Dossier) (v : Bool) (n : Nat) :=
  Regular d.file ∧ (∀ a, d.restrictions.ban = some a → Checked d.file a) ∧
  d.file.binding.allows v = true ∧ Amount d.file.bond d.scope n

def Accounted (d : Dossier) (p : Primary) : Prop :=
  (p.sound = true ∧ Founded d.file d.cause ∧
    ∃ z, p.preliminary = some z ∧ Described (sized d.file p.assessed) z) ∨
  ((p.sound = false ∨ ¬ Founded d.file d.cause) ∧ p.preliminary = none)

def Explained (d : Dossier) (p : Primary) :=
  Independent d p.sound p.assessed ∧ p.record = d.file ∧ p.source = d.cause ∧ p.scope = d.scope ∧
  (p.complete = true ↔ Founded d.file d.cause) ∧ Accurate d.file d.restrictions p.limits ∧
  Accounted d p

theorem assess_iff (d : Dossier) (p : Primary) :
    assess d p.sound p.assessed = p ↔
    p.record = d.file ∧ p.source = d.cause ∧ p.scope = d.scope ∧ (p.complete = true ↔ Founded d.file d.cause) ∧
    Accurate d.file d.restrictions p.limits ∧ Accounted d p := by
  cases p with
  | mk x c s k v n l z =>
    simp only [assess,Primary.mk.injEq,Accounted,←found_iff,←limits_iff,←view_iff]
    cases v <;> cases k <;> cases h : found d.file d.cause <;> simp [h,eq_comm]

theorem versions_iff (d : Dossier) (p : Primary) :
    p ∈ versions d ↔ Independent d p.sound p.assessed ∧ assess d p.sound p.assessed = p := by
  unfold versions
  split
  · next h =>
    rw [Bool.and_eq_true,regular_iff,admissibleBan_iff] at h
    simp only [Joint.collect,Evidence.option_iff,List.mem_map,amounts_iff]
    constructor
    · rintro ⟨v,hv,n,hn,rfl⟩
      exact ⟨⟨h.1,h.2,hv,hn⟩,rfl⟩
    · rintro ⟨⟨_,_,hv,hn⟩,e⟩
      exact ⟨_,hv,_,hn,e⟩
  · next h =>
    rw [Bool.and_eq_true,regular_iff,admissibleBan_iff] at h
    exact ⟨fun w => False.elim (List.not_mem_nil _ w),fun w => False.elim (h ⟨w.1.1,w.1.2.1⟩)⟩

theorem row_iff (d y p a) : (p,a) ∈ inspect d y ↔
    Independent d p.sound p.assessed ∧ assess d p.sound p.assessed = p ∧ entry d.file y = a := by
  simp only [inspect,List.mem_map,Prod.mk.injEq,versions_iff]
  constructor
  · rintro ⟨_,⟨i,k⟩,rfl,e⟩
    exact ⟨i,k,e⟩
  · rintro ⟨i,k,e⟩
    exact ⟨p,⟨i,k⟩,rfl,e⟩


theorem inspect_iff (d y p a) :
    (p,a) ∈ inspect d y ↔ Explained d p ∧ entry d.file y = a := by
  simp only [row_iff,assess_iff,Explained,and_assoc]

theorem projection (d y) : (inspect d y).map Prod.fst = versions d := by
  simp [inspect,List.map_map,Function.comp_def]

theorem unchanged (d y z) :
    (inspect d y).map Prod.fst = (inspect d z).map Prod.fst := by
  rw [projection,projection]

theorem noTransfer (d : Dossier) (y z : Protection) (p : Primary)
    (bad : entry d.file y = some false) (good : entry d.file z = some true) :
    (p,some false) ∈ inspect d y ↔ (p,some true) ∈ inspect d z := by
  simp only [inspect_iff,bad,good,and_true]

theorem status_iff (d y v n a) :
    (∃ p, (p,a) ∈ inspect d y ∧ p.sound = v ∧ p.assessed = n) ↔
    Independent d v n ∧ entry d.file y = a := by
  constructor
  · rintro ⟨p,h,rfl,rfl⟩
    exact ⟨((row_iff ..).mp h).1,((row_iff ..).mp h).2.2⟩
  · rintro ⟨i,e⟩
    exact ⟨assess d v n,(row_iff ..).mpr ⟨i,rfl,e⟩,rfl,rfl⟩



theorem paper_iff (d y v n a) (i : Independent d v n) :
    (∃ p, (p,some a) ∈ inspect d y ∧ p.sound = v ∧ p.assessed = n) ↔
    Linked d.file y ∧ y.paper.effective = a := by
  rw [status_iff,and_iff_right i,entry_iff]

theorem noReserve (d : Dossier) (y : Protection) (p : Primary)
    (h : (p,some false) ∈ inspect d y) (debt : Debt) : available y.paper debt = 0 :=
  Main.noReserve y debt ((entry_iff ..).mp ((row_iff ..).mp h).2.2).2



theorem basis_iff (d y n a) :
    (∃ p, (p,a) ∈ inspect d y ∧ p.assessed = n ∧ p.preliminary.isSome = true) ↔
    Independent d true n ∧ Founded d.file d.cause ∧ entry d.file y = a := by
  have live (v n) : (assess d v n).preliminary.isSome = true ↔
      v = true ∧ Founded d.file d.cause := by
    cases v <;> cases h : found d.file d.cause <;> simp [assess,h,←found_iff]
  constructor
  · rintro ⟨p,h,rfl,u⟩
    obtain ⟨i,k,e⟩ := (row_iff ..).mp h
    rw [←k,live] at u
    exact ⟨u.1 ▸ i,u.2,e⟩
  · rintro ⟨i,f,e⟩
    exact ⟨assess d true n,(row_iff ..).mpr ⟨i,rfl,e⟩,rfl,(live ..).mpr ⟨rfl,f⟩⟩

def legacy (r : Row) : Main.Result := ⟨r.1.sound,r.1.preliminary,r.2⟩




theorem agreements (x : File) (c : Cause) (y : Protection)
    (g : x.bond.basis = .agreement) (f : Founded x c) :
    (inspect {file := x, cause := c} y).map legacy = Main.inspect x y := by
  have eq : ready x = regular x := by
    apply Bool.eq_iff_iff.mpr
    rw [agreement_iff,regular_iff,and_iff_right g]
  rw [Main.inspect,eq]
  have fact := (found_iff ..).mpr f
  cases k : regular x <;> cases a : x.binding <;>
    simp [inspect,versions,k,a,admissibleBan,amounts,Evidence.options,Evidence.allows,
      List.bind,legacy,assess,fact,Main.result,sized] <;> rfl

def left (z : Content) : Option Bond :=
  if 0 < z.ledger.openAmount then some {z.terms with units := z.ledger.openAmount} else none

def Primary.request (p : Primary) (k : Stage) : Option Bond :=
  if gate p.limits k then
    p.preliminary.bind (fun z => if k = .outstanding then left z else z.demand)
  else none

def Remaining (x : File) (n : Nat) (b : Bond) : Prop :=
  ∃ q, Received x.bond x.cut x.events q ∧ q < n ∧ b = {x.bond with units := n - q}

theorem left_iff (x n b) : left (view (sized x n)) = some b ↔ Remaining x n b := by
  simp only [Remaining,←received_iff,left,view,balance,settle,sized]
  have same : volume {x.bond with units := n} x.cut x.events = volume x.bond x.cut x.events :=
    ((received_iff ..).mpr ((sameReceipts ..).mpr ((received_iff ..).mp rfl)))
  rw [same]
  have diff (a z : Nat) : 0 < a - z ↔ z < a := by omega
  by_cases h : volume x.bond x.cut x.events < n <;> simp [diff,h,eq_comm]

theorem demanded_iff (x n b) : (view (sized x n)).demand = some b ↔
    x.due.through x.cut = true ∧ Remaining x n b := by
  rw [claim_iff]
  change (_ ∧ ∃ q, Received (sized x n).bond x.cut x.events q ∧ _) ↔ _
  simp only [sameReceipts]
  rfl

def Timely (x : File) (k : Stage) := k = .outstanding ∨ x.due.through x.cut = true

theorem request_iff (d v n k b) :
    (assess d v n).request k = some b ↔
    v = true ∧ Founded d.file d.cause ∧ Allowed d.file d.restrictions k ∧
    Timely d.file k ∧ Remaining d.file n b := by
  simp only [Primary.request,assess,←gate_iff,←found_iff]
  cases g : gate (limits d.file d.restrictions) k <;> cases v <;>
    cases found d.file d.cause <;> simp
  cases k <;> simp [Timely,left_iff,demanded_iff]



theorem query_iff (d y n a k b) :
    (∃ p, (p,a) ∈ inspect d y ∧ p.assessed = n ∧ p.request k = some b) ↔
    Independent d true n ∧ entry d.file y = a ∧ Founded d.file d.cause ∧
    Allowed d.file d.restrictions k ∧ Timely d.file k ∧ Remaining d.file n b := by
  constructor
  · rintro ⟨p,h,rfl,u⟩
    obtain ⟨i,eq,e⟩ := (row_iff ..).mp h
    rw [←eq,request_iff] at u
    exact ⟨u.1 ▸ i,e,u.2⟩
  · rintro ⟨i,e,q⟩
    exact ⟨assess d true n,(row_iff ..).mpr ⟨i,rfl,e⟩,rfl,(request_iff ..).mpr ⟨rfl,q⟩⟩

theorem survives_iff (d y n k b) :
    (∃ p, (p,some false) ∈ inspect d y ∧ p.assessed = n ∧ p.request k = some b) ↔
    Independent d true n ∧ Linked d.file y ∧ y.paper.effective = false ∧
    Founded d.file d.cause ∧ Allowed d.file d.restrictions k ∧ Timely d.file k ∧
    ∃ q, Received d.file.bond d.file.cut d.file.events q ∧ q < n ∧
      b = {d.file.bond with units := n-q} := by
  simp only [query_iff,entry_iff,Remaining,and_assoc]



def reliability (d : Dossier) (y : Protection) : Evidence :=
  Evidence.conclude ((inspect d y).filter fun r => r.2 == some false) (fun r => r.1.sound)

theorem reliability_iff (d y v) :
    (reliability d y).allows v = true ↔
    (∃ n, Independent d v n) ∧ Linked d.file y ∧ y.paper.effective = false := by
  rw [reliability,Evidence.conclude_iff,←entry_iff]
  constructor
  · rintro ⟨⟨p,a⟩,h,rfl⟩
    obtain ⟨m,e⟩ := List.mem_filter.mp h
    change (a == some false) = true at e
    obtain ⟨i,_,j⟩ := (row_iff ..).mp m
    exact ⟨⟨_,i⟩,j.trans ((beq_iff_eq ..).mp e)⟩
  · rintro ⟨⟨n,i⟩,e⟩
    exact ⟨(assess d v n,some false),List.mem_filter.mpr
      ⟨(row_iff ..).mpr ⟨i,rfl,e⟩,rfl⟩,rfl⟩

theorem exactEvidence (d : Dossier) (y : Protection)
    (r : Regular d.file) (g : ∀ a, d.restrictions.ban = some a → Checked d.file a)
    (s : ∃ n, Amount d.file.bond d.scope n) (bad : entry d.file y = some false) :
    reliability d y = d.file.binding := by
  have same (v) : (reliability d y).allows v = true ↔ d.file.binding.allows v = true := by
    rw [reliability_iff,←entry_iff,and_iff_left bad]
    obtain ⟨n,hn⟩ := s
    exact ⟨fun ⟨_,i⟩ => i.2.2.1,fun h => ⟨n,r,g,h,hn⟩⟩
  have unique (a b : Evidence)
      (t : a.allows true = true ↔ b.allows true = true)
      (f : a.allows false = true ↔ b.allows false = true) : a = b := by
    cases a <;> cases b <;> simp [Evidence.allows] at t f ⊢
  exact unique _ _ (same true) (same false)



def reaches (k : Stage) (m : Nat) (p : Primary) :=
  (p.request k).any (fun b => decide (m ≤ b.units))

def atLeast (d : Dossier) (y : Protection) (k : Stage) (m : Nat) : Evidence :=
  Evidence.conclude ((inspect d y).map Prod.fst) (reaches k m)

theorem reaches_iff (d v n k m) : reaches k m (assess d v n) = true ↔
    v = true ∧ Founded d.file d.cause ∧ Allowed d.file d.restrictions k ∧
    Timely d.file k ∧ ∃ q, Received d.file.bond d.file.cut d.file.events q ∧
      q < n ∧ m ≤ n - q := by
  have any (r : Option Bond) :
      r.any (fun b => decide (m ≤ b.units)) = true ↔ ∃ b, r = some b ∧ m ≤ b.units := by
    cases r <;> simp [Option.any]
  simp only [reaches,any,request_iff,Remaining]
  constructor
  · rintro ⟨b,⟨a,f,g,t,q,h,lt,rfl⟩,le⟩
    exact ⟨a,f,g,t,q,h,lt,le⟩
  · rintro ⟨a,f,g,t,q,h,lt,le⟩
    exact ⟨_,⟨a,f,g,t,q,h,lt,rfl⟩,le⟩

theorem certain_iff (d y k m) : atLeast d y k m = .yes ↔
    (∃ v n, Independent d v n) ∧
    ∀ v n, Independent d v n → v = true ∧ Founded d.file d.cause ∧
      Allowed d.file d.restrictions k ∧ Timely d.file k ∧
      ∃ q, Received d.file.bond d.file.cut d.file.events q ∧ q < n ∧ m ≤ n - q := by
  rw [atLeast,projection,Evidence.certain_iff]
  simp only [versions_iff,←reaches_iff]
  constructor
  · rintro ⟨⟨p,i,_⟩,all⟩
    exact ⟨⟨_,_,i⟩,fun v n h => all (assess d v n) ⟨h,rfl⟩⟩
  · rintro ⟨⟨v,n,i⟩,all⟩
    refine ⟨⟨assess d v n,i,rfl⟩,?_⟩
    rintro p ⟨ip,eq⟩
    exact eq ▸ all _ _ ip

theorem lowerBoundUnchanged (d y z k m) : atLeast d y k m = atLeast d z k m := by
  rw [atLeast,atLeast,unchanged d y z]

end Dogma.Backing.UnderlyingGround
