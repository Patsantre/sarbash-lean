import Dogma.MeansSeveral
set_option autoImplicit false




namespace Dogma.Secondary.Means.Instant.Several.ExtraSource
open Offset

structure Site where
  fund : String
  budget : Nat
  row : Entry
  deriving DecidableEq, Repr

structure Mark where
  site : Site
  value : Way
  deriving DecidableEq, Repr

abbrev Sheet := List Mark

def sites (f : File) := f.inventory.pools.bind fun g =>
  g.rows.map (Site.mk g.fund g.budget)

theorem site_iff (f : File) (p : Site) :
    p ∈ sites f ↔ ∃ g ∈ f.inventory.pools, ∃ r ∈ g.rows,
      p=⟨g.fund,g.budget,r⟩ := by
  simp [sites,Joint.collect,eq_comm]

theorem rawWays (f : File) : (sites f).map (fun p => p.row.way)=f.inventory.ways := by
  unfold sites Inventory.ways Inventory.rows
  induction f.inventory.pools with
  | nil => rfl
  | cons a xs ih =>
    change ((a.rows.map (Site.mk a.fund a.budget) ++
      xs.bind (fun g => g.rows.map (Site.mk g.fund g.budget))).map
      (fun p => p.row.way))=(a.rows ++ xs.bind Pool.rows).map Entry.way
    rw [List.map_append,List.map_append,ih,List.map_map]
    rfl

def definite (b : Bool) := Evidence.ofOption (some b)

def refineNet (d : Facts) (w : World) : Facts :=
  {d with right:=definite w.owns, otherRight:=definite w.counter,
          ban:={d.ban with law:=definite w.law,contract:=definite w.terms}}

def refineBank (b : Bank) (p : Bool) : Bank :=
  {b with order:={b.order with permit:=definite p}}

def versions : Way → List Way
  | .net d => (worlds d).map fun w => .net (refineNet d w)
  | .bank b => b.order.permit.options.map fun p => .bank (refineBank b p)



def Supported : Way → Way → Prop
  | .net d, u => ∃ w, Fits d w ∧ u=.net (refineNet d w)
  | .bank b, u => ∃ p, b.order.permit.allows p=true ∧ u=.bank (refineBank b p)

theorem versions_iff (w u : Way) : u ∈ versions w ↔ Supported w u := by
  cases w <;> simp only [versions,Supported,List.mem_map,worlds_iff,Evidence.option_iff] <;>
    apply exists_congr <;> intro x <;> rw [eq_comm (a:=u)]

def product : List Site → List Sheet
  | [] => [[]]
  | p::ps => (versions p.row.way).bind fun v =>
      (product ps).map (List.cons (Mark.mk p v))

inductive Aligned : List Site → Sheet → Prop where
  | nil : Aligned [] []
  | cons {p : Site} {v : Way} {ps : List Site} {xs : Sheet}
      (head : Supported p.row.way v) (tail : Aligned ps xs) :
      Aligned (p::ps) (⟨p,v⟩::xs)

theorem product_iff (ps : List Site) (xs : Sheet) : xs ∈ product ps ↔ Aligned ps xs := by
  induction ps generalizing xs with
  | nil =>
    constructor
    · simp [product]
      rintro rfl
      exact .nil
    · intro h
      cases h
      simp [product]
  | cons p ps ih =>
    simp only [product,Joint.collect,List.mem_map,versions_iff,ih]
    constructor
    · rintro ⟨v,h,ys,k,rfl⟩
      exact .cons h k
    · intro h
      cases h with
      | cons a b => exact ⟨_,a,_,b,rfl⟩

theorem provenance {ps : List Site} {xs : Sheet} (h : Aligned ps xs) :
    xs.map Mark.site=ps ∧ ∀ m ∈ xs, Supported m.site.row.way m.value := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    refine ⟨by simp [ih.1],?_⟩
    intro m mem
    rcases List.mem_cons.mp mem with rfl|k
    · exact a
    · exact ih.2 _ k



def mainKnown : Way → Bool
  | .net d => d.right == .yes
  | .bank _ => true

def ready (f : File) :=
  let i := f.inventory
  i.exhaustive == .yes && i.identified == .yes && i.compatible == .yes &&
  checkPairs apart i.ways && checkPairs apart f.roster &&
  checkPairs titles i.rows && checkPairs resources i.pools &&
  f.roster.all (fun w => mainKnown w && decide (w ∈ i.ways)) &&
  i.ways.all (fun w => decide (w ∈ f.roster))

def Prepared (f : File) :=
  let i := f.inventory
  i.exhaustive=.yes ∧ i.identified=.yes ∧ i.compatible=.yes ∧
  Pairwise apart i.ways ∧ Pairwise apart f.roster ∧
  Pairwise titles i.rows ∧ Pairwise resources i.pools ∧
  (∀ w ∈ f.roster, mainKnown w=true ∧ w ∈ i.ways) ∧
  (∀ w ∈ i.ways, w ∈ f.roster)

theorem ready_iff (f : File) : ready f=true ↔ Prepared f := by
  simp only [ready,Prepared,Bool.and_eq_true,beq_iff_eq,pairs_iff,
    List.all_eq_true,decide_eq_true_eq,and_assoc]

theorem ofVerified {f : File} (h : Verified f) : Prepared f := by
  refine ⟨h.full,h.identity,h.joint,h.roster.listed,h.roster.submitted,
    h.roster.labels,h.roster.funds,?_,h.roster.complete⟩
  intro w m
  refine ⟨?_,h.roster.included _ m⟩
  cases w with
  | net d => exact (beq_iff_eq ..).mpr (h.roster.filed _ m).2.2.1
  | bank => rfl

def pick : Sheet → Way → Way
  | [], w => w
  | m::ms, w => if m.site.row.way=w then m.value else pick ms w

theorem pick_at {ps : List Site} {xs : Sheet} (h : Aligned ps xs)
    (q : Pairwise apart (ps.map (fun p => p.row.way))) (m : Mark) (mem : m ∈ xs) :
    pick xs m.site.row.way=m.value := by
  induction h with
  | nil => cases mem
  | @cons p v ps ys _ tail ih =>
    rcases List.mem_cons.mp mem with rfl|k
    · simp [pick]
    · have l : m.site ∈ ps := by
        rw [←(provenance tail).1]
        exact List.mem_map.mpr ⟨m,k,rfl⟩
      have diff := q.1 m.site.row.way (List.mem_map.mpr ⟨m.site,l,rfl⟩)
      have ne : p.row.way ≠ m.site.row.way := by
        intro e
        change apart p.row.way m.site.row.way=true at diff
        rw [e] at diff
        have irr (w : Way) : apart w w=false := by cases w <;> simp [apart]
        rw [irr] at diff
        cases diff
      simp [pick,ne,ih q.2 k]



def revise (xs : Sheet) (g : Pool) : Pool :=
  {g with rows:=g.rows.map fun r => {r with way:=pick xs r.way}}

def applySheet (f : File) (xs : Sheet) : File :=
  let a := f.docket
  let d := match pick xs (.net a.facts) with
    | .net v => v
    | .bank _ => a.facts
  let b := match pick xs (.bank a.bank) with
    | .bank v => v
    | .net _ => a.bank
  {f with docket:={a with facts:=d,bank:=b}, extra:=f.extra.map (pick xs),
          inventory:={f.inventory with pools:=f.inventory.pools.map (revise xs)}}



structure Input where
  file : File
  together : Sheet → Bool := fun _ => true
  failure : Option Failure := none

def sheets (i : Input) := (product (sites i.file)).filter i.together

def Compatible (i : Input) (xs : Sheet) :=
  Aligned (sites i.file) xs ∧ i.together xs=true

theorem sheets_iff (i : Input) (xs : Sheet) : xs ∈ sheets i ↔ Compatible i xs := by
  simp [sheets,Compatible,List.mem_filter,product_iff]

theorem assigned {i : Input} {xs : Sheet} (p : Prepared i.file) (h : Compatible i xs)
    (g : Pool) (a : g ∈ i.file.inventory.pools) (r : Entry) (b : r ∈ g.rows) :
    let v := pick xs r.way
    Mark.mk ⟨g.fund,g.budget,r⟩ v ∈ xs ∧ Supported r.way v ∧
    revise xs g ∈ (applySheet i.file xs).inventory.pools ∧
    Entry.mk r.title v ∈ (revise xs g).rows ∧ (revise xs g).fund=g.fund ∧
    (revise xs g).budget=g.budget := by
  have m : Site.mk g.fund g.budget r ∈ xs.map Mark.site := by
    rw [(provenance h.1).1,site_iff]
    exact ⟨g,a,r,b,rfl⟩
  obtain ⟨⟨q,v⟩,k,eq⟩ := List.mem_map.mp m
  change q=_ at eq
  subst q
  have e : pick xs r.way=v := pick_at h.1 (by rw [rawWays]; exact p.2.2.2.1) _ k
  exact ⟨e.symm ▸ k,by rw [e]; exact (provenance h.1).2 _ k,
    List.mem_map.mpr ⟨_,a,rfl⟩,List.mem_map.mpr ⟨_,b,rfl⟩,rfl,rfl⟩

theorem selected {i : Input} {xs : Sheet} (p : Prepared i.file) (h : Compatible i xs)
    (w : Way) (a : w ∈ i.file.roster) : Supported w (pick xs w) := by
  have k := (p.2.2.2.2.2.2.2.1 w a).2
  obtain ⟨r,b,rfl⟩ := List.mem_map.mp k
  obtain ⟨g,c,d⟩ := Joint.collect.mp b
  exact (assigned p h g c r d).2.1

theorem roster_eq {i : Input} {xs : Sheet} (p : Prepared i.file) (h : Compatible i xs) :
    (applySheet i.file xs).roster=i.file.roster.map (pick xs) ∧
    (applySheet i.file xs).main=i.file.main := by
  obtain ⟨w,_,e⟩ := selected p h (.net i.file.docket.facts) (by simp [File.roster])
  obtain ⟨b,_,k⟩ := selected p h (.bank i.file.docket.bank) (by simp [File.roster])
  simp only [File.roster,applySheet,File.main,List.map_cons,e,k,refineNet,and_self]

def Fixed : Way → Prop
  | .bank b => fixed b.order.permit=true
  | .net d => d.right=.yes ∧ fixed d.otherRight=true ∧
      fixed d.ban.law=true ∧ fixed d.ban.contract=true

def Settled (f : File) := ∀ w ∈ f.roster, Fixed w

theorem ofBasis {f : File} {n : Nat} {s : Register.Ledger} (b : Basis f n s) :
    Settled f := by
  intro w m
  have v := b.verified.roster.filed w m
  cases w with
  | bank => exact v.2
  | net =>
    obtain ⟨_,_,a,_,_,_,_,x,y,z⟩ := v
    exact ⟨a,x,y,z⟩

theorem onlyOption (e : Evidence) (h : fixed e=true) :
    e.options=[e == .yes] ∧ definite (e == .yes)=e := by
  cases e <;> first | exact ⟨rfl,rfl⟩ | contradiction

theorem fixedVersions (w : Way) (h : Fixed w) : versions w=[w] := by
  cases w with
  | bank b =>
    obtain ⟨x,y⟩ := onlyOption _ h
    simp only [versions,x,List.map_cons,List.map_nil,refineBank,y]
  | net d =>
    obtain ⟨k,a,b,c⟩ := h
    obtain ⟨x,x'⟩ := onlyOption _ a
    obtain ⟨y,y'⟩ := onlyOption _ b
    obtain ⟨z,z'⟩ := onlyOption _ c
    have q : d.right.options=[true] := by rw [k]; rfl
    simp only [versions,worlds,Veto.worlds,q,x,y,z,List.bind,List.map_cons,List.map_nil,
      List.join, List.cons_append, List.nil_append,refineNet,x',y',z']
    rw [show definite true=d.right from k.symm]

def original (ps : List Site) : Sheet := ps.map fun p => ⟨p,p.row.way⟩

theorem sole (ps : List Site) (h : ∀ p ∈ ps, Fixed p.row.way) :
    product ps=[original ps] := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [product,fixedVersions _ (h p (by simp)),
      ih (fun t k => h _ (List.mem_cons.mpr (.inr k)))]
    rfl

theorem unchanged (f : File) (ps : List Site) : applySheet f (original ps)=f := by
  have e : pick (original ps)=id := by
    funext w
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      change (if p.row.way=w then p.row.way else pick (original ps) w)=w
      split <;> simp_all
  have r : revise (original ps)=id := by
    funext g
    simp [revise,e]
  simp [applySheet,r,e]

theorem fixedSheets (i : Input) (p : Prepared i.file) (h : Settled i.file)
    (a : i.together (original (sites i.file))=true) :
    sheets i=[original (sites i.file)] := by
  have closed (t : Site) (m : t ∈ sites i.file) : Fixed t.row.way := by
    apply h
    apply p.2.2.2.2.2.2.2.2
    rw [←rawWays]
    exact List.mem_map.mpr ⟨t,m,rfl⟩
  rw [sheets,sole _ closed]
  simp [a]



def ReadsBack : Way → Way → Prop
  | .net d, .net e => Fits d (version e) ∧ e=refineNet d (version e)
  | .bank b, .bank c =>
      let p := c.order.permit == .yes
      b.order.permit.allows p=true ∧ c=refineBank b p
  | _, _ => False

theorem readsBack_iff (w u : Way) (h : mainKnown w=true) :
    ReadsBack w u ↔ Supported w u := by
  have bit (p : Bool) : (definite p == Evidence.yes)=p := by cases p <;> rfl
  constructor
  · cases w <;> cases u <;> intro a
    · exact ⟨_,a.1,congrArg Way.net a.2⟩
    · cases a
    · cases a
    · exact ⟨_,a.1,congrArg Way.bank a.2⟩
  · cases w with
    | net d =>
      rintro ⟨p,k,rfl⟩
      have a : d.right=.yes := (beq_iff_eq ..).mp h
      have t : p.owns=true := by simpa [a,Evidence.allows] using k.1
      have eq : version (refineNet d p)=p := by
        simp only [version,refineNet,bit,←t]
      simp only [ReadsBack,eq,k,and_self]
    | bank b =>
      rintro ⟨p,k,rfl⟩
      simp only [ReadsBack,refineBank,bit,k,and_self]

theorem sameChoice {i : Input} {xs : Sheet} (p : Prepared i.file) (h : Compatible i xs)
    (w : Way) (a : w ∈ i.file.roster) : ReadsBack w (pick xs w) :=
  (readsBack_iff _ _ (p.2.2.2.2.2.2.2.1 w a).1).mpr (selected p h _ a)

end Dogma.Secondary.Means.Instant.Several.ExtraSource
