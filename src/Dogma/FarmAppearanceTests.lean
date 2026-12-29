import Dogma.FarmAppearance
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace Dogma.Plural.Farm.Appearance.Tests
open Mandate (Letter Cash)
open Choice (father switch)
def ask (p i n k : Nat) : Request := ⟨100,17,⟨5,i⟩,⟨7,p,10,n,k⟩⟩
def child := ask 21 2 50 50
def parent := ask 20 4 50 0
def alone : Powers := ⟨none,none⟩
def demand : Powers := ⟨some letter,none⟩
def collect : Powers := ⟨none,some letter⟩

def amounts (e : Request) (ps : List Cash) (a := alone)
    (v := Collection.individual) (q := Choice.Rule.equal) :=
  (answer v a e ps q).map fun z => (z.personal,z.forOther)

theorem self :
    amounts child []= [(50,0)] ∧ amounts child [] alone .everyone=[(0,0)] ∧
    amounts child [] demand=[(50,50)] ∧ amounts child [] collect=[(50,0)] ∧
    amounts parent [hand 100] demand=[(50,0)] ∧ amounts parent [hand 100] collect=[(0,0)] ∧
    amounts parent [hand 50]=[(50,0)] ∧
    amounts (ask 20 5 50 0) [hand 50,father 50]=[(0,0)] ∧
    amounts (ask 21 5 50 0) [hand 50,father 50]=[(0,0)] ∧
    amounts (ask 21 4 100 0) [hand 40]=[(10,0)] := by
  repeat' first | apply And.intro | rfl

theorem evidence :
    amounts child [hand 50] = amounts child [] ∧
    amounts (ask 20 3 50 0) [hand 50]=[] ∧
    amounts parent [{hand 50 with uid:=100}]=[] ∧
    amounts {child with deal:=18} []=[] ∧ amounts (ask 22 2 50 50) []=[] ∧
    amounts child [] ⟨some {letter with endedAt:=some child.time},none⟩=[(50,0)] ∧
    amounts parent [hand 100] ⟨none,some {letter with endedAt:=some ⟨5,4⟩}⟩=[(0,0)] ∧
    amounts parent [hand 100] ⟨none,some {letter with endedAt:=some ⟨5,3⟩}⟩=[(50,0)] ∧
    amounts child [] alone .individual .incomplete=[] := by
  repeat' first | apply And.intro | rfl

def q (g : Agreement) := Choice.one .externalBasis tractor .holders g
def askPrice (g : Agreement) :=
  amounts (ask 21 2 100 0) [] alone .individual (q g)
def balance := amounts parent [hand 80] collect .individual (q switch)

theorem separate :
    askPrice (split .proceeds)=[(50,0)] ∧ askPrice switch=[(70,0)] ∧
    balance.length=21 ∧ (20,0) ∈ balance ∧ (0,0) ∈ balance ∧ (21,0) ∉ balance ∧
    amounts parent [hand 80] alone .individual (q switch)=[(30,0)] := by decide
theorem realRequest :
    amounts (ask 21 2 50 0) [] demand .everyone=[(0,0)] ∧
    amounts (ask 21 2 0 50) [] demand .everyone=[(0,0)] ∧
    amounts (ask 21 2 50 50) [] demand .everyone=[(50,50)] ∧
    amounts (ask 21 2 50 0) [] demand=[(50,0)] ∧
    amounts (ask 21 2 0 50) [] demand=[(0,50)] ∧
    amounts (ask 21 5 50 50) [hand 19,father 41] demand=[(31,9)] ∧
    amounts (ask 21 5 50 50) [hand 19,father 50] demand .everyone=[(0,0)] := by
  repeat' first | apply And.intro | rfl
end Dogma.Plural.Farm.Appearance.Tests
