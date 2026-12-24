import DualLead33
import DualMasks33
open Finset
namespace P33.Z
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def remove (m i : ℕ) := m ^^^ (m &&& (2^i))
def cut (m a : ℕ) := m ^^^ (m &&& a)
def pick (x : ℕ) := (2132153526847810076533983801915430164348791640853830812906930241559421100447377488670573155261973369083456243695300663371065096582601400861362278061040661971982497397038525968563963822047415217857130304862259448703610234671038641428736568152040326756492761385873609682350216416477468046788437038439930986096333700616360141676239268537400031909531042855935108360532842499390460576290329359036716640288337925210188167282037788888659172873170519397645784081506145599487963953980593350191208247378878434464210904031366014794488811146861691621309768552443650983260188725136966748461473748375892846566029035525670783927078141029874790838681177020100458223645698059933551077587226104312350014220134163007858438872235992429407648477700046682830852071904316267243813950270616494330075502549086188701384461568534049272879907293145564935567353692417464080976608556744704 >>> ((x ^^^ (x &&& (x-1))) % 317 * 9)) &&& 511

def small (P : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f+1, n, w =>
    if n == 0 then false else if w == 0 then true else
    let i := pick w
    let r := remove w i
    small P f n r && small P f (n-1) (r &&& P i)

def fail (A C P : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, _, _, _, _, _, _, _ => false
  | f+1, n, m, w, k, s, t, G =>
    if n == 1 then false else
    if s == 0 then (if n ≤ 5 then small P 320 n w else true) else
    if t != 0 then
      let i := pick t
      fail A C P f n m w k (cut s (t &&& 2^i)) (cut (remove t i) (A i)) G
    else if k != 0 then fail A C P f n m w (k-1) s s G
    else
      let i := pick s
      let r := remove m i &&& A i
      fail A C P f n (remove m i) w 0 (remove s i) 0 G &&
      (!G i || fail A C P f (n-1) r (w &&& C i) (n-7) r 0 (fun _ => true))

def tails (k i : ℕ) : ℕ → ℕ
 | 0 => 0
 | n+1 => (tails k i n) ||| (if i ≤ lead k n ∧ i ≠ n then 2^n else 0)
def top (k i : ℕ) (G : ℕ → Bool) :=
 let m := tails k i (fcnt k) &&& ff k i
 fail (ff k) (fp k) (pp k) 1600 14 m (fp k i) 8 m 0 G

def cover (k i : ℕ) : Prop := ∀ j, ∃ G, G j = true ∧ top k i G = true

