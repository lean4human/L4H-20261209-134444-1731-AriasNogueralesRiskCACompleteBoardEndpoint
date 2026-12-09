import Mathlib

def wishpool_target_prop : Prop :=
  /-
  RiskCA at the highest active attack threshold on complete boards.

  Arias Noguerales, arXiv:2611.34784v1, §3.1 Definitions 1–2, §3.2,
  §3.3 Proposition 2 and Appendix B Algorithm 1. The indexed transition is
  adapted from the author's MIT-licensed RiskAutomata Lean model at
  67bb577bd35855cf605e4457ad8795ec0e923991 via TrureTuring's RiskCAEndpoint.
  -/

  /-
  MIT License

  Copyright (c) 2026 María Teresa Arias Noguerales

  Permission is hereby granted, free of charge, to any person obtaining a copy
  of this software and associated documentation files (the "Software"), to deal
  in the Software without restriction, including without limitation the rights
  to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
  copies of the Software, and to permit persons to whom the Software is
  furnished to do so, subject to the following conditions:

  The above copyright notice and this permission notice shall be included in all
  copies or substantial portions of the Software.

  THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
  IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
  FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
  AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
  LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
  OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
  SOFTWARE.
  -/
  ∀ (V : Type) [Fintype V] (owners cap : ℕ), 2 ≤ Fintype.card V →
    ∀ (hp : 2 ≤ owners) (hm : 3 ≤ cap) (priority : Equiv.Perm V)
      (enabled : Bool) (ρ : ℝ), 1 < ρ → ρ < 2 →
      let State := (Nat → Nat) × (Nat → Nat)
      let rec argminBy (key : Nat → Nat × Nat) : List Nat → Option Nat
        | [] => none
        | j :: js =>
          match argminBy key js with
          | none => some j
          | some k =>
            let a := key j
            let b := key k
            if a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 ≤ b.2) then some j else some k
      let better (a b : Nat × Nat) : Bool :=
        a.1 > b.1 || (a.1 == b.1 && a.2 < b.2)
      let rec argmaxBy (key : Nat → Nat × Nat) : List Nat → Option Nat
        | [] => none
        | j :: js =>
          match argmaxBy key js with
          | none => some j
          | some k => if better (key j) (key k) || key j == key k then some j else some k

      let grow (s : State) : State :=
        (s.1, fun i => min cap (s.2 i + 0))
      let completeBoard (N i : Nat) : List Nat :=
        if i < N then (List.range N).filter (fun j => j != i) else []
      let hostile (nbr : Nat → List Nat) (o : Nat → Nat) (i : Nat) : List Nat :=
        (nbr i).filter (fun j => o j != o i)
      let target (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (i : Nat) : Option Nat :=
        argminBy (fun j => (s.2 j, prio j)) (hostile nbr s.1 i)
      let wants (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (i : Nat) : Bool :=
        match target nbr prio s i with
        | some t => decide (s.2 i ≥ 2) && decide (s.2 i ≥ s.2 t + (cap - 1))
        | none => false
      let accepted (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (j : Nat) : Option Nat :=
        argmaxBy (fun i => (s.2 i - 1, prio i))
          ((nbr j).filter (fun i =>
            wants nbr prio s i && target nbr prio s i == some j))
      let committed (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (i : Nat) : Bool :=
        match target nbr prio s i with
        | some t => wants nbr prio s i && accepted nbr prio s t == some i
        | none => false

      let battle (a d : Nat) : Bool × Nat :=
        if (d : ℝ) < ρ * (a : ℝ) then (true, max 1 (a - ⌈(d : ℝ) / ρ⌉₊))
        else (false, max 1 (d - ⌊ρ * (a : ℝ)⌋₊))
      let resolve (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) : State :=
        let n1 : Nat → Nat := fun i => if committed nbr prio s i then 1 else s.2 i
        let owner (j : Nat) : Nat :=
          match accepted nbr prio s j with
          | some i => if (battle (s.2 i - 1) (n1 j)).1 then s.1 i else s.1 j
          | none => s.1 j
        let units (j : Nat) : Nat :=
          match accepted nbr prio s j with
          | some i => (battle (s.2 i - 1) (n1 j)).2
          | none => n1 j
        (owner, units)

      let threat (nbr : Nat → List Nat) (o : Nat → Nat) (i : Nat) : Nat :=
        (hostile nbr o i).length
      let dest (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (i : Nat) : Option Nat :=
        argmaxBy (fun k => (threat nbr s.1 k, prio k))
          ((nbr i).filter (fun k => s.1 k == s.1 i))
      let sent (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (i : Nat) : Nat :=
        if threat nbr s.1 i == 0 then
          match dest nbr prio s i with
          | some k => if threat nbr s.1 k > 0 then (s.2 i - s.2 k) / 2 else 0
          | none => 0
        else 0
      let inflow (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) (k : Nat) : Nat :=
        ((nbr k).filter (fun i => dest nbr prio s i == some k)).foldl
          (fun acc i => acc + sent nbr prio s i) 0
      let fortify (nbr : Nat → List Nat) (prio : Nat → Nat) (s : State) : State :=
        if enabled then
          (s.1, fun k => min cap (s.2 k - sent nbr prio s k + inflow nbr prio s k))
        else s

      let encode (N : Nat) (x : Fin N → Fin owners × Fin cap) : State :=
        (fun i => if hi : i < N then (x ⟨i, hi⟩).1.val else 0,
         fun i => if hi : i < N then (x ⟨i, hi⟩).2.val + 1 else 1)
      let hpPos := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp
      let hmPos := Nat.lt_of_lt_of_le (by decide : 0 < 3) hm
      let decode (N : Nat) (s : State) : Fin N → Fin owners × Fin cap :=
        fun i => (⟨min (owners - 1) (s.1 i.val),
            (Nat.min_le_left _ _).trans_lt (Nat.sub_lt hpPos (by decide))⟩,
          ⟨min (cap - 1) (s.2 i.val - 1),
            (Nat.min_le_left _ _).trans_lt (Nat.sub_lt hmPos (by decide))⟩)

      let e := Fintype.equivFin V
      let nbr := completeBoard (Fintype.card V)
      let prio (i : Nat) : Nat :=
        if hi : i < Fintype.card V then (e (priority (e.symm ⟨i, hi⟩))).val else 0
      let step (x : V → Fin owners × Fin cap) : V → Fin owners × Fin cap :=
        let s := encode (Fintype.card V) (fun i => x (e.symm i))
        let y := decode (Fintype.card V) (fortify nbr prio (resolve nbr prio (grow s)))
        fun v => y (e v)
      ∃ x y : V → Fin owners × Fin cap, x ≠ y ∧ step x = step y
