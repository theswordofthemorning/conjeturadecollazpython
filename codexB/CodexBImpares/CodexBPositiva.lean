import CodexBPase

/- Codex B. Un tramo que termina en un resto positivo pequeño tiene
   representante pequeño. Se comprueba el peso de los arranques impares. -/
namespace CodexBPositiva
open Salidas Reinicios
set_option exponentiation.threshold 4096
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

def acota (m s B : Nat) : Prop := ∀ y, y<B → y%2=1 → peso (m+s) y≤m

theorem ciclo (i : Nat) : peso i 1=(i+1)/2 ∧ peso i 2=i/2 := by
  induction i with
  | zero => decide
  | succ i ih =>
    change 1+peso i 2=(i+1+1)/2 ∧ 0+peso i 1=(i+1)/2
    omega

def contar : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,y => if y=1 then (n+2)/2 else y%2+contar n (T y)

theorem mismo (n y : Nat) : contar n y=peso n y := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [contar]
    split
    · subst y;exact (ciclo (n+1)).1.symm
    rw [peso,ih]

def bloque (i : Nat) := ∀ k : Fin 250, contar 392 (2*(250*i+k.val)+1)≤239

private theorem c0 : bloque 0 := by unfold bloque;decide +kernel
private theorem c1 : bloque 1 := by unfold bloque;decide +kernel
private theorem c2 : bloque 2 := by unfold bloque;decide +kernel
private theorem c3 : bloque 3 := by unfold bloque;decide +kernel
private theorem c4 : bloque 4 := by unfold bloque;decide +kernel
private theorem c5 : bloque 5 := by unfold bloque;decide +kernel
private theorem c6 : bloque 6 := by unfold bloque;decide +kernel
private theorem c7 : bloque 7 := by unfold bloque;decide +kernel
private theorem c8 : bloque 8 := by unfold bloque;decide +kernel
private theorem c9 : bloque 9 := by unfold bloque;decide +kernel
private theorem c10 : bloque 10 := by unfold bloque;decide +kernel
private theorem c11 : bloque 11 := by unfold bloque;decide +kernel
private theorem c12 : bloque 12 := by unfold bloque;decide +kernel
private theorem c13 : bloque 13 := by unfold bloque;decide +kernel
private theorem c14 : bloque 14 := by unfold bloque;decide +kernel
private theorem c15 : bloque 15 := by unfold bloque;decide +kernel
private theorem c16 : bloque 16 := by unfold bloque;decide +kernel
private theorem c17 : bloque 17 := by unfold bloque;decide +kernel
private theorem c18 : bloque 18 := by unfold bloque;decide +kernel

theorem tabla (i : Nat) (h : i<19) : bloque i := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact c0
  · exact c1
  · exact c2
  · exact c3
  · exact c4
  · exact c5
  · exact c6
  · exact c7
  · exact c8
  · exact c9
  · exact c10
  · exact c11
  · exact c12
  · exact c13
  · exact c14
  · exact c15
  · exact c16
  · exact c17
  · exact c18

theorem peso239 : acota 239 153 9371 := by
  intro y h a
  have b:=tabla (y/500) (by omega) ⟨(y/2)%250,by omega⟩
  change contar 392 (2*(250*(y/500)+(y/2)%250)+1)≤239 at b
  rw [show 2*(250*(y/500)+(y/2)%250)+1=y by omega,mismo] at b
  exact b

#print axioms mismo
#print axioms tabla
#print axioms peso239
end CodexBPositiva
