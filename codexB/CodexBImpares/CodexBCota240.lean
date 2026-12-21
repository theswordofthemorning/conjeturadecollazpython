import CodexBCorteImpar

/- Codex B. Comprobar en el núcleo una cota sin el censo externo.
   Los tramos de quinientos limitan la memoria del comprobador. -/
namespace CodexBCota240
open CodexBPrimera
set_option exponentiation.threshold 4096
set_option maxHeartbeats 30000000
set_option maxRecDepth 4096

def bloque (i : Nat) := ∀ k : Fin 500, prueba 169 240 153 (500*i+k.val)=true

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
private theorem c19 : bloque 19 := by unfold bloque;decide +kernel
private theorem c20 : bloque 20 := by unfold bloque;decide +kernel
private theorem c21 : bloque 21 := by unfold bloque;decide +kernel
private theorem c22 : bloque 22 := by unfold bloque;decide +kernel
private theorem c23 : bloque 23 := by unfold bloque;decide +kernel
private theorem c24 : bloque 24 := by unfold bloque;decide +kernel
private theorem c25 : bloque 25 := by unfold bloque;decide +kernel
private theorem c26 : bloque 26 := by unfold bloque;decide +kernel
private theorem c27 : bloque 27 := by unfold bloque;decide +kernel
private theorem c28 : bloque 28 := by unfold bloque;decide +kernel
private theorem c29 : bloque 29 := by unfold bloque;decide +kernel
private theorem c30 : bloque 30 := by unfold bloque;decide +kernel
private theorem c31 : bloque 31 := by unfold bloque;decide +kernel
private theorem c32 : bloque 32 := by unfold bloque;decide +kernel
private theorem c33 : bloque 33 := by unfold bloque;decide +kernel
private theorem c34 : bloque 34 := by unfold bloque;decide +kernel

theorem tabla (i : Nat) (h : i<35) : bloque i := by
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 ∨ i=31 ∨ i=32 ∨ i=33 ∨ i=34 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact c19
  · exact c20
  · exact c21
  · exact c22
  · exact c23
  · exact c24
  · exact c25
  · exact c26
  · exact c27
  · exact c28
  · exact c29
  · exact c30
  · exact c31
  · exact c32
  · exact c33
  · exact c34

theorem primera240 : frontera 240 153 := by
  apply completo (B:=17500)
  · unfold cola;decide +kernel
  intro u l
  have h:=tabla (u/500) (by omega) ⟨u%500,by omega⟩
  change prueba 169 240 153 (500*(u/500)+u%500)=true at h
  rw [show 500*(u/500)+u%500=u by omega] at h
  exact valido h

theorem conserva240 {j v u x z k t : Nat} (hu : u≤16)
    (p : 2^(j+2)<3^(v+2)) (w : j+9≤v+153) (a : z+1=3^239*(2^k*t)) :
    PrecioLibre.pase (j+240+k) (v+240+k) u x (Salidas.iterar k z) ↔
    PrecioLibre.pase (j+240) (v+240) u x z :=
  CodexBCorteImpar.conserva primera240 hu p w a

#print axioms tabla
#print axioms primera240
#print axioms conserva240
end CodexBCota240
