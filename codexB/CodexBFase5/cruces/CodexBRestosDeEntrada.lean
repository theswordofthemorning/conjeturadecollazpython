import CodexBLecturaUnica

/- Codex B · Necesidades ternarias de los dos tipos de entrada.
   Sólo se usan los nueve últimos tritos de V y los doce últimos
   de la posición 16. -/
namespace CodexBRestosDeEntrada
open Salidas Reinicios CodexBArranque CodexBCorteCatorce CodexBCuentaCatorce
open CodexBDosExcepciones CodexBIntermedioNecesario CodexBNudoCorto
open CodexBNudoDeV (En origen)
open CodexBUltimoBrazo CodexBCincoPuertas
variable {r s m k d x y z : ℕ}

def catorce : List ℕ := [103,334,577,820,1000,1333,1453,1615,2020,2683,2845,3019,
  3250,3640,4249,4870,5422,5536,6151,6421,6556,6652,7381,7651,7786,8689,9073,
  9688,9796,9910,9919,9958,10918,11026,11188,11983,12097,12226,13213,13225,
  13456,14455,14899,15013,15070,15628,16129,16600,16762,16858,17599,17830,
  17992,18415,18787,18829,19030,19273]
def veintiocho : List ℕ := [5536,1948,4357,3178,3127]

set_option maxHeartbeats 130000000 in
set_option maxRecDepth 56000 in
theorem comprobado : fuente.all (fun r=>decide (iterar 14 r%19683∈catorce))=true :=
  by decide +kernel

attribute [local irreducible] T iterar peso QuinceMenos.pendientes catorce veintiocho
theorem sube (p : Padre r) (g : Envia r (s%9)) : r∈fuente := by
  rw [fuente,List.mem_filter,decide_eq_true_eq]
  refine ⟨p,g.1,?_⟩
  have h := g.2
  have i : s%9≠6 := by intro e;apply (datos p).1;rwa [e] at g
  rw [CodexBCorteCatorce.marca] at h;split_ifs at h <;> omega

theorem traslado (p : En r x) (g : 9≤peso 14 r) :
    iterar 14 x%19683=iterar 14 r%19683 := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le g
  rw [origen p,show P r (x/589824)=r+2^14*(36*(x/589824)) by rw [P];ring,
    (alzar _ _ _).1,h,pow_add,mul_assoc,show (3:ℕ)^9=19683 by decide,Nat.add_mul_mod_self_left]

theorem prefijo (p : En r x) : iterar 16 x%531441=iterar 16 r%531441 := by
  obtain ⟨u,h⟩ := Nat.exists_eq_add_of_le (ancho p).1
  have f : 3^peso 16 r*9=531441*(3^u*3) := by rw [h,pow_add];ring
  rw [origen p,show P r (x/589824)=r+2^16*(9*(x/589824)) by rw [P];ring,
    (alzar _ _ _).1,←mul_assoc,f,mul_assoc,Nat.add_mul_mod_self_left]

theorem corto (p : Cita r s 14 x y) : V y%19683∈catorce := by
  have a := necesario p
  rw [←p.2.2,traslado p.1 (by have := a.1;omega)]
  exact of_decide_eq_true (List.all_eq_true.mp comprobado _ (sube p.1.1 a))

theorem cifra (_p : Padre s) : iterar 12 (puerta s)∈veintiocho := by
  rw [puerta,veintiocho];split_ifs <;> decide +kernel

theorem clave (p : Nudo r s x y) :
    ∃ j, iterar 16 x=puerta s+4096*j ∧ V y=iterar 12 (puerta s)+6561*j := by
  obtain ⟨j,e⟩ := p.2.2.1
  exact ⟨j,e,by rw [←p.2.2.2,show 28=16+12 by decide,sumar,e,(levanta (cinco p.2.1.1) j).1]⟩

theorem largo (p : Nudo r s x y) : V y%6561∈veintiocho := by
  obtain ⟨j,_,e⟩ := clave p
  have h := cifra p.2.1.1
  have l : iterar 12 (puerta s)<6561 := by rw [veintiocho] at h;simp at h;omega
  rwa [e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

end CodexBRestosDeEntrada
#print axioms CodexBRestosDeEntrada.prefijo
#print axioms CodexBRestosDeEntrada.corto
#print axioms CodexBRestosDeEntrada.clave
#print axioms CodexBRestosDeEntrada.largo
