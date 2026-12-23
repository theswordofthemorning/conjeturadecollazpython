import CodexBColocacionEnDieciocho
import CodexBParejasDeSubfamilias

/- Codex B · Pueden prescribirse los bits y tritos del origen
   hasta que el peso consuma el presupuesto de dieciocho tritos.
   En particular cada grupo alcanza a todos los padres. -/
namespace CodexBTodosLosPadresEnCadaGrupo
open Salidas (iterar T)
open Reinicios (peso)
open CodexBArranque (Padre P)
open CodexBRedAmpliada (via)
open CodexBNudoDeV (dentro En)
open CodexBResiduoTrazo (modulo vuelve)
open CodexBRedDePlazo (grupo)
open CodexBPresupuestoDeRodeo (Via abre)
open CodexBPreimagenesConRelevo (llega)
open CodexBColocacionEnDieciocho (cubre catorce dieciocho reduce altos)
open CodexBEncuentroDieciseis (viajero)
open CodexBRedPorPrimerCorte (concatena)
open CodexBUmbralDeVentanas (despues)
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {z x y r b h j k t i n m a : ℕ}

def tramo (x j k : ℕ) := viajero x ∧ 16≤j ∧ j≤44 ∧ 2≤k ∧ x<modulo j k

theorem conserva (p : tramo x j k) (q : y%modulo j k=x) : viajero y := by
  have e : 589824∣modulo j k := Nat.mul_dvd_mul (pow_dvd_pow 2 p.2.1)
    (pow_dvd_pow 3 p.2.2.2.1)
  rw [viajero,←Nat.mod_mod_of_dvd _ e,q]
  exact p.1

theorem coloca (p : tramo x j k) (f : cubre h n m)
    (l : k+peso j x≤h) (u : z%3≠0) :
    ∃ y, y%modulo j k=x ∧ ∃ i≤n, Via y z (j+i) (peso j x+m) ∧
      CodexBRedPorPrimerCorte.sigue (CodexBVentanaPorCortes.visto 44) (iterar j y) i ∧
      iterar i (iterar j y)=z ∧ peso i (iterar j y)≤m := by
  have a := despues p.1 (show 0<j by have := p.2.1;omega)
  obtain ⟨w,e,g⟩ := reduce f l _ _ a u
  have b : 0<w := by
    by_contra! v
    obtain ⟨d,_,_,c,_⟩ := g
    have r := (CodexBSinRadioDeEncuentro.acota d w).2
    rw [c,show w=0 by omega,mul_zero] at r
    omega
  obtain ⟨y,_,q,c,hq⟩ := vuelve p.2.2.2.2 b e
  have r := abre (conserva p q) p.2.2.1
  rw [hq] at r
  rw [←c] at g
  obtain ⟨i,t,b,d,o⟩ := g
  exact ⟨y,q,i,t,r.une ⟨i,le_rfl,b,d,o⟩,b,d,o⟩

theorem muchos (p : tramo x j k) (l : k+peso j x≤18) (u : z%3≠0) (K : ℕ) :
    ∃ y>K, y%modulo j k=x ∧ llega y z := by
  have a := despues p.1 (show 0<j by have := p.2.1;omega)
  obtain ⟨w,d,e,g⟩ := altos (reduce dieciocho l) a u (2^j*K)
  obtain ⟨y,_,q,c,_⟩ := vuelve p.2.2.2.2 (by omega : 0<w) e
  have t := (CodexBSinRadioDeEncuentro.acota j y).2
  rw [c] at t
  refine ⟨y,Nat.lt_of_mul_lt_mul_left (d.trans_le t),q,?_⟩
  rw [←c] at g
  exact concatena (abre (conserva p q) p.2.2.1).llega44 g

theorem en_grupo (p : tramo x j k) (l : k+peso j x≤18) (q : viajero z) (K : ℕ) :
    ∃ y>K, y%modulo j k=x ∧ grupo 44 z y := by
  obtain ⟨y,d,e,g⟩ := muchos p l (despues q (by decide : 0<1)) K
  exact ⟨y,d,e,(CodexBVentanaPorCortes.exacta q (conserva p e)).mpr
    ⟨_,(abre q (by decide : 1≤44)).llega44,g⟩⟩

theorem padre (p : Padre r) : tramo r 16 2 := by
  have e := dentro p 0
  rw [P,mul_zero,add_zero] at e
  exact ⟨via e,le_rfl,by decide,le_rfl,(CodexBTachaPadres.padres.2 _ p).2⟩

theorem dos_impares (p : Padre r) (q : z%3≠0) :
    ∃ y, En r y ∧ Via (iterar 16 y) z 516560918 2 := by
  have l := (CodexBCincoPuertas.ancho (dentro p 0)).2
  obtain ⟨y,e,i,t,_,a,b,c⟩ := coloca (padre p) dieciocho (by omega) q
  exact ⟨y,⟨p,e⟩,i,t,a,b,c⟩

theorem un_impar (p : Padre r) (l : peso 16 r≤12) (q : z%3≠0) :
    ∃ y, En r y ∧ Via (iterar 16 y) z 6377292 1 := by
  obtain ⟨y,e,i,t,_,a,b,c⟩ := coloca (padre p) catorce (by omega) q
  exact ⟨y,⟨p,e⟩,i,t,a,b,c⟩

theorem todos (q : viajero z) (p : Padre r) (K : ℕ) :
    ∃ y>K, En r y ∧ grupo 44 z y := by
  have l := (CodexBCincoPuertas.ancho (dentro p 0)).2
  obtain ⟨y,d,e,g⟩ := en_grupo (padre p) (by omega) q K
  exact ⟨y,d,⟨p,e⟩,g⟩

end CodexBTodosLosPadresEnCadaGrupo
#print axioms CodexBTodosLosPadresEnCadaGrupo.coloca
#print axioms CodexBTodosLosPadresEnCadaGrupo.muchos
#print axioms CodexBTodosLosPadresEnCadaGrupo.en_grupo
#print axioms CodexBTodosLosPadresEnCadaGrupo.dos_impares
#print axioms CodexBTodosLosPadresEnCadaGrupo.un_impar
#print axioms CodexBTodosLosPadresEnCadaGrupo.todos
