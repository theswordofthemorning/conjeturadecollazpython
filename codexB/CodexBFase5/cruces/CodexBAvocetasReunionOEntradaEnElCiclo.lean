import CodexBAvocetasLasFirmasNuevasQueResisten

/- Codex B · R1184 · Avocetas. La alternativa entre una reunión y dos entradas ya resueltas es estable. Se pueden usar las mismas dieciséis rondas con un desplazamiento del reloj. -/
namespace CodexBAvocetasReunionOEntradaEnElCiclo
open Salidas (T iterar sumar)
open Reinicios (peso alzar)
open CodexBPendientesImpares (Cita)
open CodexBAvocetasLaFirmaDelSufijo (Firma limite)
open CodexBAvocetasElBitQueSeAnade (nulo)
open CodexBAvocetasUnBordeNoTieneVecina (recorta)
open CodexBAvocetasElPesoUnoSeResuelveEnSeis (positivo)
open CodexBAvocetasLaAlturaDeUnSoloRepresentante (Origen desde)
open CodexBAvocetasUnaReglaParaCuatroEntradas (Regla Estable Columna Nivel)
open CodexBAvocetasTresMarcasArrastranLaCuarta (Prueba Crece Tres)
open CodexBAvocetasSeDuplicaLaFranja (Tramo)
open CodexBAvocetasLaInduccionPorAlturas (Pares dobla)
open CodexBAvocetasOchentaPasosParaLaBase (Final creciente pares inicial a_uno contacto sigue)
open CodexBAvocetasCadaRamaAltaTieneCompania (Una avanza cambia)
open CodexBAvocetasUnSoloRepartoEnLaMismaAltura (cita)
open CodexBAvocetasUnaParejaEnLugarDeDos (Superior reloj arriba)
open CodexBAvocetasTransportarLosCuatroRelojes (traslada)
open CodexBAvocetasTrasladarLaParejaAlta (Alta columna mueve ligera baja)
open CodexBAvocetasCopias (amplia)
open CodexBAvocetasDecision (tablero)
open IgualdadIdentitaria (Collatz)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso
variable {a b c d e f g h i j k l m n p q r s t u v w x y z A B C D E F G H K L M N Q S U V W X Y Z : ℕ}
open CodexBAvocetasLaUltimaRamaNoPuedeBajar (Resiste orden techo pesado fuerte)
open CodexBAvocetasLasFirmasNuevasQueResisten (Nueva Dificil Salida Lista estreno positiva testigo anteriores)

def Alternativa (t q : ℕ) : Regla :=
  fun _ _ c e=> Cita q c e ∨ (Final t c ∧ Final t e)

def Desplaza (t : ℕ) : Prueba := fun u i=>Final (t+u) i

theorem delante (v : Final t n) (h : ℕ) : Final t (iterar h n) := by
  unfold Final
  rw [←sumar]
  exact creciente (by omega) v

theorem despues (v : Final t (iterar h n)) : Final (t+h) n := by
  unfold Final
  rw [add_comm,sumar]
  exact v

theorem estable (t q : ℕ) : Estable (Alternativa t q) := by
  intro a b c d l
  rcases l with f|⟨h,g⟩
  · exact Or.inl (avanza f)
  right
  have u (x : ℕ) : iterar 1 x=T x := by simp [iterar]
  rw [←u,←u d]
  exact ⟨delante h _,delante g _⟩

theorem tres (t q : ℕ) : Tres (Alternativa t q) (Desplaza t) q := by
  intro u x y c d h _ _
  unfold Desplaza
  rw [←add_assoc]
  rcases h with r|⟨v,w⟩
  · exact ⟨fun p=>contacto p r,fun p=>contacto p (cambia r)⟩
  exact ⟨fun _=>creciente (by omega) v,fun _=>creciente (by omega) w⟩

theorem crece (t : ℕ) : Crece (Desplaza t) :=
  fun _ _ _ v l=>creciente (Nat.add_le_add_left v t) l

theorem pares_d (t : ℕ) (p : 1≤q) : Pares (Desplaza t) q := by
  intro s i v
  unfold Desplaza at *
  rw [←add_assoc]
  exact pares p v

theorem duplica (f : Nivel (Alternativa t q) (2^d)) (v : 8≤d) (p : 1≤q)
    (h : Tramo Final (2^d) t) : Tramo Final (2^(d+1)) (t+16*q) := by
  have l : Tramo (Desplaza t) (2^d) 0 := h
  have k := CodexBAvocetasLaInduccionPorAlturas.siguiente
    (estable t q) f v (t:=0) (tres t q) (crece t) (pares_d t p) l
  rw [zero_add] at k
  exact k

end CodexBAvocetasReunionOEntradaEnElCiclo
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.delante
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.despues
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.estable
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.tres
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.crece
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.pares_d
#print axioms CodexBAvocetasReunionOEntradaEnElCiclo.duplica
