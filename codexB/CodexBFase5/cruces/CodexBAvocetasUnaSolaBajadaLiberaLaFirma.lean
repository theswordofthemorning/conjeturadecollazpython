import CodexBAvocetasReunionOEntradaEnElCiclo

/- Codex B · R1185 · Avocetas. Si una sola aparición en la primera altura baja del corte, las dos salidas altas se justifican para todas las copias de esa firma. -/
namespace CodexBAvocetasUnaSolaBajadaLiberaLaFirma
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
open CodexBAvocetasReunionOEntradaEnElCiclo (Alternativa delante despues duplica)

theorem paso (v : Tramo Final (2^d) t) (l : m≤d) (u : k≤m)
    (p : 0 < x) (h : iterar k x<2^m) : Final t (iterar m x) := by
  have a := v _ (positivo p k) (h.trans_le (Nat.pow_le_pow_right (by decide) l))
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le u
  rw [sumar]
  exact delante a _

theorem baja_ambas (v : Tramo Final (2^d) t) (l : m≤d) (f : Firma m i w y)
    (r : ¬Resiste m i) : Final t (y+3^w*2) ∧ Final t (y+3^w*3) := by
  unfold Resiste at r
  push Not at r
  obtain ⟨k,u,h⟩ := r
  rw [←baja f 2,←baja f 3]
  exact ⟨paso v l u (by positivity) ((orden u).trans h),paso v l u (by positivity) h⟩

theorem salida (v : Tramo Final (2^d) t) (h : Lista d q)
    (f : Firma d i w y) (p : 0 < i) :
    Salida w y q ∨ (Final t (y+3^w*2) ∧ Final t (y+3^w*3)) := by
  have a : 0<w := by
    by_contra! r
    have l : w=0 := by omega
    subst w
    exact p.ne' (nulo f)
  obtain ⟨m,l,r⟩ := desde f
  by_cases c : ∀j, Firma m j w y → Resiste m j
  · exact Or.inl (h _ l _ _ ⟨a,(estreno ..).mpr r,c⟩)
  push Not at c
  obtain ⟨j,g,b⟩ := c
  exact Or.inr (baja_ambas v l g b)

theorem alternativa (v : Tramo Final (2^d) t) (h : Lista d q) :
    Nivel (Alternativa (t+d) (q+d)) (2^d) := by
  intro i p l
  have f : Firma d i (peso d i) (iterar d i) := ⟨l,rfl,rfl⟩
  unfold Columna Alternativa
  rw [mul_comm 2 (2^d),mul_comm 3 (2^d)]
  rcases salida v h f p with c|⟨a,b⟩
  · exact Or.inl (traslada (m:=0) (by rw [iterar,baja f 2]) (by rw [iterar,baja f 3]) c)
  rw [←baja f 2] at a
  rw [←baja f 3] at b
  exact Or.inr ⟨despues a,despues b⟩

end CodexBAvocetasUnaSolaBajadaLiberaLaFirma
#print axioms CodexBAvocetasUnaSolaBajadaLiberaLaFirma.paso
#print axioms CodexBAvocetasUnaSolaBajadaLiberaLaFirma.baja_ambas
#print axioms CodexBAvocetasUnaSolaBajadaLiberaLaFirma.salida
#print axioms CodexBAvocetasUnaSolaBajadaLiberaLaFirma.alternativa
